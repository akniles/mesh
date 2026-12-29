package mesh.core;

import java.net.DatagramPacket;
import java.net.DatagramSocket;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.net.NetworkInterface;
import java.net.SocketException;
import java.nio.ByteBuffer;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Collections;
import java.util.List;

/**
 * UDP addresses at which a device can be reached from the Internet.
 *
 * A device behind NAT does not know its outside address. It asks an open node,
 * and the node answers with the address the question came from. Every open
 * node answers such questions (Server), so no outside STUN server is needed.
 * The question and the answer have the format of STUN (RFC 8489, Binding).
 *
 * A device that has a public address on its own interface, which is usual with
 * IPv6, needs to ask nobody.
 */
final class UdpAddress {
    private static final int BINDING_REQUEST = 0x0001, BINDING_RESPONSE = 0x0101, XOR_MAPPED_ADDRESS = 0x0020;
    private static final int COOKIE = 0x2112a442;
    private static final int HEADER = 20;
    private static final int MAX_TOLD = 4; // addresses in one packet
    private static final int MAX_LOCAL = 2; // IPv6 often has two: a permanent and a temporary one

    private UdpAddress() {
    }

    static boolean isPublic(InetAddress a) {
        byte[] b = a.getAddress();
        boolean carrierNat = b.length == 4 && (b[0] & 0xff) == 100 && (b[1] & 0xc0) == 64; // 100.64.0.0/10
        boolean uniqueLocal = b.length == 16 && (b[0] & 0xfe) == 0xfc; // fc00::/7
        return !carrierNat && !uniqueLocal && !a.isAnyLocalAddress() && !a.isLoopbackAddress() && !a.isLinkLocalAddress()
                && !a.isSiteLocalAddress() && !a.isMulticastAddress();
    }

    /** Public addresses on our own interfaces. */
    static List<InetSocketAddress> local(int port) {
        List<InetSocketAddress> out = new ArrayList<>();
        try {
            for (NetworkInterface card : Collections.list(NetworkInterface.getNetworkInterfaces())) {
                if (!card.isUp()) {
                    continue;
                }
                for (InetAddress a : Collections.list(card.getInetAddresses())) {
                    if (isPublic(a) && out.size() < MAX_LOCAL) {
                        out.add(new InetSocketAddress(a, port));
                    }
                }
            }
        } catch (SocketException | NullPointerException e) {
            // No interfaces, or the system does not tell; open nodes still can.
        }
        return out;
    }

    // ---- In packets to peers ------------------------------------------------------------

    /** Addresses a friend told us, and when it did. */
    static final class Told {
        final List<InetSocketAddress> addresses = new ArrayList<>();
        long time; // the friend's wall clock; 0 if it did not say
    }

    /**
     * "ip:port:time:ip:port:ip:port", ip in base64. Version 0.5 sent and reads
     * only the first ip and port.
     */
    static String write(Collection<InetSocketAddress> addresses, long time) {
        StringBuilder s = new StringBuilder();
        int n = 0;
        for (InetSocketAddress a : addresses) {
            if (n == MAX_TOLD) {
                break;
            }
            s.append(n == 0 ? "" : ":").append(Identity.b64(a.getAddress().getAddress())).append(':').append(a.getPort());
            if (n == 0) {
                s.append(':').append(time);
            }
            n++;
        }
        return s.toString();
    }

    /** Skips addresses that are not public: a friend must not aim us at our own network. */
    static Told read(String text) {
        Told told = new Told();
        if (text.isEmpty()) {
            return told;
        }
        try {
            String[] f = text.split(":");
            add(told, f[0], f[1]);
            if (f.length > 2) {
                told.time = Long.parseLong(f[2]);
            }
            for (int i = 3; i + 1 < f.length && i < 3 + 2 * (MAX_TOLD - 1); i += 2) {
                add(told, f[i], f[i + 1]);
            }
        } catch (Exception e) {
            // Malformed: keep what we could read.
        }
        return told;
    }

    private static void add(Told told, String ip, String port) throws Exception {
        InetAddress a = InetAddress.getByAddress(Identity.decode(ip));
        int p = Integer.parseInt(port);
        if (isPublic(a) && p > 1023 && p < 65536) {
            told.addresses.add(new InetSocketAddress(a, p));
        }
    }

    // ---- Asking an open node ---------------------------------------------------------

    static byte[] question(byte[] transaction) {
        return ByteBuffer.allocate(HEADER).putShort((short) BINDING_REQUEST).putShort((short) 0)
                .putInt(COOKIE).put(transaction).array();
    }

    static boolean isAnswer(byte[] bytes) {
        return bytes.length >= HEADER && ByteBuffer.wrap(bytes).getShort(0) == BINDING_RESPONSE
                && ByteBuffer.wrap(bytes).getInt(4) == COOKIE;
    }

    static byte[] transactionOf(byte[] bytes) {
        return Arrays.copyOfRange(bytes, 8, HEADER);
    }

    /** The address in an answer, or null. */
    static InetSocketAddress addressIn(byte[] answer) {
        try {
            ByteBuffer b = ByteBuffer.wrap(answer);
            int at = HEADER; // attributes: kind, length, value padded to 4 bytes
            while (at + 4 <= answer.length) {
                int kind = b.getShort(at) & 0xffff, length = b.getShort(at + 2) & 0xffff;
                if (kind == XOR_MAPPED_ADDRESS && (length == 8 || length == 20)) {
                    // The value: address family (the length says the same), port, ip.
                    int port = (b.getShort(at + 6) & 0xffff) ^ (COOKIE >>> 16);
                    byte[] ip = Arrays.copyOfRange(answer, at + 8, at + 4 + length);
                    return new InetSocketAddress(InetAddress.getByAddress(mask(ip, answer)), port);
                }
                at += 4 + ((length + 3) & ~3);
            }
        } catch (Exception e) {
            // Malformed.
        }
        return null;
    }

    private static byte[] answer(byte[] question, InetSocketAddress from) {
        byte[] ip = from.getAddress().getAddress();
        return ByteBuffer.allocate(HEADER + 8 + ip.length)
                .putShort((short) BINDING_RESPONSE).putShort((short) (8 + ip.length))
                .put(question, 4, HEADER - 4)
                .putShort((short) XOR_MAPPED_ADDRESS).putShort((short) (4 + ip.length))
                .putShort((short) (ip.length == 4 ? 1 : 2)).putShort((short) (from.getPort() ^ (COOKIE >>> 16)))
                .put(mask(ip, question)).array();
    }

    /** STUN hides the address with the cookie and the transaction, so that NATs do not rewrite it. */
    private static byte[] mask(byte[] ip, byte[] packet) {
        byte[] out = ip.clone();
        for (int i = 0; i < out.length; i++) {
            out[i] ^= packet[4 + i];
        }
        return out;
    }

    /**
     * Tells everyone who asks the address they asked from. Runs while this
     * device is an open node, on UDP with the number of its TCP port, so the
     * node's address is enough to ask. The node was checked for TCP only: if a
     * router passes TCP but not UDP, those who ask get no answer and ask
     * another node.
     */
    static final class Server {
        private int port;
        private DatagramSocket socket;

        /** Port 0 stops it. */
        void serve(int wanted) {
            if (wanted == port) {
                return;
            }
            port = wanted;
            if (socket != null) {
                socket.close();
                socket = null;
            }
            if (port == 0) {
                return;
            }
            try {
                DatagramSocket s = new DatagramSocket(port);
                socket = s;
                Thread t = new Thread(() -> answerAll(s), "mesh-address");
                t.setDaemon(true);
                t.start();
            } catch (SocketException e) {
                // The UDP port is taken by another program. Others will ask another node.
            }
        }

        private static void answerAll(DatagramSocket socket) {
            byte[] buffer = new byte[64];
            while (!socket.isClosed()) {
                try {
                    DatagramPacket p = new DatagramPacket(buffer, buffer.length);
                    socket.receive(p);
                    byte[] question = Arrays.copyOf(buffer, HEADER);
                    ByteBuffer b = ByteBuffer.wrap(question);
                    if (p.getLength() != HEADER || b.getShort(0) != BINDING_REQUEST || b.getInt(4) != COOKIE) {
                        continue;
                    }
                    byte[] answer = answer(question, (InetSocketAddress) p.getSocketAddress());
                    socket.send(new DatagramPacket(answer, answer.length, p.getSocketAddress()));
                } catch (Exception e) {
                    // Closed, or one bad packet.
                }
            }
        }
    }
}
