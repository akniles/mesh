package mesh.direct;

import java.nio.ByteBuffer;
import java.security.KeyFactory;
import java.security.KeyPair;
import java.security.KeyPairGenerator;
import java.security.PublicKey;
import java.security.spec.ECGenParameterSpec;
import java.security.spec.X509EncodedKeySpec;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.ArrayBlockingQueue;
import java.util.concurrent.BlockingQueue;
import javax.crypto.Cipher;
import javax.crypto.KeyAgreement;
import javax.crypto.spec.GCMParameterSpec;
import javax.crypto.spec.SecretKeySpec;

/**
 * The spare way in: public MQTT brokers, for two users who cannot find each
 * other in any other way. RENDEZVOUS.md explains it for people.
 *
 * Only a hello goes through a broker: addresses and mailbox nodes, never a
 * message. With them the two sides connect directly or through mailbox nodes.
 *
 * We are connected to the brokers only while
 * - nobody knows how to reach us: we have no mailbox nodes yet; or
 * - a message waits for a friend, and neither a direct path nor the friend's
 *   mailbox nodes took it; or
 * - it is time for a short check, whether someone with an old link is looking
 *   for us (settings.brokerCheckMs).
 *
 * What a broker sees: IP addresses, times, and random-looking topics and
 * payloads. Topics change every TOPIC_PERIOD_MS. A pair of friends has two
 * topics, one each way, that only they can compute. A stranger who has our
 * link writes to our invite topic, computed from the secret token in the link.
 *
 * Runs on the Net thread under Chat's lock. Broker threads only put messages
 * into a queue.
 */
final class Rendezvous {
    // Both sides must agree on these, so they are not in Settings.
    static final long TOPIC_PERIOD_MS = 6 * 3600_000L;
    private static final long CLOCK_ERROR_MS = 15 * 60_000; // near a change of period we listen on both topics
    private static final int PAD = 1024; // payloads are padded to a multiple of this, so their size says little
    private static final int NONCE = 12, TAG = 16;
    private static final int POINT = 64; // a P-256 public key without its header, which is always the same
    private static final int ANSWER_PLEASE = 1, NO_ANSWER = 0;

    private static final long LOOK_MS = 1_000;
    private static final long ANSWER_GAP_MS = 10_000; // one friend gets an answer no more often than this

    private enum Kind { INVITE, FRIEND, HERE }

    /** What a topic we listen to means. */
    private static final class Topic {
        final Kind kind;
        final String friend; // null for INVITE
        final long period;

        Topic(Kind kind, String friend, long period) {
            this.kind = kind;
            this.friend = friend;
            this.period = period;
        }
    }

    private static final class Message {
        final String topic;
        final byte[] payload;

        Message(String topic, byte[] payload) {
            this.topic = topic;
            this.payload = payload;
        }
    }

    /** Our attempts to reach one friend. */
    private static final class Attempt {
        long next = Long.MIN_VALUE;
        long pause;
        long sentAt = Long.MIN_VALUE / 2;
        boolean heard; // it wrote to us, so it knows us and listens on our common topic
    }

    private final Chat chat;
    private final List<Broker> brokers = new ArrayList<>();
    private final Set<Broker> greeted = new HashSet<>();
    private final BlockingQueue<Message> incoming = new ArrayBlockingQueue<>(64);
    private final Map<String, Attempt> attempts = new HashMap<>();
    private final Map<String, byte[]> secrets = new HashMap<>();
    private Map<String, Topic> topics = new HashMap<>();
    private long nextLook = Long.MIN_VALUE;
    private long lastCheck = Long.MIN_VALUE / 2;
    private long listenUntil = Long.MIN_VALUE;
    private long unreachableSince = Long.MAX_VALUE; // since when no mailbox node holds our mail

    Rendezvous(Chat chat) {
        this.chat = chat;
    }

    /** The network changed or is gone. The next tick connects again if there is a need. */
    void close() {
        for (Broker b : brokers) {
            b.close();
        }
        brokers.clear();
        greeted.clear();
        incoming.clear();
        for (Attempt a : attempts.values()) {
            a.next = Long.MIN_VALUE;
            a.pause = 0;
        }
        nextLook = Long.MIN_VALUE;
    }

    void tick(long now) throws Exception {
        for (int i = 0; i < 8; i++) {
            Message m = incoming.poll();
            if (m == null) {
                break;
            }
            try {
                receive(m, now);
            } catch (Exception e) {
                // Not for us, damaged, or forged.
            }
        }
        if (now < nextLook) {
            return;
        }
        nextLook = now + LOOK_MS;

        List<String> stuck = stuckFriends(now);
        if (chat.mailboxes.reachable()) {
            unreachableSince = Long.MAX_VALUE;
        } else {
            unreachableSince = Math.min(unreachableSince, now);
        }
        boolean needed = !stuck.isEmpty()
                || unreachableSince != Long.MAX_VALUE && now - unreachableSince >= chat.settings.brokerAfterMs;
        if (needed) {
            lastCheck = now;
        } else if (now - lastCheck >= chat.settings.brokerCheckMs) {
            lastCheck = now;
            listenUntil = now + chat.settings.brokerListenMs;
        }
        if (!needed && now >= listenUntil) {
            if (!brokers.isEmpty()) {
                close();
                chat.log("BROKER unneeded");
            }
            return;
        }
        listen(stuck);
        for (Broker b : brokers) {
            if (!b.online()) {
                greeted.remove(b);
            } else if (greeted.add(b)) {
                announce(b);
                for (String friend : stuck) {
                    attempt(friend).next = now;
                }
            }
        }
        if (greeted.isEmpty()) {
            return;
        }
        for (String friend : stuck) {
            Attempt a = attempt(friend);
            if (now >= a.next) {
                a.pause = Math.min(chat.settings.brokerLongestMs, a.pause == 0 ? chat.settings.brokerFirstMs : a.pause * 2);
                a.next = now + a.pause;
                sendHello(friend, true, now);
            }
        }
    }

    // ---- When we need the brokers --------------------------------------------------------

    /** Friends with a message waiting that no other way delivers. */
    private List<String> stuckFriends(long now) {
        List<String> out = new ArrayList<>();
        for (Chat.Peer p : chat.peers.values()) {
            String id = p.who.id;
            boolean waiting = p.ack < p.sent.size();
            Net.Path path = chat.net.paths.get(id);
            if (waiting && (path == null || !path.directFresh(now))) {
                Chat.Msg oldest = p.sent.get(p.ack);
                // A mailbox node has it: the friend is most likely just offline.
                boolean stored = chat.mailboxes.isStored(id, oldest.seq);
                long patience = stored ? chat.settings.brokerAfterStoredMs : chat.settings.brokerAfterMs;
                if (chat.timestamp() - oldest.time >= patience) {
                    out.add(id);
                    continue;
                }
            }
            Attempt a = attempts.get(id);
            if (a != null) {
                a.pause = 0;
            }
        }
        return out;
    }

    private Attempt attempt(String friend) {
        return attempts.computeIfAbsent(friend, id -> new Attempt());
    }

    /** True if the friend certainly knows us; otherwise only our link to it is known. */
    private boolean knowsUs(Chat.Peer p) {
        return p.received > 0 || p.ack > 0 || attempt(p.who.id).heard;
    }

    // ---- Topics --------------------------------------------------------------------------

    private void listen(List<String> stuck) throws Exception {
        long wall = chat.timestamp();
        long period = wall / TOPIC_PERIOD_MS;
        Set<Long> periods = new HashSet<>(Arrays.asList(
                (wall - CLOCK_ERROR_MS) / TOPIC_PERIOD_MS, period, (wall + CLOCK_ERROR_MS) / TOPIC_PERIOD_MS));
        Map<String, Topic> wanted = new HashMap<>();
        for (long t : periods) {
            wanted.put(inviteTopic(chat.me, t), new Topic(Kind.INVITE, null, t));
            for (Chat.Peer p : chat.peers.values()) {
                wanted.put(friendTopic(p.who, chat.me, t), new Topic(Kind.FRIEND, p.who.id, t));
            }
            for (String friend : stuck) {
                wanted.put(hereTopic(chat.peers.get(friend).who, t), new Topic(Kind.HERE, friend, t));
            }
        }
        topics = wanted;
        if (brokers.isEmpty()) {
            connect(wanted.keySet());
        } else {
            for (Broker b : brokers) {
                b.listen(wanted.keySet());
            }
        }
    }

    /** To all brokers in the list at once: a friend may be able to reach only one of them. */
    private void connect(Set<String> names) {
        int number = 0;
        for (Settings.HostPort at : chat.settings.brokerList()) {
            String label = "BROKER " + ++number + " ";
            brokers.add(new Broker(at.host, at.port, names,
                    (topic, payload) -> incoming.offer(new Message(topic, payload)), s -> chat.log(label + s)));
        }
    }

    private static String topicName(byte[] hash) {
        return Identity.b64(Arrays.copyOf(hash, 16)); // no common prefix: nothing marks it as Mesh
    }

    private static byte[] number(long n) {
        return ByteBuffer.allocate(8).putLong(n).array();
    }

    /** Where those who have only our link write to us. */
    private static String inviteTopic(Identity to, long period) throws Exception {
        return topicName(Identity.hash(Identity.utf("mesh invite topic 1"), to.token, to.pub, number(period)));
    }

    /** Where we say that we are here; those who look for us listen. */
    private static String hereTopic(Identity who, long period) throws Exception {
        return topicName(Identity.hash(Identity.utf("mesh here topic 1"), who.token, who.pub, number(period)));
    }

    private String friendTopic(Identity from, Identity to, long period) throws Exception {
        return topicName(Identity.hash(Identity.utf("mesh friend topic 1"), secretWith(from, to), to.pub, number(period)));
    }

    /** The secret of a pair; one of the two is us. */
    private byte[] secretWith(Identity a, Identity b) throws Exception {
        Identity friend = a.id.equals(chat.me.id) ? b : a;
        byte[] secret = secrets.get(friend.id);
        if (secret == null) {
            secret = chat.me.agree(friend.key);
            secrets.put(friend.id, secret);
        }
        return secret;
    }

    // ---- Sending --------------------------------------------------------------------------

    /** Tells those who look for us that we are on this broker now. The payload means nothing. */
    private void announce(Broker b) throws Exception {
        b.publish(hereTopic(chat.me, chat.timestamp() / TOPIC_PERIOD_MS), Identity.random(NONCE + PAD + TAG));
    }

    private void sendHello(String friend, boolean answerPlease, long now) throws Exception {
        Chat.Peer p = chat.peers.get(friend);
        attempt(friend).sentAt = now;
        byte[] hello = chat.packet(friend, false); // never with a message
        byte[] padded = pad(answerPlease ? ANSWER_PLEASE : NO_ANSWER, hello);
        long period = chat.timestamp() / TOPIC_PERIOD_MS;
        boolean known = knowsUs(p);
        String topic = known ? friendTopic(chat.me, p.who, period) : inviteTopic(p.who, period);
        byte[] sealed = known ? encrypt(friendKey(chat.me, p.who, period), padded) : sealInvite(p.who, period, padded);
        for (Broker b : brokers) {
            b.publish(topic, sealed);
        }
        chat.log("BROKER_HELLO p" + chat.index(friend) + (known ? "" : " invite"));
    }

    private static byte[] pad(int flag, byte[] hello) {
        int size = (3 + hello.length + PAD - 1) / PAD * PAD;
        return ByteBuffer.allocate(size).put((byte) flag).putShort((short) hello.length).put(hello).array();
    }

    // ---- Receiving --------------------------------------------------------------------------

    private void receive(Message m, long now) throws Exception {
        Topic topic = topics.get(m.topic);
        if (topic == null) {
            return;
        }
        if (topic.kind == Kind.HERE) {
            Attempt a = attempt(topic.friend);
            a.next = Math.min(a.next, a.sentAt + ANSWER_GAP_MS);
            return;
        }
        byte[] padded = topic.kind == Kind.INVITE ? openInvite(topic.period, m.payload)
                : decrypt(friendKey(chat.peers.get(topic.friend).who, chat.me, topic.period), m.payload);
        ByteBuffer b = ByteBuffer.wrap(padded);
        boolean answer = b.get() == ANSWER_PLEASE;
        byte[] hello = new byte[b.getShort() & 0xffff];
        b.get(hello);
        String from = chat.accept(hello, "BROKER");
        if (from == null || !chat.peers.containsKey(from)) {
            return;
        }
        Attempt a = attempt(from);
        a.heard = true;
        if (answer && now - a.sentAt >= ANSWER_GAP_MS) {
            sendHello(from, false, now);
        }
    }

    // ---- Encryption ----------------------------------------------------------------------------

    // A Chat packet has the sender's public key in the open. Here it goes inside one more layer, so the broker does not see it.

    private byte[] friendKey(Identity from, Identity to, long period) throws Exception {
        return Identity.hash(Identity.utf("mesh friend key 1"), secretWith(from, to), from.pub, to.pub, number(period));
    }

    /** A new key pair for each invite: the owner of the link learns who we are only from the hello inside. */
    private byte[] sealInvite(Identity to, long period, byte[] plain) throws Exception {
        KeyPairGenerator generator = KeyPairGenerator.getInstance("EC");
        generator.initialize(new ECGenParameterSpec("secp256r1"));
        KeyPair once = generator.generateKeyPair();
        byte[] encoded = once.getPublic().getEncoded();
        byte[] point = Arrays.copyOfRange(encoded, encoded.length - POINT, encoded.length);
        KeyAgreement agreement = KeyAgreement.getInstance("ECDH");
        agreement.init(once.getPrivate());
        agreement.doPhase(to.key, true);
        byte[] sealed = encrypt(inviteKey(agreement.generateSecret(), point, to, period), plain);
        return ByteBuffer.allocate(POINT + sealed.length).put(point).put(sealed).array();
    }

    private byte[] openInvite(long period, byte[] payload) throws Exception {
        byte[] point = Arrays.copyOf(payload, POINT);
        byte[] encoded = Arrays.copyOf(chat.me.pub, chat.me.pub.length); // the header of our own key fits any P-256 key
        System.arraycopy(point, 0, encoded, encoded.length - POINT, POINT);
        PublicKey once = KeyFactory.getInstance("EC").generatePublic(new X509EncodedKeySpec(encoded));
        return decrypt(inviteKey(chat.me.agree(once), point, chat.me, period), Arrays.copyOfRange(payload, POINT, payload.length));
    }

    private static byte[] inviteKey(byte[] secret, byte[] point, Identity to, long period) throws Exception {
        return Identity.hash(Identity.utf("mesh invite key 1"), secret, point, to.pub, to.token, number(period));
    }

    private static byte[] encrypt(byte[] key, byte[] plain) throws Exception {
        byte[] nonce = Identity.random(NONCE);
        Cipher c = Cipher.getInstance("AES/GCM/NoPadding");
        c.init(Cipher.ENCRYPT_MODE, new SecretKeySpec(key, "AES"), new GCMParameterSpec(8 * TAG, nonce));
        byte[] sealed = c.doFinal(plain);
        return ByteBuffer.allocate(NONCE + sealed.length).put(nonce).put(sealed).array();
    }

    private static byte[] decrypt(byte[] key, byte[] sealed) throws Exception {
        Cipher c = Cipher.getInstance("AES/GCM/NoPadding");
        c.init(Cipher.DECRYPT_MODE, new SecretKeySpec(key, "AES"), new GCMParameterSpec(8 * TAG, sealed, 0, NONCE));
        return c.doFinal(sealed, NONCE, sealed.length - NONCE);
    }
}
