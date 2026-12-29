package mesh.core;

import java.nio.file.Files;

/** The sockets are opened again only when the network has really changed. */
final class NetworkChange {
    public static void main(String[] args) throws Exception {
        Node node = new Node(Files.createTempDirectory("network").toFile(), new SilentApp(), new Settings(), Net::new,
                Vault.UNPROTECTED, null);
        node.network("OFFLINE", "wifi-A");
        node.net.dirty = false;
        node.network("OFFLINE", "wifi-A");
        assert !node.net.dirty;
        node.network("OFFLINE", "wifi-B");
        assert node.net.dirty;
        System.out.println("PASS network change");
    }

    /** An app that never writes anything. */
    private static final class SilentApp implements Node.App {
        public int written(Node.Peer to) {
            return 0;
        }

        public byte[] item(Node.Peer to, int number) {
            throw new AssertionError();
        }

        public long writtenAt(Node.Peer to, int number) {
            throw new AssertionError();
        }

        public int received(Node.Peer from) {
            return 0;
        }

        public boolean receive(Node.Peer from, int number, long time, byte[] item, String route) {
            return true;
        }

        public void acknowledged(Node.Peer by, int before) {
        }

        public void came(Node.Peer peer, boolean invited) {
        }

        public void forgotten(Node.Peer peer) {
        }
    }
}
