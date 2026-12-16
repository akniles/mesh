package chat.mesh.gesh;
import java.net.*;
import java.util.concurrent.*;

public class RelayTest {
    static void link(Logbook a, Logbook b) throws Exception {
        try (ServerSocket server = new ServerSocket(0, 1, InetAddress.getLoopbackAddress());
             Socket client = new Socket(server.getInetAddress(), server.getLocalPort());
             Socket peer = server.accept()) {
            var task = CompletableFuture.runAsync(() -> a.exchange(client));
            b.exchange(peer);
            task.get();
        }
    }
    public static void main(String[] args) throws Exception {
        Logbook sender = new Logbook("123456", ""), relay = new Logbook("123456", "");
        sender.add("abcdef12", "Лёша", "У подъёмника 🎿");
        link(sender, relay);
        Logbook restarted = new Logbook("123456", relay.snapshot());
        Logbook late = new Logbook("123456", "");
        link(restarted, late);
        link(restarted, late);
        assert late.all().size() == 1 && late.snapshot().contains("У подъёмника 🎿");
        System.out.println("TCP: sender -> relay -> restart -> late joiner: one copy");
    }
}
