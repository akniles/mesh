package mesh;
import java.net.*;
import java.util.concurrent.*;
class Pair {
 public static void main(String[] args) throws Exception {
  for(String host:new String[]{"::1","127.0.0.1"}) {
   InetAddress ip=InetAddress.getByName(host);
   BlockingQueue<String> a=new LinkedBlockingQueue<>(), b=new LinkedBlockingQueue<>();
   try(Probe server=new Probe(ip,a::add); Probe client=new Probe(ip,b::add)) {
    String code=server.code();
    client.test(code);
    for(int i=0;i<2;i++) {
     assert a.poll(4,TimeUnit.SECONDS).contains("Входящий");
     assert b.poll(4,TimeUnit.SECONDS).contains("ответ");
    }
    assert !server.report().contains(code);
    System.out.println(host+" UDP + TCP passed");
   }
  }
 }
}
