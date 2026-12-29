package mesh.direct;
import java.io.*;
import java.nio.file.*;
class Wire {
 public static void main(String[] args)throws Exception {
  File root=Files.createTempDirectory("wire").toFile();
  Chat a=new Chat(new File(root,"a")),b=new Chat(new File(root,"b"));
  try{
   a.setup("Alice",false); b.setup("Bob",false);
   String id=a.add(b.invitation());
   b.network("OFFLINE");
   for(int i=1;i<=5;i++)a.send(id,"ping"+i);
   Thread.sleep(1200);assert b.peers.isEmpty();
   b.network("WIFI");
   for(int i=0;i<150&&!a.transcript(id).contains("доставлено");i++)Thread.sleep(100);
   for(int i=0;i<150&&a.transcript(id).contains("в очереди");i++)Thread.sleep(100);
   assert !a.transcript(id).contains("в очереди"):a.logs()+b.logs();
   String text=b.transcript(b.contacts().get(0));
   assert text.split("ping").length==6 && text.indexOf("ping1")<text.indexOf("ping5");
   System.out.println("PASS UDP recovery, five messages, ACK");
  }finally{a.close();b.close();}
 }
}
