package mesh.direct;
import java.io.*;
import java.nio.file.*;
class Pair {
 public static void main(String[] args)throws Exception {
  File root=Files.createTempDirectory("pair").toFile();
  File aDir=new File(root,"a"), bDir=new File(root,"b");
  Chat a=new Chat(aDir,false),b=new Chat(bDir,false),c=new Chat(new File(root,"c"),false);
  a.setup("Алиса",false); b.setup("Боб",false); c.setup("Чарли",false);
  String id=a.add(b.link());
  assert a.add(b.link()).equals(id)&&a.ids().length==1;
  a.send(id,"секрет 🚀"); a.close(); a=new Chat(aDir,false);
  byte[] m=a.packet(id,true);
  assert c.accept(m,"test")==null;
  String sender=b.accept(m,"test");
  b.close(); b=new Chat(bDir,false); b.accept(m,"test");
  assert b.transcript(sender).split("секрет",-1).length==2;
  a.accept(b.packet(sender,false),"test");
  assert a.transcript(id).contains("доставлено");
  assert !a.logs().contains("секрет")&&!a.logs().contains(id);
  assert !a.transcript(a.add(c.link())).contains("секрет");
  System.out.println("PASS links, private chat isolation, offline restart, duplicate, receipt, logs");
 }
}
