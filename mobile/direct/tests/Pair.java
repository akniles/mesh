package mesh.direct;
import java.io.*;
import java.nio.file.*;
import java.util.concurrent.*;
class Pair {
 public static void main(String[] args)throws Exception {
  File root=Files.createTempDirectory("pair").toFile();
  File aDir=new File(root,"a"), bDir=new File(root,"b");
  Chat a=new Chat(aDir,false),b=new Chat(bDir,false),c=new Chat(new File(root,"c"),false);
  a.setup("Алиса",false); b.setup("Боб",false); c.setup("Чарли",false);
  String id=a.add(b.link());
  assert a.add(b.link()).equals(id)&&a.ids().length==1;
  String empty=a.transcript(id);
  assert empty==a.transcript(id);
  CompletableFuture<Exception> persisted=new CompletableFuture<>();
  a.sendAsync(id,"секрет 🚀",persisted::complete);
  assert persisted.get(3,TimeUnit.SECONDS)==null;
  assert a.transcript(id)!=empty;
  a.close(); a=new Chat(aDir,false);
  byte[] m=a.packet(id,true);
  assert c.accept(m,"test")==null;
  String sender=b.accept(m,"test");
  b.close(); b=new Chat(bDir,false); b.accept(m,"test");
  assert b.transcript(sender).split("секрет",-1).length==2;
  a.accept(b.packet(sender,false),"test");
  assert a.transcript(id).contains("доставлено");
  assert !a.logs().contains("секрет")&&!a.logs().contains(id);
  String other=a.add(c.link());
  assert !a.transcript(other).contains("секрет");
  assert a.transcript(id)==a.transcript(id);
  a.close();
  Path broken=aDir.toPath().resolve(other+".chat");
  Files.write(broken,new byte[]{1,2,3});
  try { a=new Chat(aDir,false);
   assert a.ids().length==1 && a.transcript(id).contains("секрет");
   try{a.add(c.link());throw new AssertionError("Overwrote damaged conversation");}catch(IOException expected){}
   assert Files.size(broken)==3;
  } finally { a.close(); }
  Chat offline=new Chat(new File(root,"offline"),true);
  synchronized(offline){
   offline.network("OFFLINE","wifi-A");offline.net.dirty=false;
   offline.network("OFFLINE","wifi-A");assert !offline.net.dirty;
   offline.network("OFFLINE","wifi-B");assert offline.net.dirty;
   offline.close();
  }
  System.out.println("PASS links, private chat isolation, offline restart, duplicate, receipt, logs");
 }
}
