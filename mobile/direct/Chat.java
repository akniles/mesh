package mesh.direct;
import java.io.*;
import java.nio.file.*;
import java.security.*;
import java.security.spec.*;
import java.util.*;
import java.util.concurrent.*;
import java.util.function.Consumer;
import java.util.function.Function;
import java.text.SimpleDateFormat;
import java.nio.charset.StandardCharsets;
final class Chat {
 final File root;
 final Map<String,Peer> peers=new LinkedHashMap<>();
 final Net net;
 PeerRelay relay;
 private final java.util.function.Consumer<String> diagnostics;
 final Set<String> unreadableFiles=new HashSet<>();
 private final ExecutorService storage=Executors.newSingleThreadExecutor(r->{
  Thread t=new Thread(r,"mesh-storage");t.setDaemon(true);return t;
 });
 Identity me;
 boolean web;
 String type="OTHER";
 private Object networkIdentity;
 final StringBuilder trace=new StringBuilder();
 static final class Msg {
  boolean own;int seq;long time;String text;
  Msg(boolean mine,int n,long t,String value){own=mine;seq=n;time=t;text=value;}
 }
 static final class Peer {
  Identity who;
  final ArrayList<Msg> messages=new ArrayList<>(),sent=new ArrayList<>();
  int received,ack,read,readScheduled;
  String transcript;
  String state="Ищем связь…";
  Peer(Identity id){who=id;}
 }
 Chat(File dir)throws Exception{this(dir,true);}
 Chat(File dir,boolean online)throws Exception{this(dir,online?Net::new:null,true);}
 // Keep the application state machine and persistence intact under an injected transport.
 Chat(File dir,Function<Chat,Net> transport,boolean threaded)throws Exception{
  this(dir,transport,threaded,null);
 }
 Chat(File dir,Function<Chat,Net> transport,boolean threaded,java.util.function.Consumer<String> diagnostics)throws Exception{
  this.diagnostics=diagnostics;
  root=dir;Files.createDirectories(dir.toPath());
  File history=new File(root,"events.txt");if(history.isFile())trace.append(new String(Files.readAllBytes(history.toPath()),StandardCharsets.UTF_8));
  File own=new File(root,"profile");
  if(own.exists()){
   try(DataInputStream d=input(own)){
    String l=d.readUTF();PrivateKey sk=KeyFactory.getInstance("EC").generatePrivate(new PKCS8EncodedKeySpec(Identity.decode(d.readUTF())));
    me=Identity.parse(l,sk);web=d.readBoolean();
   }
   File[] files=dir.listFiles((a,b)->b.endsWith(".chat"));if(files==null)throw new IOException();
   for(File f:files)try(DataInputStream d=input(f)){
    Peer p=new Peer(Identity.parse(d.readUTF(),null));p.ack=d.readInt();p.read=d.readInt();p.readScheduled=p.read;
    if(!f.getName().equals(p.who.id+".chat"))throw new IOException("Wrong conversation file");
    int n=d.readInt();if(n<0||n>f.length()/15)throw new IOException("Invalid message count");for(int i=0;i<n;i++){
     Msg m=new Msg(d.readBoolean(),d.readInt(),d.readLong(),d.readUTF());p.messages.add(m);if(m.own)p.sent.add(m);else p.received++;
    }
    if(p.ack<0||p.ack>p.sent.size()||p.read<0||p.read>p.received||d.read()!=-1)throw new IOException("Invalid conversation");
    peers.put(p.who.id,p);
   }catch(Exception e){unreadableFiles.add(f.getName());}
  }
  net=transport==null?null:transport.apply(this);log("START contacts="+peers.size()+" unreadable="+unreadableFiles.size());if(net!=null&&threaded)net.start();
 }
 static DataInputStream input(File f)throws IOException{return new DataInputStream(new BufferedInputStream(new FileInputStream(f)));}
 interface Writer {void save(DataOutputStream d)throws IOException;}
 void write(String file,Writer w)throws IOException{
  File tmp=new File(root,file+".tmp");
  try(FileOutputStream s=new FileOutputStream(tmp);DataOutputStream d=new DataOutputStream(new BufferedOutputStream(s))){w.save(d);d.flush();s.getFD().sync();}
  Files.move(tmp.toPath(),new File(root,file).toPath(),StandardCopyOption.ATOMIC_MOVE,StandardCopyOption.REPLACE_EXISTING);
 }
 void save(Peer p)throws IOException{
  write(p.who.id+".chat",d->{d.writeUTF(p.who.link());d.writeInt(p.ack);d.writeInt(p.read);d.writeInt(p.messages.size());
   for(Msg m:p.messages){d.writeBoolean(m.own);d.writeInt(m.seq);d.writeLong(m.time);d.writeUTF(m.text);}
  });
 }
 synchronized String name(){return me==null?"":me.display;}
 synchronized String link(){return me==null?"":me.link();}
 synchronized void setup(String name,boolean internet)throws Exception{
  if(me!=null)throw new IOException("Профиль уже создан");
  profile(Identity.make(name.trim()),internet);
 }
 void profile(Identity i,boolean enabled)throws IOException{
  write("profile",d->{d.writeUTF(i.link());d.writeUTF(Identity.b64(i.secret.getEncoded()));d.writeBoolean(enabled);});
  me=i;web=enabled;log("INTERNET="+web);if(net!=null)net.reset();
 }
 synchronized boolean internet(){return web;}
 synchronized void internet(boolean enabled){try{if(me!=null&&web!=enabled)profile(me,enabled);}catch(IOException e){log("PROFILE_WRITE_ERROR");}}
 synchronized void network(String value){network(value,null);}
 synchronized void network(String value,Object identity){
  if(!type.equals(value)||!Objects.equals(networkIdentity,identity)){
   type=value;networkIdentity=identity;log("NETWORK "+value);if(net!=null)net.reset();
  }
 }
 synchronized String add(String link)throws Exception {
  Identity i=Identity.parse(link.trim(),null);
  if(me.id.equals(i.id))throw new IOException("Это твоя ссылка");
  if(unreadableFiles.contains(i.id+".chat"))throw new IOException("Conversation needs recovery");
  if(!peers.containsKey(i.id)){Peer p=new Peer(i);save(p);peers.put(i.id,p);log("ADD p"+index(i.id));}
  return i.id;
 }
 int index(String id){return new ArrayList<>(peers.keySet()).indexOf(id)+1;}
 synchronized String[] ids(){return peers.keySet().toArray(new String[0]);}
 synchronized String title(String id){return peers.get(id).who.display+" · "+id.substring(0,6);}
 synchronized int unread(String id){Peer p=peers.get(id);return p.received-p.read;}
 synchronized void read(String id){
  Peer p=peers.get(id);int target=p.received;
  if(target<=p.readScheduled||storage.isShutdown())return;
  p.readScheduled=target;
  storage.execute(()->markRead(id,target));
 }
 private synchronized void markRead(String id,int target){
  Peer p=peers.get(id);int old=p.read;
  if(target<=old)return;
  p.read=target;
  try{save(p);}catch(IOException e){p.read=old;if(p.readScheduled==target)p.readScheduled=old;log("READ_MARK_ERROR");}
 }
 synchronized String status(String id){return peers.get(id).state;}
 synchronized String transcript(String id){
  Peer p=peers.get(id);if(p.transcript!=null)return p.transcript;
  StringBuilder out=new StringBuilder();SimpleDateFormat fmt=new SimpleDateFormat("HH:mm",Locale.ROOT);
  for(Msg m:p.messages){out.append(fmt.format(new Date(m.time))).append("   ").append(m.own?"Вы":p.who.display);
   if(m.own)out.append(m.seq<=p.ack?"  ·  доставлено":"  ·  в очереди");out.append("\n").append(m.text).append("\n\n");}
  return p.transcript=out.toString();
 }
 synchronized void send(String id,String text)throws Exception {
  if(text.trim().isEmpty()||text.length()>500)throw new IOException("Сообщение от 1 до 500 символов");
  Peer p=peers.get(id);Msg m=new Msg(true,p.sent.size()+1,timestamp(),text);p.messages.add(m);p.sent.add(m);
  try{save(p);}catch(IOException e){p.messages.remove(m);p.sent.remove(m);throw e;}
  p.transcript=null;log("QUEUE p"+index(id)+" #"+m.seq);
 }
 synchronized void sendAsync(String id,String text,Consumer<Exception> done){
  if(storage.isShutdown()){done.accept(new IOException("Conversation closed"));return;}
  storage.execute(()->{
   Exception failure=null;try{send(id,text);}catch(Exception e){failure=e;}
   done.accept(failure);
  });
 }
 synchronized void enableRelay()throws IOException{if(relay==null)relay=new PeerRelay(this);}
 synchronized byte[] packet(String id,boolean include)throws Exception{return packet(id,include,true);}
 synchronized byte[] packet(String id,boolean include,boolean announce)throws Exception{
  Peer p=peers.get(id);ByteArrayOutputStream buf=new ByteArrayOutputStream();DataOutputStream d=new DataOutputStream(buf);
  d.writeUTF(me.link());d.writeInt(p.received);
  if(include&&p.ack<p.sent.size()){
   Msg m=p.sent.get(p.ack);d.writeInt(m.seq);d.writeLong(m.time);d.writeUTF(m.text);
  }else d.writeInt(0);
  d.writeUTF(net==null||!announce?"":net.candidates);
  if(relay!=null&&announce)relay.append(d,id);
  return me.seal(p.who,buf.toByteArray());
 }
 synchronized String accept(byte[] bytes,String route)throws Exception{
  if(bytes.length<140||bytes.length>4096||!Identity.dest(bytes).equals(me.id))return null;
  DataInputStream d=new DataInputStream(new ByteArrayInputStream(me.open(bytes)));
  String link=d.readUTF();
  if(link.isEmpty())return relay==null||route.equals("RELAY")?null:relay.control(d,Identity.source(bytes),Arrays.copyOfRange(bytes,16,107));
  Identity from=Identity.parse(link,null);if(!Arrays.equals(from.pub,Arrays.copyOfRange(bytes,16,107)))return null;
  if(route.equals("RELAY")&&!peers.containsKey(from.id))return null;
  int ack=d.readInt(),seq=d.readInt();long t=0;String text="";
  if(seq>0){t=d.readLong();text=d.readUTF();if(text.isEmpty()||text.length()>500)return null;}
  String ep=d.readUTF();if(ep.length()>512)return null;
  String id=add(from.link());Peer p=peers.get(id);
  int old=p.ack;boolean incoming=seq==p.received+1;
  if(ack>old&&ack<=p.sent.size())p.ack=ack;
  if(incoming){p.messages.add(new Msg(false,seq,t,text));p.received++;}
  if(incoming||p.ack!=old){
   try{save(p);}catch(IOException e){p.ack=old;if(incoming){p.messages.remove(p.messages.size()-1);p.received--;}throw e;}
   p.transcript=null;
   if(incoming)log("RX p"+index(id)+" #"+seq+" "+route);
   if(p.ack!=old)log("ACK p"+index(id)+" #"+p.ack+" "+route);
  }
  if(relay!=null&&!route.equals("RELAY")&&d.available()>0)
   try{relay.learn(d,from);}catch(Exception e){log("RELAY_HINT_ERROR");}
  if(net!=null)net.seen(id,ep,route,seq>0);
  return id;
 }
 long timestamp(){return net==null?System.currentTimeMillis():net.timestamp();}
 synchronized void log(String s){
  if(diagnostics!=null)diagnostics.accept(s);
  trace.append(timestamp()).append(' ').append(s).append('\n');
  if(trace.length()>90000)trace.delete(0,trace.indexOf("\n",18000)+1);
  try(FileOutputStream f=new FileOutputStream(new File(root,"events.txt"))){f.write(Identity.utf(trace.toString()));}catch(IOException ignored){}
 }
 synchronized String logs(){return "Mesh Direct / 04 · UTC epoch ms · "+type+"\n"+trace;}
 synchronized void close(){if(net!=null)net.shutdown();storage.shutdown();log("STOP");}
}
