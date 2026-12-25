package mesh.direct;
import java.net.*;
import java.util.*;
import java.nio.*;
import java.io.*;
import java.util.concurrent.*;
import java.util.function.LongSupplier;
final class Net extends Thread {
 final Chat chat;
 // Only time and datagram I/O are replaced in the virtual run.
 interface Datagrams { void send(byte[] payload,InetSocketAddress destination); }
 private final LongSupplier clock;
 private final Datagrams virtual;
 private static final InetAddress BROADCAST;
 static {
  try { BROADCAST=InetAddress.getByAddress(new byte[]{-1,-1,-1,-1}); }
  catch(UnknownHostException e){throw new AssertionError(e);}
 }
 volatile boolean stop,dirty=true;
 volatile String candidates="";
 volatile DatagramSocket udp;
 DatagramSocket lan;
 Broker broker;
 int generation;
 byte[] transaction;
 long stunAt;
 static final int PORT=42187;
 private static final long DIRECT_FRESH_MS=9000, EARLY_DATA_GAP_MS=250;
 static class Path {
  InetSocketAddress direct,probe;
  long directAt,relayAt,next,discovery,attempt;
  boolean reply,routeChanged;
  int lastDirectHead;
  long earlyAfter;
  boolean directFresh(long t){return direct!=null&&t-directAt<DIRECT_FRESH_MS;}
 }
 final Map<String,Path> paths=new HashMap<>();
 final BlockingQueue<byte[]> incoming=new ArrayBlockingQueue<>(64);
 Net(Chat c){this(c,()->System.nanoTime()/1000000,null);}
 Net(Chat c,LongSupplier clock,Datagrams virtual){
  super("mesh-network");chat=c;this.clock=clock;this.virtual=virtual;setDaemon(true);
 }
 void reset(){dirty=true;}
 void shutdown(){stop=true;interrupt();}
 long now(){return clock.getAsLong();}
 long timestamp(){return virtual==null?System.currentTimeMillis():now();}
 Path path(String id){return paths.computeIfAbsent(id,k->new Path());}
 void seen(String id,String ep,String route,boolean data){
  Path p=path(id);
  if(route.equals("MQTT"))p.relayAt=now();
  if(data)p.reply=true;
  if(chat.web&&!ep.isEmpty())try{
   String[] fields=ep.split(":");InetAddress addr=InetAddress.getByAddress(Identity.decode(fields[0]));int port=Integer.parseInt(fields[1]);
   if(port>1023&&!addr.isAnyLocalAddress()&&!addr.isLinkLocalAddress()&&!addr.isLoopbackAddress()&&!addr.isSiteLocalAddress()&&!addr.isMulticastAddress())p.probe=new InetSocketAddress(addr,port);
  }catch(Exception ignored){}
 }
 void cleanup(){
  generation++;if(udp!=null)udp.close();if(lan!=null)lan.close();if(broker!=null)broker.close();
  broker=null;udp=null;lan=null;paths.clear();incoming.clear();candidates="";stunAt=0;transaction=null;
 }
 void open()throws Exception{
  cleanup();dirty=false;
  chat.mailboxes.networkChanged();
  for(Chat.Peer p:chat.peers.values())p.state="Нет связи";
  if(chat.me==null||chat.type.equals("OFFLINE"))return;
  if(virtual!=null){if(chat.web)throw new IllegalStateException("Virtual transport is LAN-only");chat.log("UDP_OPEN");return;}
  udp=new DatagramSocket();udp.setBroadcast(true);udp.setSoTimeout(90);
  try{lan=new DatagramSocket(null);lan.setReuseAddress(true);lan.bind(new InetSocketAddress(PORT));lan.setSoTimeout(20);}
  catch(Exception e){if(lan!=null)lan.close();lan=null;chat.log("LAN_BIND_ERROR");}
  if(chat.web){int g=generation;broker=new Broker(chat.me.topic(),b->{if(g==generation)incoming.offer(b);},s->chat.log("MQTT "+s));}
  chat.log("UDP_OPEN");
 }
 void stun(){
  DatagramSocket socket=udp;byte[] tx=Identity.random(12);transaction=tx;stunAt=now()+25000;
  Thread worker=new Thread(()->{
   try{byte[] b=ByteBuffer.allocate(20).putInt(0x10000).putInt(0x2112a442).put(tx).array();
    socket.send(new DatagramPacket(b,b.length,InetAddress.getByName("stun.l.google.com"),19302));
   }catch(Exception ignored){}
  });worker.setDaemon(true);worker.start();
 }
 boolean mapped(byte[] bytes)throws Exception{
  if(transaction==null||bytes.length<20||!Arrays.equals(transaction,Arrays.copyOfRange(bytes,8,20)))return false;
  ByteBuffer b=ByteBuffer.wrap(bytes);if(b.getShort()!=0x101)return false;b.position(20);
  while(b.remaining()>=4){int kind=b.getShort()&65535,len=b.getShort()&65535;
   if(kind==32&&(len==8||len==20)){
    b.getShort();int port=(b.getShort()&65535)^0x2112;byte[] ip=new byte[len-4];b.get(ip);for(int i=0;i<ip.length;i++)ip[i]^=bytes[i+4];
    String ep=Identity.b64(ip)+":"+port;if(!ep.equals(candidates)){candidates=ep;chat.log("STUN_CHANGED v"+(len==8?4:6));}break;
   }b.position(b.position()+((len+3)&~3));
  }return true;
 }
 void receive(DatagramSocket socket){
  if(socket==null)return;
  try{
   DatagramPacket packet=new DatagramPacket(new byte[4097],4097);socket.receive(packet);
   byte[] b=Arrays.copyOf(packet.getData(),packet.getLength());
   onDatagram(b,(InetSocketAddress)packet.getSocketAddress(),socket==lan);
  }catch(Exception ignored){}
 }
 String onDatagram(byte[] bytes,InetSocketAddress from,boolean broadcast)throws Exception{
  synchronized(chat){
   if(dirty||stop||chat.me==null||chat.type.equals("OFFLINE")||mapped(bytes))return null;
   String id=chat.accept(bytes,broadcast?"LAN":"UDP");if(id==null)return null;
   // An authenticated inner packet says nothing about the original sender's network address.
   if(id.startsWith("!"))return id.substring(1);
   Path p=path(id);long t=now();
   if(!p.directFresh(t)||!from.equals(p.direct))p.routeChanged=true;
   p.direct=from;p.directAt=t;if(broadcast)p.reply=true;return id;
  }
 }
 void send(byte[] b,InetSocketAddress addr){
  if(addr==null)return;
  if(virtual!=null){virtual.send(b,addr);return;}
  try{udp.send(new DatagramPacket(b,b.length,addr));}catch(IOException ignored){}
 }
 void relaySend(Identity to,byte[] bytes)throws Exception{
  if(bytes.length>4096)throw new IOException("Relay packet too large");
  Path familiar=paths.get(to.id);
  if(chat.relay!=null&&chat.relay.compact&&familiar!=null&&familiar.direct!=null&&now()-familiar.directAt<1600)
   send(bytes,familiar.direct);
  else send(bytes,new InetSocketAddress(BROADCAST,PORT));
  if(broker!=null&&broker.online())broker.offer(to.topic(),bytes);
 }
 void tick(String id)throws Exception{
  Chat.Peer peer=chat.peers.get(id);Path p=path(id);long t=now();
  boolean direct=p.directFresh(t);
  boolean via=p.relayAt!=0&&t-p.relayAt<14000;
  boolean waiting=peer.sent.size()>peer.ack;
  String state=direct?"Напрямую · UDP":via?"Через HiveMQ":chat.mailboxes.knowsMailboxOf(id)?"Через почтовые узлы":chat.web?"Ищем связь…":"Поиск в локальной сети";
  if(!peer.state.equals(state)){peer.state=state;chat.log("PATH p"+chat.index(id)+" "+state);}
  if(!waiting)p.attempt=0;else if(p.attempt==0)p.attempt=t;
  if(t>=p.discovery){
   if(!direct){
    byte[] hello=chat.packet(id,false);
    send(hello,new InetSocketAddress(BROADCAST,PORT));
    send(hello,p.probe);if(p.direct!=null)send(hello,p.direct);
    if(broker!=null&&broker.online())broker.offer(peer.who.topic(),hello);
   }
   p.discovery=t+(via?4500:2500);
  }
  int head=waiting?peer.ack+1:0;
  boolean due=p.reply||t>=p.next;
  // Advance an existing send timer after new work or an observed path change.
  boolean early=direct&&waiting&&t>=p.earlyAfter&&(head!=p.lastDirectHead||p.routeChanged);
  if(due||early){
   boolean mqtt=due&&broker!=null&&broker.online()&&(!direct||waiting&&t-p.attempt>4000)&&(waiting||p.reply);
   if(direct||mqtt){
    byte[] b=chat.packet(id,true);
    if(direct){
     send(b,p.direct);
     p.lastDirectHead=head;p.routeChanged=false;
     if(waiting)p.earlyAfter=t+EARLY_DATA_GAP_MS;
    }
    if(mqtt)broker.offer(peer.who.topic(),b);
   }
   p.next=t+(waiting?750:2700);p.reply=false;
  }
 }
 private void tickAll()throws Exception{
  if(dirty||stop)return;
  if(chat.web&&now()>=stunAt)stun();
  for(int i=0;i<8;i++){byte[] b=incoming.poll();if(b==null)break;try{chat.accept(b,"MQTT");}catch(Exception ignored){}}
  for(String id:chat.ids())tick(id);
  chat.mailboxes.tick();
  if(chat.relay!=null)chat.relay.tick();
 }
 void pump()throws Exception{pump(null);}
 // Hook for virtual-network counterfactuals, after reconnect clears cached paths.
 void pump(Runnable beforeTick)throws Exception{
  if(virtual==null)throw new IllegalStateException("Production transport is threaded");
  synchronized(chat){
   if(stop)return;
   if(dirty)open();
   if(chat.me!=null&&!chat.type.equals("OFFLINE")){
    if(beforeTick!=null)beforeTick.run();
    tickAll();
   }
  }
 }
 @Override public void run(){
  try{while(!stop){
   try{
    synchronized(chat){if(dirty)open();}
    if(udp==null){Thread.sleep(150);continue;}
    receive(udp);receive(lan);
    synchronized(chat){tickAll();}
   }catch(InterruptedException e){break;}catch(Exception e){chat.log("RETRY "+e.getClass().getSimpleName());dirty=true;try{Thread.sleep(1500);}catch(InterruptedException x){break;}}
  }}finally{cleanup();synchronized(chat){chat.mailboxes.stop();}}
 }
}
