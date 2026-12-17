package mesh;
import java.io.*;
import java.net.*;
import java.util.*;
import java.util.concurrent.*;
import java.util.function.Consumer;
import java.security.*;
import javax.crypto.Mac;
import javax.crypto.spec.SecretKeySpec;

final class Probe implements Closeable {
 private final DatagramSocket udp;
 private final ServerSocket tcp;
 private final InetAddress local;
 private final byte[] key=random(16);
 private final Consumer<String> ui;
 private final StringBuilder log=new StringBuilder();
 private final long start=System.nanoTime();
 private final ExecutorService pool=Executors.newFixedThreadPool(4);
 private volatile byte[] expected;
 private volatile InetSocketAddress target;
 private final Semaphore ack=new Semaphore(0);
 private final Semaphore busy=new Semaphore(1);
 private final ScheduledExecutorService clock=Executors.newSingleThreadScheduledExecutor();
 static byte[] random(int n){byte[] a=new byte[n];new SecureRandom().nextBytes(a);return a;}
 static boolean v6(InetAddress a){return a instanceof Inet6Address && (a.getAddress()[0]&224)==32;}
 static boolean lan(InetAddress a){return a instanceof Inet4Address && a.isSiteLocalAddress();}
 static String label(InetAddress a){return v6(a)?"IPv6":"IPv4 · только одна LAN";}
 static List<InetAddress> addresses() throws Exception {
  List<InetAddress> list=new ArrayList<>();
  for(NetworkInterface n:Collections.list(NetworkInterface.getNetworkInterfaces())){
   if(!n.isUp()||n.isLoopback())continue;
   for(InetAddress a:Collections.list(n.getInetAddresses()))if(v6(a)||lan(a))list.add(a);
  }
  list.sort(Comparator.comparingInt(a->v6(a)?0:1));return list;
 }
 Probe(InetAddress ip,Consumer<String> sink)throws IOException{
  local=ip;ui=sink;
  tcp=new ServerSocket(0,4,ip);
  try{udp=new DatagramSocket(new InetSocketAddress(ip,tcp.getLocalPort()));}
  catch(IOException e){tcp.close();throw e;}
  pool.execute(this::receive);pool.execute(this::accept);
  clock.schedule(()->{close();event("Сеанс истёк. Обновите адреса.");},10,TimeUnit.MINUTES);
 }
 public void close(){udp.close();try{tcp.close();}catch(Exception ignored){}pool.shutdownNow();clock.shutdownNow();}
 static String pack(byte[] b){return Base64.getUrlEncoder().withoutPadding().encodeToString(b);}
 String code(){return "MP1."+pack(local.getAddress())+"."+tcp.getLocalPort()+"."+pack(key);}
 synchronized String report(){return "Mesh Probe 0.1 · "+label(local)+"\n"+log;}
 private synchronized void event(String msg){
  String line="+"+TimeUnit.NANOSECONDS.toSeconds(System.nanoTime()-start)+"с  "+msg;
  if(log.length()>3000)log.delete(0,log.indexOf("\n")+1);
  log.append(line).append('\n');ui.accept(line);
 }
 static byte[] frame(byte[] secret,byte[] nonce,int type){
  try{
   Mac mac=Mac.getInstance("HmacSHA256");mac.init(new SecretKeySpec(secret,"HmacSHA256"));
   mac.update((byte)type);byte[] tag=mac.doFinal(nonce);
   byte[] out=Arrays.copyOf(nonce,48);System.arraycopy(tag,0,out,16,32);return out;
  }catch(GeneralSecurityException e){throw new IllegalStateException(e);}
 }
 byte[] reply(byte[] packet,int type){
  byte[] nonce=Arrays.copyOf(packet,16);
  if(!MessageDigest.isEqual(packet,frame(key,nonce,type)))return null;
  return frame(key,nonce,type+1);
 }
 void receive(){
  while(!udp.isClosed())try{
   DatagramPacket p=new DatagramPacket(new byte[49],49);udp.receive(p);
   if(p.getLength()!=48)continue;
   byte[] data=Arrays.copyOf(p.getData(),48);
   if(p.getSocketAddress().equals(target)&&MessageDigest.isEqual(expected,data)){ack.release();continue;}
   byte[] answer=reply(data,1);if(answer==null)continue;
   event("Входящий UDP ✓");udp.send(new DatagramPacket(answer,48,p.getSocketAddress()));
  }catch(IOException e){if(!udp.isClosed()){event("Ошибка приёма UDP. Обновите адреса.");return;}}
 }
 void accept(){
  while(!tcp.isClosed())try(Socket s=tcp.accept()){
   s.setSoTimeout(2000);byte[] data=new byte[48];new DataInputStream(s.getInputStream()).readFully(data);
   byte[] answer=reply(data,3);if(answer==null)continue;
   event("Входящий TCP ✓");s.getOutputStream().write(answer);
  }catch(IOException ignored){}
 }
 void test(String input){
  if(udp.isClosed()){event("Сеанс завершён. Обновите адреса.");return;}
  if(!busy.tryAcquire()){event("Дождитесь результата");return;}
  try{
   String[] fields=input.trim().split("\\.");
   if(input.length()>110||fields.length!=4||!fields[0].equals("MP1"))throw new IOException();
   InetAddress ip=InetAddress.getByAddress(Base64.getUrlDecoder().decode(fields[1]));
   int port=Integer.parseInt(fields[2]);byte[] secret=Base64.getUrlDecoder().decode(fields[3]);
   if(port<1024||secret.length!=16||(!v6(ip)&&!lan(ip)&&!(ip.isLoopbackAddress()&&local.isLoopbackAddress())))throw new IOException();
   if(ip.equals(local)&&port==tcp.getLocalPort())throw new IOException();
   if(ip.getClass()!=local.getClass()){event("Разные протоколы. Выберите тот же IPv6 или LAN, что у друга.");busy.release();return;}
   InetSocketAddress dest=new InetSocketAddress(ip,port);
   pool.execute(()->{try{sendUDP(dest,secret);}finally{busy.release();}});
   pool.execute(()->sendTCP(dest,secret));
  }catch(Exception e){busy.release();event("Нужен целый код другого устройства");}
 }
 static long ms(long t){return (System.nanoTime()-t)/1000000;}
 void sendUDP(InetSocketAddress dest,byte[] secret){
  byte[] nonce=random(16),data=frame(secret,nonce,1);
  ack.drainPermits();expected=frame(secret,nonce,2);target=dest;
  try{
   for(int i=1;i<=5;i++){
    long t=System.nanoTime();udp.send(new DatagramPacket(data,48,dest));
    if(ack.tryAcquire(1200,TimeUnit.MILLISECONDS)){event("UDP ✓ ответ за "+ms(t)+" мс · попытка "+i);return;}
   }
   event("UDP — нет ответа за 6 с");
  }catch(Exception e){event("UDP — ошибка сети");}finally{target=null;}
 }
 void sendTCP(InetSocketAddress dest,byte[] secret){
  long t=System.nanoTime();
  try(Socket s=new Socket()){
   s.bind(new InetSocketAddress(local,0));s.connect(dest,3000);s.setSoTimeout(2000);
   byte[] nonce=random(16);s.getOutputStream().write(frame(secret,nonce,3));
   byte[] data=new byte[48];new DataInputStream(s.getInputStream()).readFully(data);
   if(!MessageDigest.isEqual(data,frame(secret,nonce,4)))throw new IOException();
   event("TCP ✓ ответ за "+ms(t)+" мс");
  }catch(IOException e){event("TCP — нет подтверждения ("+e.getClass().getSimpleName()+")");}
 }
}
