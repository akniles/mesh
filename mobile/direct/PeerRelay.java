package mesh.direct;

import java.io.*;
import java.security.*;
import java.util.*;

/** One-hop, recipient-authorized mailbox. All calls run under Chat's lock. */
final class PeerRelay {
    static final int COPIES=2, MAX_MAIL=64, MAX_HINTS=256, PER_RECIPIENT=12;
    int advertisedCopies=COPIES;
    static final long GRANT_TTL=7*24*3600*1000L, MAIL_TTL=24*3600*1000L, FRESH=180000, RETRY=1500;
    private static final String FILE="peer-relay-v1";
    private static final int DEPOSIT=1, FORWARD=2, RECEIVED=3, STORED=4, PACKED_DEPOSIT=5;
    final Chat chat;
    final Map<String,Long> capable=new HashMap<>();
    final Map<String,Grant> issued=new HashMap<>();
    final Map<String,List<Grant>> hints=new LinkedHashMap<>();
    final Map<String,Mail> mail=new LinkedHashMap<>();
    final Map<String,Map<String,Long>> held=new HashMap<>(); // Keyed by destination + sequence, not a delivery ACK.
    long next;
    int directGraceMs;
    boolean paced, compact, packed;
    final Map<String,Long> sentIntroAt=new HashMap<>();
    final Map<String,List<String>> sentIntroIds=new HashMap<>();
    final Map<String,Long> forwardAt=new HashMap<>(), lastRouteProof=new HashMap<>();

    static final class Grant {
        final Identity via;
        final long expires;
        final byte[] signature;
        Grant(Identity via,long expires,byte[] signature){this.via=via;this.expires=expires;this.signature=signature;}
    }
    static final class Mail {
        final Identity from;
        final String to;
        final int seq;
        final long expires;
        final byte[] packet;
        Mail(Identity from,String to,int seq,long expires,byte[] packet){
            this.from=from;this.to=to;this.seq=seq;this.expires=expires;this.packet=packet;
        }
        String key(){return key(from.id,to,seq);}
        static String key(String from,String to,int seq){return from+":"+to+":"+seq;}
    }
    PeerRelay(Chat chat)throws IOException{
        this.chat=chat;
        File file=new File(chat.root,FILE);
        if(!file.isFile())return;
        if(file.length()>1024*1024)throw new IOException("Relay store too large");
        try(DataInputStream d=Chat.input(file)){
            int groups=count(d,MAX_HINTS);
            for(int i=0;i<groups;i++){
                String contact=d.readUTF();int n=count(d,COPIES);
                List<Grant> g=new ArrayList<>();
                for(int j=0;j<n;j++)g.add(readGrant(d));
                if(chat.peers.containsKey(contact))hints.put(contact,g);
            }
            int n=count(d,MAX_MAIL);
            for(int i=0;i<n;i++){
                Mail m=new Mail(identity(d.readUTF()),d.readUTF(),d.readInt(),d.readLong(),blob(d,3500));
                if(chat.peers.containsKey(m.to))mail.put(m.key(),m);
            }
            if(d.read()!=-1)throw new IOException("Unexpected relay store data");
        }catch(Exception e){throw new IOException("Cannot read relay store",e);}
    }

    private static int count(DataInputStream d,int max)throws IOException{
        int n=d.readUnsignedShort();if(n>max)throw new IOException("Relay count too large");
        return n;
    }
    private static byte[] blob(DataInputStream d,int max)throws IOException{
        byte[] bytes=new byte[count(d,max)];d.readFully(bytes);return bytes;
    }
    private static void blob(DataOutputStream d,byte[] bytes)throws IOException{
        d.writeShort(bytes.length);d.write(bytes);
    }
    private static Identity identity(String link)throws Exception{return Identity.parse(link,null);}
    private static Grant readGrant(DataInputStream d)throws Exception{
        return new Grant(identity(d.readUTF()),d.readLong(),blob(d,96));
    }
    private static void writeGrant(DataOutputStream d,Grant g)throws IOException{
        d.writeUTF(g.via.technicalLink());d.writeLong(g.expires);blob(d,g.signature);
    }
    private void save()throws IOException{
        chat.write(FILE,d->{
            d.writeShort(hints.size());
            for(Map.Entry<String,List<Grant>> e:hints.entrySet()){
                d.writeUTF(e.getKey());d.writeShort(e.getValue().size());
                for(Grant g:e.getValue())writeGrant(d,g);
            }
            d.writeShort(mail.size());
            for(Mail m:mail.values()){
                d.writeUTF(m.from.technicalLink());d.writeUTF(m.to);d.writeInt(m.seq);d.writeLong(m.expires);blob(d,m.packet);
            }
        });
    }

    private static byte[] claim(String recipient,String sender,String via,long exp){
        return Identity.utf("mesh:peer-relay:v1:"+recipient+":"+sender+":"+via+":"+exp);
    }
    private Grant issue(String recipient,Identity via,long now)throws Exception{
        String key=recipient+":"+via.id;
        Grant old=issued.get(key);
        if(old!=null&&old.expires-now>MAIL_TTL&&Arrays.equals(via.token,old.via.token))return old;
        long expires=now+GRANT_TTL;
        Signature s=Signature.getInstance("SHA256withECDSA");
        s.initSign(chat.me.secret);s.update(claim(chat.me.id,recipient,via.id,expires));
        Grant g=new Grant(via,expires,s.sign());
        if(issued.size()>=2*MAX_HINTS)issued.clear();
        issued.put(key,g);return g;
    }
    private static boolean valid(Identity owner,String sender,String via,long expires,byte[] signature,long now)throws Exception{
        if(expires<=now||expires-now>GRANT_TTL+FRESH)return false;
        Signature s=Signature.getInstance("SHA256withECDSA");s.initVerify(owner.key);
        s.update(claim(owner.id,sender,via,expires));return s.verify(signature);
    }

    void append(DataOutputStream d,String to)throws Exception{
        long now=chat.timestamp();
        List<Grant> selected=new ArrayList<>();
        for(Chat.Peer p:chat.peers.values()){
            Long seen=capable.get(p.who.id);
            if(!p.who.id.equals(to)&&seen!=null&&now-seen<FRESH)selected.add(issue(to,p.who,now));
            if(selected.size()==advertisedCopies)break;
        }
        if(compact&&!selected.isEmpty()){
            List<String> ids=new ArrayList<>();
            for(Grant g:selected)ids.add(g.via.id);
            long last=sentIntroAt.getOrDefault(to,Long.MIN_VALUE/2);
            if(ids.equals(sentIntroIds.get(to))&&now-last<3000)selected=Collections.emptyList();
            else{sentIntroAt.put(to,now);sentIntroIds.put(to,ids);}
        }
        d.writeByte(packed?2:1); // capability and version, appended after legacy fields
        d.writeShort(selected.size());
        for(Grant g:selected){
            if(!packed)writeGrant(d,g);
            else{d.write(g.via.pub);d.write(g.via.token);d.writeLong(g.expires);blob(d,g.signature);}
        }
    }

    void learn(DataInputStream d,Identity from)throws Exception{
        int version=d.readUnsignedByte();if(version!=1&&version!=2)return;
        long now=chat.timestamp();
        int n=count(d,COPIES);
        List<Grant> received=new ArrayList<>();
        List<Grant> old=hints.getOrDefault(from.id,Collections.emptyList());
        Set<String> ids=new HashSet<>();
        for(int i=0;i<n;i++){
            Grant g;
            if(version==1)g=readGrant(d);
            else{
                byte[] key=new byte[91],token=new byte[16];d.readFully(key);d.readFully(token);
                g=new Grant(new Identity(key,token,"-",null),d.readLong(),blob(d,96));
            }
            if(g.via.id.equals(chat.me.id)||g.via.id.equals(from.id)||!ids.add(g.via.id))continue;
            boolean remembered=false;
            for(Grant prev:old)if(prev.expires==g.expires&&prev.via.id.equals(g.via.id)
                    &&Arrays.equals(prev.via.token,g.via.token)&&Arrays.equals(prev.signature,g.signature))remembered=true;
            if(g.expires>now&&(remembered||valid(from,chat.me.id,g.via.id,g.expires,g.signature,now)))received.add(g);
        }
        if(d.read()!=-1)throw new IOException("Unexpected introduction data");
        capable.put(from.id,now);
        // Keep still-valid introductions during a temporary link outage.
        for(Grant g:old)if(received.size()<advertisedCopies&&g.expires>now&&ids.add(g.via.id))received.add(g);
        if(received.isEmpty())return;
        if(old.size()==received.size()){
            boolean same=true;
            for(int i=0;i<old.size();i++)same&=old.get(i).expires==received.get(i).expires
                    &&old.get(i).via.link().equals(received.get(i).via.link())
                    &&Arrays.equals(old.get(i).signature,received.get(i).signature);
            if(same)return;
        }
        if(hints.size()>=MAX_HINTS&&!hints.containsKey(from.id))return;
        hints.put(from.id,received);
        try{save();}catch(IOException e){if(old.isEmpty())hints.remove(from.id);else hints.put(from.id,old);throw e;}
        if(old.isEmpty())chat.log("RELAY_INTRO");
    }

    private void send(Identity to,int type,Chat.Writer fields)throws Exception{
        ByteArrayOutputStream buf=new ByteArrayOutputStream();DataOutputStream d=new DataOutputStream(buf);
        d.writeUTF("");d.writeByte(type);fields.save(d);d.flush();
        chat.net.relaySend(to,chat.me.seal(to,buf.toByteArray()));
    }

    String control(DataInputStream d,String outer,byte[] senderKey)throws Exception{
        int type=d.readUnsignedByte();long now=chat.timestamp();
        if(type==DEPOSIT||type==PACKED_DEPOSIT){
            Identity source;
            if(type==DEPOSIT)source=identity(d.readUTF());
            else{byte[] token=new byte[16];d.readFully(token);source=new Identity(senderKey,token,"-",null);}
            String target=d.readUTF();int seq=d.readInt();
            long expires=d.readLong();byte[] sign=blob(d,96),packet=blob(d,3500);
            Chat.Peer owner=chat.peers.get(target);
            if(d.read()!=-1||seq<=0||!outer.equals(source.id)||target.equals(source.id)||owner==null
                    ||packet.length<140||!Identity.dest(packet).equals(target)||!Identity.source(packet).equals(source.id))return null;
            String key=Mail.key(source.id,target,seq);
            Mail existing=mail.get(key);
            if(existing==null||existing.expires<=now){
                long n=mail.values().stream().filter(m->m.to.equals(target)&&m.expires>now).count();
                if(mail.size()>=MAX_MAIL||n>=PER_RECIPIENT||!valid(owner.who,source.id,chat.me.id,expires,sign,now))return null;
                Mail m=new Mail(source,target,seq,Math.min(expires,now+MAIL_TTL),packet);
                mail.put(key,m);
                try{save();}catch(IOException e){if(existing==null)mail.remove(key);else mail.put(key,existing);throw e;}
                chat.log("RELAY_STORED");
            }
            long until=mail.get(key).expires;
            send(source,STORED,out->{out.writeUTF(target);out.writeInt(seq);out.writeLong(until);});
        }else if(type==FORWARD){
            Chat.Peer via=chat.peers.get(outer);
            String source=d.readUTF();int seq=d.readInt();byte[] packet=blob(d,3500);
            if(d.read()!=-1||seq<=0||via==null||!chat.peers.containsKey(source)
                    ||packet.length<140||!Identity.source(packet).equals(source))return null;
            String accepted=chat.accept(packet,"RELAY");
            if(source.equals(accepted)&&chat.peers.get(source).received>=seq){
                send(via.who,RECEIVED,out->{out.writeUTF(source);out.writeInt(seq);});
                return "!"+source;
            }
        }else if(type==RECEIVED){
            String source=d.readUTF();int seq=d.readInt();
            if(d.read()!=-1)return null;
            String key=Mail.key(source,outer,seq);
            Mail m=mail.remove(key);
            if(m!=null){
                try{save();}catch(IOException e){mail.put(key,m);throw e;}
                chat.log("RELAY_RELEASED");
            }
        }else if(type==STORED){
            String target=d.readUTF();int seq=d.readInt();long expires=d.readLong();
            Chat.Peer p=chat.peers.get(target);
            if(d.read()!=-1||p==null||seq!=p.ack+1||seq>p.sent.size()||expires<=now||expires-now>MAIL_TTL+FRESH)return null;
            for(Grant g:hints.getOrDefault(target,Collections.emptyList()))
                if(g.expires>now&&g.via.id.equals(outer)){
                    Map<String,Long> copies=held.computeIfAbsent(target+":"+seq,k->new HashMap<>());
                    copies.values().removeIf(until->until<=now);
                    if(copies.put(outer,Math.min(expires,g.expires))==null)chat.log("RELAY_COPY "+copies.size());
                    break;
                }
        }
        return null;
    }

    void tick()throws Exception{
        long clock=chat.net.now();
        if(clock<next)return;
        next=clock+RETRY;
        long now=chat.timestamp();
        if(mail.values().removeIf(m->m.expires<=now))save();
        for(Mail m:mail.values()){
            Chat.Peer target=chat.peers.get(m.to);
            if(target==null)continue;
            String key=m.key();
            Net.Path route=chat.net.paths.get(m.to);
            long proof=route==null?0:Math.max(route.directAt,route.relayAt);
            if(paced&&clock<forwardAt.getOrDefault(key,0L)
                    &&proof<=lastRouteProof.getOrDefault(key,0L))continue;
            if(paced){
                boolean recent=proof>0&&clock-proof<3500;
                forwardAt.put(key,clock+(recent?RETRY:6000));
                lastRouteProof.put(key,proof);
            }
            send(target.who,FORWARD,d->{d.writeUTF(m.from.id);d.writeInt(m.seq);blob(d,m.packet);});
        }
        forwardAt.keySet().retainAll(mail.keySet());
        lastRouteProof.keySet().retainAll(mail.keySet());
        Set<String> pending=new HashSet<>();
        for(Map.Entry<String,List<Grant>> entry:hints.entrySet()){
            String to=entry.getKey();Chat.Peer p=chat.peers.get(to);
            if(p==null||p.ack>=p.sent.size())continue;
            int seq=p.ack+1;String key=to+":"+seq;pending.add(key);
            Net.Path route=chat.net.paths.get(to);
            long proof=route==null?0:Math.max(route.directAt,route.relayAt);
            if(directGraceMs>0&&proof>0&&clock-proof<=directGraceMs&&now-p.sent.get(p.ack).time<directGraceMs)continue;
            Map<String,Long> copies=held.getOrDefault(key,Collections.emptyMap());
            byte[] packet=null;
            for(Grant g:entry.getValue())if(g.expires>now&&copies.getOrDefault(g.via.id,0L)<=now){
                if(packet==null)packet=chat.packet(to,true,false);
                byte[] encrypted=packet;
                send(g.via,packed?PACKED_DEPOSIT:DEPOSIT,d->{
                    if(packed)d.write(chat.me.token);else d.writeUTF(chat.me.technicalLink());
                    d.writeUTF(to);d.writeInt(seq);
                    d.writeLong(g.expires);blob(d,g.signature);blob(d,encrypted);});
            }
        }
        held.keySet().retainAll(pending);
    }
}
