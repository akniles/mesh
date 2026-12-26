package mesh.direct;
import java.security.*;
import java.security.spec.*;
import javax.crypto.*;
import javax.crypto.spec.*;
import java.util.*;
import java.nio.charset.StandardCharsets;
import java.io.*;
final class Identity {
 static final String PREFIX="mesh://contact/1/";
 static final SecureRandom rng=new SecureRandom();
 static byte[] random(int n){byte[] b=new byte[n];rng.nextBytes(b);return b;}
 static String b64(byte[] b){return Base64.getUrlEncoder().withoutPadding().encodeToString(b);}
 static byte[] decode(String s){return Base64.getUrlDecoder().decode(s);}
 static byte[] utf(String s){return s.getBytes(StandardCharsets.UTF_8);}
 static byte[] hash(byte[]... parts)throws Exception{
  MessageDigest md=MessageDigest.getInstance("SHA-256");for(byte[] p:parts)md.update(p);return md.digest();
 }
 final byte[] pub,token;
 final String id,display;
 final PrivateKey secret;
 final PublicKey key;
 Identity(byte[] pk,byte[] t,String name,PrivateKey sk)throws Exception{
  if(pk.length!=91||t.length!=16||name.isEmpty()||name.length()>32||name.matches("(?s).*[\\p{Cc}\\p{Cf}].*"))throw new IOException("Проверь имя и ссылку");
  key=KeyFactory.getInstance("EC").generatePublic(new X509EncodedKeySpec(pk));
  if(!Arrays.equals(pk,key.getEncoded()))throw new IOException();
  pub=pk;token=t;display=name;secret=sk;id=b64(Arrays.copyOf(hash(pub),16));
 }
 static Identity make(String name)throws Exception{
  KeyPairGenerator gen=KeyPairGenerator.getInstance("EC");gen.initialize(new ECGenParameterSpec("secp256r1"));KeyPair pair=gen.generateKeyPair();
  return new Identity(pair.getPublic().getEncoded(),random(16),name,pair.getPrivate());
 }
 String link(){return PREFIX+b64(pub)+"."+b64(token)+"."+b64(utf(display));}
 static Identity parse(String link,PrivateKey sk)throws Exception{
  try{
   if(!link.startsWith(PREFIX)||link.length()>400)throw new IOException();
   String[] fields=link.substring(PREFIX.length()).split("\\.",-1);if(fields.length!=3)throw new IOException();
   Identity out=new Identity(decode(fields[0]),decode(fields[1]),new String(decode(fields[2]),StandardCharsets.UTF_8),sk);
   if(!link.equals(out.link()))throw new IOException();return out;
  }catch(Exception e){throw new IOException("Скопируй ссылку mesh://contact/ целиком");}
 }
 /** The ECDH secret we share with the owner of a public key. */
 byte[] agree(PublicKey other)throws Exception{
  KeyAgreement agreement=KeyAgreement.getInstance("ECDH");agreement.init(secret);agreement.doPhase(other,true);
  return agreement.generateSecret();
 }
 SecretKey derive(PublicKey other,byte[] from,byte[] to,byte[] cap)throws Exception{
  return new SecretKeySpec(hash(utf("MeshDirect04"),agree(other),from,to,cap),"AES");
 }
 byte[] seal(Identity dest,byte[] plain)throws Exception{
  byte[] nonce=random(12);Cipher c=Cipher.getInstance("AES/GCM/NoPadding");
  c.init(Cipher.ENCRYPT_MODE,derive(dest.key,pub,dest.pub,dest.token),new GCMParameterSpec(128,nonce));
  ByteArrayOutputStream buf=new ByteArrayOutputStream();buf.write(decode(dest.id));buf.write(pub);buf.write(nonce);buf.write(c.doFinal(plain));return buf.toByteArray();
 }
 static String source(byte[] data)throws Exception{return b64(Arrays.copyOf(hash(Arrays.copyOfRange(data,16,107)),16));}
 String technicalLink(){return PREFIX+b64(pub)+"."+b64(token)+".LQ";}
 static String dest(byte[] data){return b64(Arrays.copyOf(data,16));}
 byte[] open(byte[] data)throws Exception{
  byte[] from=Arrays.copyOfRange(data,16,107);
  PublicKey k=KeyFactory.getInstance("EC").generatePublic(new X509EncodedKeySpec(from));
  Cipher c=Cipher.getInstance("AES/GCM/NoPadding");
  c.init(Cipher.DECRYPT_MODE,derive(k,from,pub,token),new GCMParameterSpec(128,Arrays.copyOfRange(data,107,119)));
  return c.doFinal(data,119,data.length-119);
 }
}
