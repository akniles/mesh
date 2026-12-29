package mesh.core;

import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.charset.StandardCharsets;
import java.security.KeyFactory;
import java.security.KeyPair;
import java.security.KeyPairGenerator;
import java.security.MessageDigest;
import java.security.PrivateKey;
import java.security.PublicKey;
import java.security.SecureRandom;
import java.security.spec.ECGenParameterSpec;
import java.security.spec.X509EncodedKeySpec;
import java.util.Arrays;
import java.util.Base64;
import javax.crypto.KeyAgreement;

/**
 * Who a user is: a P-256 key pair and a name. The id is a hash of the public
 * key. For ourselves the private key is here too.
 *
 * This key signs what we say to mailbox nodes and closes the outer layer of
 * every packet to a peer (seal and open): who wrote it, acknowledgements,
 * addresses. It never changes, so it does not protect the items themselves:
 * they are encrypted inside with keys that do change, see Ratchet.
 */
public final class Identity {
    static final int PUBLIC_KEY = 91; // bytes, X.509 encoding
    static final int POINT = 64; // the part of it that differs between keys
    public static final int MAX_NAME = 32;
    private static final String CARD_PREFIX = "mesh://person/1/";
    static final int ID = 16; // bytes of the hash
    static final int ENVELOPE = ID + PUBLIC_KEY; // the open part of a packet: recipient id and sender key
    static final int MIN_PACKET = ENVELOPE + Aead.OVERHEAD;
    private static final int MAX_CARD = 350; // characters
    private static final String LAYER_LABEL = "mesh outer layer 7"; // a new number for each incompatible version
    private static final SecureRandom random = new SecureRandom();

    public final byte[] pub;
    public final String id;
    public final String display;
    public final PrivateKey secret; // null for a peer
    final PublicKey key;

    Identity(byte[] pub, String name, PrivateKey secret) throws Exception {
        if (pub.length != PUBLIC_KEY || !validName(name)) {
            throw new IOException("Bad key or name");
        }
        key = publicKey(pub);
        if (!Arrays.equals(pub, key.getEncoded())) {
            throw new IOException("Another encoding of the key would give another id");
        }
        this.pub = pub;
        this.display = name;
        this.secret = secret;
        this.id = idOf(pub);
    }

    public static boolean validName(String name) {
        return !name.isEmpty() && name.length() <= MAX_NAME && !name.matches("(?s).*[\\p{Cc}\\p{Cf}].*");
    }

    public static Identity make(String name) throws Exception {
        KeyPair pair = newKeyPair();
        return new Identity(pair.getPublic().getEncoded(), name, pair.getPrivate());
    }

    static KeyPair newKeyPair() throws Exception {
        KeyPairGenerator generator = KeyPairGenerator.getInstance("EC");
        generator.initialize(new ECGenParameterSpec("secp256r1"));
        return generator.generateKeyPair();
    }

    static PublicKey publicKey(byte[] encoded) throws Exception {
        return KeyFactory.getInstance("EC").generatePublic(new X509EncodedKeySpec(encoded));
    }

    public static String idOf(byte[] pub) throws Exception {
        return b64(Arrays.copyOf(hash(pub), ID));
    }

    // ---- Card -----------------------------------------------------------------------------

    /** The public part as text, for packets, files and group member lists. Not a link: it does not let anyone in. */
    public String card() {
        return card(display);
    }

    /** The same without the name, for those who do not need it. */
    String namelessCard() {
        return card("-");
    }

    private String card(String name) {
        return CARD_PREFIX + b64(pub) + "." + b64(utf(name));
    }

    public static Identity fromCard(String card) throws Exception {
        return fromCard(card, null);
    }

    public static Identity fromCard(String card, PrivateKey secret) throws Exception {
        int dot = card.lastIndexOf('.');
        if (!card.startsWith(CARD_PREFIX) || card.length() > MAX_CARD || dot < CARD_PREFIX.length()) {
            throw new IOException("Damaged card");
        }
        Identity who = new Identity(decode(card.substring(CARD_PREFIX.length(), dot)),
                new String(decode(card.substring(dot + 1)), StandardCharsets.UTF_8), secret);
        if (!card.equals(who.card())) {
            throw new IOException("Damaged card");
        }
        return who;
    }

    // ---- The outer layer of a packet ----------------------------------------------------------

    /** Layout: recipient id, sender key, the sealed rest (see Aead). Mailbox nodes read the first two. */
    byte[] seal(Identity to, byte[] plain) throws Exception {
        byte[] sealed = Aead.seal(layerKey(to.key, pub, to.pub), plain, Aead.NO_CONTEXT);
        return ByteBuffer.allocate(ENVELOPE + sealed.length).put(decode(to.id)).put(pub).put(sealed).array();
    }

    byte[] open(byte[] packet) throws Exception {
        byte[] from = senderKey(packet);
        return Aead.open(layerKey(publicKey(from), from, pub), Arrays.copyOfRange(packet, ENVELOPE, packet.length), Aead.NO_CONTEXT);
    }

    private byte[] layerKey(PublicKey other, byte[] from, byte[] to) throws Exception {
        return hash(utf(LAYER_LABEL), agree(other), from, to);
    }

    /** The ECDH secret we share with the owner of a public key. */
    byte[] agree(PublicKey other) throws Exception {
        KeyAgreement agreement = KeyAgreement.getInstance("ECDH");
        agreement.init(secret);
        agreement.doPhase(other, true);
        return agreement.generateSecret();
    }

    static String dest(byte[] packet) {
        return b64(Arrays.copyOf(packet, ID));
    }

    static String source(byte[] packet) throws Exception {
        return idOf(senderKey(packet));
    }

    static byte[] senderKey(byte[] packet) {
        return Arrays.copyOfRange(packet, ID, ENVELOPE);
    }

    // ---- Small things everyone needs --------------------------------------------------------------

    public static byte[] random(int n) {
        byte[] bytes = new byte[n];
        random.nextBytes(bytes);
        return bytes;
    }

    public static byte[] hash(byte[]... parts) throws Exception {
        MessageDigest digest = MessageDigest.getInstance("SHA-256");
        for (byte[] part : parts) {
            digest.update(part);
        }
        return digest.digest();
    }

    public static String b64(byte[] bytes) {
        return Base64.getUrlEncoder().withoutPadding().encodeToString(bytes);
    }

    public static byte[] decode(String text) {
        return Base64.getUrlDecoder().decode(text);
    }

    public static byte[] utf(String text) {
        return text.getBytes(StandardCharsets.UTF_8);
    }
}
