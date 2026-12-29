package mesh.core;

import java.nio.ByteBuffer;
import java.security.GeneralSecurityException;
import java.security.Key;
import java.util.Arrays;
import javax.crypto.Cipher;
import javax.crypto.spec.GCMParameterSpec;
import javax.crypto.spec.SecretKeySpec;

/**
 * AES-256-GCM: hides the content and shows if someone changed it. A sealed
 * piece is a random nonce, the ciphertext and a tag.
 *
 * `context` is not hidden and not stored. The piece opens only with the same
 * context, so it cannot be passed off as something else.
 */
public final class Aead {
    public static final String ALGORITHM = "AES/GCM/NoPadding";
    public static final int KEY = 32;
    public static final int NONCE = 12;
    public static final int TAG = 16;
    public static final int OVERHEAD = NONCE + TAG;
    public static final byte[] NO_CONTEXT = {};

    private Aead() {
    }

    public static byte[] seal(byte[] key, byte[] plain, byte[] context) throws GeneralSecurityException {
        byte[] nonce = Identity.random(NONCE);
        Cipher c = Cipher.getInstance(ALGORITHM);
        c.init(Cipher.ENCRYPT_MODE, new SecretKeySpec(key, "AES"), new GCMParameterSpec(8 * TAG, nonce));
        addContext(c, context);
        return join(nonce, c.doFinal(plain));
    }

    public static byte[] open(byte[] key, byte[] sealed, byte[] context) throws GeneralSecurityException {
        return open(new SecretKeySpec(key, "AES"), sealed, context);
    }

    public static byte[] open(Key key, byte[] sealed, byte[] context) throws GeneralSecurityException {
        if (sealed.length < OVERHEAD) {
            throw new GeneralSecurityException("Too short");
        }
        Cipher c = Cipher.getInstance(ALGORITHM);
        c.init(Cipher.DECRYPT_MODE, key, new GCMParameterSpec(8 * TAG, Arrays.copyOf(sealed, NONCE)));
        addContext(c, context);
        return c.doFinal(sealed, NONCE, sealed.length - NONCE);
    }

    private static void addContext(Cipher c, byte[] context) {
        if (context.length > 0) { // Android Keystore may not expect an empty one
            c.updateAAD(context);
        }
    }

    public static byte[] join(byte[] first, byte[] second) {
        return ByteBuffer.allocate(first.length + second.length).put(first).put(second).array();
    }
}
