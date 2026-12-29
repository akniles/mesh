package mesh.direct;

import android.security.keystore.KeyGenParameterSpec;
import android.security.keystore.KeyInfo;
import android.security.keystore.KeyProperties;
import java.security.KeyStore;
import javax.crypto.Cipher;
import javax.crypto.KeyGenerator;
import javax.crypto.SecretKey;
import javax.crypto.SecretKeyFactory;
import mesh.core.Aead;
import mesh.core.Vault;

/**
 * Wraps the key of our files with a key from Android Keystore. That key never
 * leaves the secure hardware of the phone (on phones that have it), so files
 * copied from the phone cannot be read.
 *
 * It does not ask for a fingerprint or PIN: the app receives messages in the
 * background, when nobody holds the phone.
 */
final class AndroidKeys implements Vault.KeyProtector {
    private static final String STORE = "AndroidKeyStore";
    private static final String ALIAS = "mesh-files";

    @Override
    public byte[] wrap(byte[] key) throws Exception {
        KeyGenerator generator = KeyGenerator.getInstance(KeyProperties.KEY_ALGORITHM_AES, STORE);
        generator.init(new KeyGenParameterSpec.Builder(ALIAS, KeyProperties.PURPOSE_ENCRYPT | KeyProperties.PURPOSE_DECRYPT)
                .setKeySize(8 * Aead.KEY)
                .setBlockModes(KeyProperties.BLOCK_MODE_GCM)
                .setEncryptionPaddings(KeyProperties.ENCRYPTION_PADDING_NONE)
                .build());
        Cipher c = Cipher.getInstance(Aead.ALGORITHM);
        c.init(Cipher.ENCRYPT_MODE, generator.generateKey()); // Keystore chooses the nonce itself
        byte[] wrapped = c.doFinal(key);
        return Aead.join(c.getIV(), wrapped);
    }

    @Override
    public byte[] unwrap(byte[] wrapped) throws Exception {
        return Aead.open(key(), wrapped, Aead.NO_CONTEXT);
    }

    private static SecretKey key() throws Exception {
        KeyStore store = KeyStore.getInstance(STORE);
        store.load(null);
        SecretKey key = (SecretKey) store.getKey(ALIAS, null);
        if (key == null) {
            throw new IllegalStateException("The key is not in Android Keystore");
        }
        return key;
    }

    /** False on phones where Keystore is only a part of the system, without separate hardware. */
    static boolean inHardware() throws Exception {
        SecretKey key = key();
        KeyInfo info = (KeyInfo) SecretKeyFactory.getInstance(key.getAlgorithm(), STORE).getKeySpec(key, KeyInfo.class);
        return info.isInsideSecureHardware();
    }
}
