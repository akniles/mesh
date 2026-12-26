package mesh.direct;

import de.connect2x.trixnity.vodozemac.Curve25519PublicKey;
import de.connect2x.trixnity.vodozemac.Curve25519SecretKey;
import de.connect2x.trixnity.vodozemac.olm.Account;
import java.util.Arrays;

/**
 * Our keys for encrypted sessions with peers (see Ratchet). They are separate
 * from the key in Identity, which says who we are to the network.
 *
 * - The session identity never changes. Peers remember it.
 * - The start key is in our contact links and in packets to peers who have no
 *   session with us yet. It is replaced every Settings.startKeyMs. The
 *   previous one still works, so that a link or a packet on its way does not
 *   fail; the one before it is destroyed, and with it the chance to decrypt
 *   first messages that someone recorded.
 *
 * In Olm terms: an account with a fallback key.
 */
final class OwnKeys {
    static final int KEY = 32;

    private final Account account;

    private OwnKeys(Account account) {
        this.account = account;
    }

    static OwnKeys make() {
        OwnKeys keys = new OwnKeys(Account.Companion.invoke());
        keys.renew();
        return keys;
    }

    static OwnKeys load(String saved) {
        return new OwnKeys(Pickle.loadAccount(saved));
    }

    /** All the secrets; only for a file that Vault encrypts. */
    String save() {
        return Pickle.save(account);
    }

    Account account() {
        return account;
    }

    byte[] identity() {
        try (Curve25519PublicKey key = account.getCurve25519Key()) {
            return key.getBytes();
        }
    }

    byte[] startKey() {
        try (Curve25519PublicKey key = account.getFallbackKey().getSecond()) {
            return key.getBytes();
        }
    }

    /** A new start key; the current one becomes the previous one. */
    void renew() {
        account.generateFallbackKey();
    }

    /** A new start key; no old one works any more. */
    void renewAndForget() {
        account.generateFallbackKey();
        account.forgetFallbackKey();
    }

    /** Some special 32-byte values give everyone the same shared secret. A peer that sends one is broken or hostile. */
    static boolean isSafe(byte[] publicKey) {
        if (publicKey.length != KEY) {
            return false;
        }
        try (Curve25519SecretKey any = Curve25519SecretKey.Companion.invoke();
             Curve25519PublicKey key = Curve25519PublicKey.Companion.invoke(publicKey)) {
            return any.diffieHellman(key).getWasContributory();
        }
    }

    static byte[] bytesOf(Curve25519PublicKey key) {
        try {
            return key.getBytes();
        } finally {
            key.close();
        }
    }

    static boolean same(byte[] a, byte[] b) {
        return a != null && b != null && Arrays.equals(a, b);
    }
}
