package mesh.direct;

import java.security.GeneralSecurityException;
import java.security.MessageDigest;
import java.util.Locale;

/**
 * A number both sides of a private chat see, made from the keys of both. If
 * someone replaced a key on the way, for example by changing a contact link,
 * the numbers differ.
 *
 * It has 60 digits, about 200 bits. An attacker in the middle may choose keys
 * for both sides, so finding two equal numbers takes about 2^100 attempts.
 */
final class SafetyNumber {
    // Both sides must agree on these.
    private static final String LABEL = "mesh safety number 1";
    private static final int GROUPS = 12;
    private static final int DIGITS = 5; // in a group
    private static final int BYTES = 5; // of the hash for one group
    private static final int GROUPS_IN_LINE = 4;

    private SafetyNumber() {
    }

    static String of(Identity a, byte[] sessionA, Identity b, byte[] sessionB) throws GeneralSecurityException {
        boolean inOrder = a.id.compareTo(b.id) < 0; // the same order on both sides
        byte[] keysA = Aead.join(a.pub, sessionA), keysB = Aead.join(b.pub, sessionB);
        MessageDigest digest = MessageDigest.getInstance("SHA-512");
        digest.update(Identity.utf(LABEL));
        digest.update(inOrder ? keysA : keysB);
        byte[] hash = digest.digest(inOrder ? keysB : keysA);

        long limit = 1;
        for (int i = 0; i < DIGITS; i++) {
            limit *= 10;
        }
        StringBuilder out = new StringBuilder();
        for (int group = 0; group < GROUPS; group++) {
            long n = 0;
            for (int i = 0; i < BYTES; i++) {
                n = n << 8 | hash[group * BYTES + i] & 0xff;
            }
            if (group > 0) {
                out.append(group % GROUPS_IN_LINE == 0 ? '\n' : ' ');
            }
            out.append(String.format(Locale.ROOT, "%0" + DIGITS + "d", n % limit));
        }
        return out.toString();
    }
}
