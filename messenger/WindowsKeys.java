package mesh.direct;

import com.sun.jna.platform.win32.Crypt32Util;
import mesh.core.Vault;

/**
 * Wraps the key of our files with Windows DPAPI: it can be unwrapped only by
 * the same user on the same computer. This protects a stolen disk, a backup
 * and files copied by another user. It does not protect from a program that
 * runs under the same user: Windows lets it ask for the same key.
 */
final class WindowsKeys implements Vault.KeyProtector {
    static boolean available() {
        return System.getProperty("os.name", "").startsWith("Windows");
    }

    @Override
    public byte[] wrap(byte[] key) {
        return Crypt32Util.cryptProtectData(key);
    }

    @Override
    public byte[] unwrap(byte[] wrapped) {
        return Crypt32Util.cryptUnprotectData(wrapped);
    }
}
