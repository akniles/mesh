package mesh.direct;

import de.connect2x.trixnity.vodozemac.olm.Account;
import de.connect2x.trixnity.vodozemac.olm.Session;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;

/**
 * Sessions and keys of the vodozemac library as text ("pickles"), for saving.
 *
 * The library is written for Kotlin, and Kotlin gives these methods names with
 * a dash, which Java cannot call directly. The names depend only on the
 * parameter types, so they change only if the library changes them. The text
 * is not encrypted here: Vault encrypts every file.
 */
final class Pickle {
    private static final Method SAVE_ACCOUNT = method(Account.class, "pickle-IZ_uHoA", byte[].class);
    private static final Method SAVE_SESSION = method(Session.class, "pickle-IZ_uHoA", byte[].class);
    private static final Method LOAD_ACCOUNT = method(Account.Companion.getClass(), "fromPickle-mXAMHs8", String.class, byte[].class);
    private static final Method LOAD_SESSION = method(Session.Companion.getClass(), "fromPickle-mXAMHs8", String.class, byte[].class);

    private Pickle() {
    }

    static String save(Account account) {
        return (String) call(SAVE_ACCOUNT, account, (Object) null);
    }

    static String save(Session session) {
        return (String) call(SAVE_SESSION, session, (Object) null);
    }

    static Account loadAccount(String saved) {
        return (Account) call(LOAD_ACCOUNT, Account.Companion, saved, null);
    }

    static Session loadSession(String saved) {
        return (Session) call(LOAD_SESSION, Session.Companion, saved, null);
    }

    private static Method method(Class<?> owner, String name, Class<?>... parameters) {
        try {
            return owner.getMethod(name, parameters);
        } catch (NoSuchMethodException e) {
            throw new IllegalStateException("Another version of the vodozemac library", e);
        }
    }

    private static Object call(Method method, Object target, Object... arguments) {
        try {
            return method.invoke(target, arguments);
        } catch (InvocationTargetException e) {
            throw new IllegalStateException("Damaged keys", e.getCause());
        } catch (IllegalAccessException e) {
            throw new IllegalStateException(e);
        }
    }
}
