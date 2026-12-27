package mesh.direct;

import java.io.DataInputStream;
import java.io.File;
import java.io.IOException;
import java.security.MessageDigest;
import java.util.ArrayList;
import java.util.List;

/**
 * Personal invitations. Each is a contact link with its own code, meant for
 * one person. The first one to come with the code becomes a contact at once,
 * because the user has already agreed by inviting them; for anyone else the
 * code is worthless from then on.
 *
 * The link everyone can have (Chat.link) has another code and works in
 * another way: it only lets people ask.
 */
final class Invites {
    private static final String FILE = "invites";

    private static final class Invite {
        final byte[] code;
        final long created;
        String usedBy = ""; // the id of whoever came with it
        long usedAt;

        Invite(byte[] code, long created) {
            this.code = code;
            this.created = created;
        }
    }

    private final Chat chat;
    private final List<Invite> all = new ArrayList<>(); // oldest first

    Invites(Chat chat) {
        this.chat = chat;
    }

    /** A new code. If there are too many unused ones, the oldest stops working. */
    byte[] create() throws IOException {
        List<Invite> before = new ArrayList<>(all);
        dropOld();
        while (all.size() >= chat.settings.invitesMax) {
            all.remove(0);
        }
        Invite made = new Invite(Identity.random(ContactLink.INVITE), chat.timestamp());
        all.add(made);
        saveOr(before);
        chat.log("INVITE_CREATED");
        return made.code;
    }

    /**
     * True if this peer may come in with this code. The same peer may show it
     * again: it does so until it knows that we have it.
     */
    boolean use(byte[] code, String peer) throws IOException {
        for (Invite i : all) {
            if (!MessageDigest.isEqual(i.code, code) || isOld(i)) {
                continue;
            }
            if (i.usedBy.isEmpty()) {
                i.usedBy = peer;
                i.usedAt = chat.timestamp();
                try {
                    save();
                } catch (IOException e) {
                    i.usedBy = "";
                    throw e;
                }
                chat.log("INVITE_USED");
            }
            return i.usedBy.equals(peer);
        }
        return false;
    }

    /** Codes that someone may still come with. */
    List<byte[]> codes() {
        List<byte[]> out = new ArrayList<>();
        for (Invite i : all) {
            if (!isOld(i)) {
                out.add(i.code);
            }
        }
        return out;
    }

    private boolean isOld(Invite i) {
        long since = i.usedBy.isEmpty() ? i.created : i.usedAt;
        long keep = i.usedBy.isEmpty() ? chat.settings.inviteMs : chat.settings.inviteUsedMs;
        return chat.timestamp() - since >= keep;
    }

    private void dropOld() {
        all.removeIf(this::isOld);
    }

    // ---- On disk ----------------------------------------------------------------------

    private void saveOr(List<Invite> before) throws IOException {
        try {
            save();
        } catch (IOException e) {
            all.clear();
            all.addAll(before);
            throw e;
        }
    }

    private void save() throws IOException {
        chat.write(FILE, d -> {
            d.writeShort(all.size());
            for (Invite i : all) {
                d.write(i.code);
                d.writeLong(i.created);
                d.writeUTF(i.usedBy);
                d.writeLong(i.usedAt);
            }
        });
    }

    void load() {
        File file = new File(chat.root, FILE);
        if (!file.isFile()) {
            return;
        }
        try (DataInputStream d = chat.input(file)) {
            int n = d.readUnsignedShort();
            for (int k = 0; k < n; k++) {
                byte[] code = new byte[ContactLink.INVITE];
                d.readFully(code);
                Invite i = new Invite(code, d.readLong());
                i.usedBy = d.readUTF();
                i.usedAt = d.readLong();
                all.add(i);
            }
        } catch (IOException e) {
            all.clear();
            chat.unreadableFiles.add(FILE);
        }
    }
}
