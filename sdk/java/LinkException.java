package mesh.core;

import java.io.IOException;

/** A contact link we cannot use. The app finds the words for the user. */
public final class LinkException extends IOException {
    public enum Reason {
        DAMAGED, // not a contact link, or a part of it is missing
        OTHER_VERSION, // made by a version we do not understand
        OUR_OWN,
        BLOCKED // the user has blocked this peer
    }

    public final Reason reason;

    LinkException(Reason reason) {
        super("Contact link: " + reason);
        this.reason = reason;
    }
}
