package mesh.direct;

import java.io.File;
import java.io.FileInputStream;
import java.io.IOException;
import java.io.InputStream;
import java.lang.reflect.Field;
import java.lang.reflect.Modifier;
import java.util.ArrayList;
import java.util.List;
import java.util.Properties;

/**
 * Every number the app can be tuned by without a new build. The defaults are
 * explained in MAILBOXES.md, RENDEZVOUS.md, SECURITY.md and CONTENT.md. A field test
 * changes any of them by putting `name=value` lines into `mesh.properties` in
 * the profile directory. Unknown names are an error, so a typo does not go
 * unnoticed.
 *
 * Limits that two clients must agree on are not here: they are protocol
 * constants in Content, Channels and Rendezvous.
 */
final class Settings {
    // Direct paths over the Internet.
    public long addressEveryMs = 25_000; // ask an open node for our address; also keeps the NAT mapping open
    public long addressFreshMs = 10 * 60_000; // an address told longer ago than this is not tried
    public long punchMs = 2 * 60_000; // how long to try the addresses a friend told us
    public long talkingMs = 10 * 60_000; // tell a friend our new address only this long after the last message

    // The spare way in, see RENDEZVOUS.md. Friends meet only if their lists share a broker. Empty: never use one.
    // These two are for tests: their owners ask not to rely on them. A release needs other brokers.
    public String brokers = "test.mosquitto.org:8886,broker.emqx.io:8883";
    public long brokerAfterMs = 10_000; // give the other ways this long
    public long brokerAfterStoredMs = 24 * 3600_000L; // the same, when a mailbox node of the friend has the message
    public long brokerFirstMs = 15_000; // the pause after the first hello; then twice as long each time
    public long brokerLongestMs = 60 * 60_000;
    public long brokerCheckMs = 6 * 3600_000L; // how often to look whether someone with an old link needs us
    public long brokerListenMs = 2 * 60_000; // for how long

    // Keys and strangers, see SECURITY.md.
    public long startKeyMs = 7 * 24 * 3600_000L; // how often the start key in our links and packets changes
    public int requestsMax = 32; // strangers waiting for the user's answer at once; a new one pushes out the oldest
    public int requestsSuspicious = 8; // so many at once mean that the link has leaked; we offer to replace it
    public int invitesMax = 64; // personal invitations not used yet
    public long inviteMs = 30 * 24 * 3600_000L; // how long an invitation works
    public long inviteUsedMs = 7 * 24 * 3600_000L; // how long whoever used it may still show its code
    public int requestItems = 100; // items from one stranger before the user accepts them; the rest wait on their side
    public int sealAhead = 32; // items encrypted at once, so that the session is saved once for all of them
    public long sessionRestartGapMs = 5_000; // between two new sessions with one peer

    // Our mailbox.
    public int replicas = 5; // mailbox nodes per user; see MAILBOXES.md, "Сколько почтовых узлов"
    public long greetMs = 9 * 60_000; // keepalive on the connection to each; a NAT keeps TCP 15 minutes or more
    public long answerMs = 10_000; // a mailbox node that does not answer a greeting in this time is replaced
    public long formerKeepMs = 24 * 3600_000L; // keep checking nodes friends may still know about
    public long formerGreetMs = 60 * 60_000;

    // Are we open?
    public long probeEveryMs = 30 * 60_000;
    public long probeWaitMs = 15_000;
    public boolean serveOnMetered = false; // never be a mailbox on mobile data

    // Leaving mail with friends.
    public long directFirstMs = 5_000; // with a live direct path, give it this long before using mailboxes
    public long firstRetryMs = 15_000; // then twice as long each time, up to longestRetryMs
    public long longestRetryMs = 10 * 60_000;

    // Open nodes we know.
    public int contactsPerFriend = 16; // how many entries one friend can fill
    public int contactsLimit = 256;
    public int contactFailsBeforeLast = 3; // after this many failures in a row a node is tried last
    public long aliveMs = 60 * 60_000; // a node that answered within this time counts as alive
    public int sampleSize = 4; // open nodes we tell each friend about
    public long sampleEveryMs = 10 * 60_000;

    // Keeping mail for others. Sizes are of sealed packets.
    public int storeTotalBytes = 32 << 20;
    public int storeRecipientBytes = 2 << 20;
    public int storeDepositorBytes = 512 << 10; // per depositor and recipient; a sender also deposits no more than this ahead
    public int storeDepositorTotalBytes = 2 << 20; // per depositor, all recipients together
    public int storeRecipients = 1000; // recipients we keep mail for at once
    public int storeItemBytes = 3500;
    public long storeTtlMs = 7 * 24 * 3600_000L;
    public long clientIdleMs = 20 * 60_000; // push to a recipient only while its keepalive is this recent

    // Connections.
    public int port = 42188; // tried first; any free port otherwise
    public int maxInbound = 128;
    public int connectTimeoutMs = 5_000;
    public long idleLinkMs = 60_000;
    public long clockSkewMs = 15 * 60_000; // older or newer signed packets are refused, to limit replays
    public int maxOutbound = 64; // connections we open at once
    public int linkQueueBytes = 4 << 20; // a connection that does not take its data this fast is closed
    public long redepositMs = 6 * 3600_000L; // deposit again what a mailbox confirmed: it may have dropped it since

    // What we send.
    public int mediaMaxBytes = 120_000; // pictures are scaled and compressed to fit
    public int mediaMaxSide = 1280; // pixels
    public int groupMaxMembers = 100; // every group post is sent to each member separately

    // Channels we follow.
    public long channelPollMs = 9 * 60_000; // in the background, together with the mailbox keepalive
    public long channelPollOpenMs = 15_000; // while the channel is on screen
    public long channelJoinAllMs = 24 * 3600_000L; // ask every channel node, so each counts us

    // Channels we host as a mailbox node of their author.
    public int channelMaxSubscribers = 10_000;
    public int channelsHosted = 8;
    public int channelPosts = 2_000;
    public int channelBytes = 16 << 20;
    public long channelTtlMs = 30 * 24 * 3600_000L;
    public long channelSubscriberTtlMs = 7 * 24 * 3600_000L; // a subscriber not seen this long stops counting
    public long channelGetGapMs = 5_000; // one subscriber can ask no more often than this
    public int channelReplyBytes = 48_000;
    public int channelReactionPosts = 20; // reaction counts are sent for this many latest posts
    public int channelFirstPosts = 200; // a new subscriber gets this many latest posts, not the whole history

    /** Defaults, changed by `mesh.properties` in dir if it exists. */
    static Settings load(File dir) throws IOException {
        Settings s = new Settings();
        File file = new File(dir, "mesh.properties");
        if (file.isFile()) {
            Properties p = new Properties();
            try (InputStream in = new FileInputStream(file)) {
                p.load(in);
            }
            for (String name : p.stringPropertyNames()) {
                s.set(name, p.getProperty(name).trim());
            }
        }
        return s;
    }

    void set(String name, String value) throws IOException {
        try {
            Field f = Settings.class.getField(name);
            if (Modifier.isStatic(f.getModifiers())) {
                throw new NoSuchFieldException(name);
            }
            Class<?> type = f.getType();
            if (type == int.class) {
                f.setInt(this, Integer.parseInt(value));
            } else if (type == long.class) {
                f.setLong(this, Long.parseLong(value));
            } else if (type == boolean.class) {
                f.setBoolean(this, Boolean.parseBoolean(value));
            } else if (type == String.class) {
                f.set(this, value);
                brokerList(); // the only text setting; throws if it is malformed
            }
        } catch (NoSuchFieldException | IllegalAccessException | IllegalArgumentException e) {
            throw new IOException("mesh.properties: bad setting " + name + "=" + value);
        }
    }

    static final class HostPort {
        final String host;
        final int port;

        HostPort(String host, int port) {
            this.host = host;
            this.port = port;
        }
    }

    /** `brokers` as a list. */
    List<HostPort> brokerList() {
        List<HostPort> out = new ArrayList<>();
        for (String item : brokers.split(",")) {
            item = item.trim();
            if (item.isEmpty()) {
                continue;
            }
            int colon = item.lastIndexOf(':');
            int port = Integer.parseInt(item.substring(colon + 1));
            if (colon < 1 || port < 1 || port > 65535) {
                throw new IllegalArgumentException(item);
            }
            out.add(new HostPort(item.substring(0, colon), port));
        }
        return out;
    }
}
