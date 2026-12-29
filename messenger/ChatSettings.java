package mesh.direct;

import mesh.core.Settings;

/** The numbers of the messenger, in the same `mesh.properties`. CONTENT.md, CHANNELS.md and SECURITY.md explain them. */
public final class ChatSettings extends Settings {
    // Strangers.
    public int requestsSuspicious = 8; // so many at once mean that the link has leaked; we offer to replace it
    public int requestItems = 100; // items from one stranger before the user accepts them; the rest wait on their side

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
}
