package mesh.direct;

import android.app.Notification;
import android.app.NotificationChannel;
import android.app.NotificationManager;
import android.app.AlarmManager;
import android.app.PendingIntent;
import android.app.Service;
import android.content.BroadcastReceiver;
import android.content.Context;
import android.content.Intent;
import android.net.ConnectivityManager;
import android.net.Network;
import android.net.NetworkCapabilities;
import android.os.Build;
import android.os.Handler;
import android.os.IBinder;
import android.os.Looper;
import android.os.PowerManager;
import android.os.SystemClock;
import android.telephony.TelephonyManager;
import java.util.ArrayList;
import java.util.List;
import mesh.core.Net;

/**
 * Keeps the messenger running when no screen is open.
 *
 * Without it Android stops the app soon after the user leaves it: the app
 * stops greeting its mailbox nodes, so mail waits until the app is opened
 * again, and a device that is a mailbox node for friends stops serving them.
 * A foreground service with a permanent notification is the way Android
 * allows an app to keep network connections in the background.
 *
 * The Chat lives here, one per process; the screen (Phone) takes it from
 * chat(). The service starts with the screen and after a reboot (Boot).
 *
 * Deep sleep (Doze). The CPU sleeps, so the app's timers stop. Two things
 * keep the keepalive going: the transport measures time with a clock that
 * counts sleep (elapsedRealtime), so on waking it sees that a greeting is
 * due; and an alarm wakes the device every greetMs and holds it awake for a
 * few seconds, enough for HELLO and the mail it brings. Android lets such an
 * alarm fire at most about once in 9 minutes in Doze, which is greetMs.
 * See P1-4 in ISSUES.md.
 */
public final class Background extends Service {

    private static final String CHANNEL = "mesh-running";
    private static final int NOTIFICATION = 1;
    private static final long AWAKE_MS = 15_000; // a HELLO is answered within answerMs, 10 s
    private static final String MESSAGES = "mesh-messages";
    private static final int MESSAGE_NOTIFICATION = 2;

    private static Chat chat;
    private static FieldLogs fieldLogs;
    private String loggedOperator = "";
    private static String loggedRights = "";

    /** Set by Phone: while a screen is open, new messages are seen there and need no notification. */
    static volatile boolean screenOpen;

    private ConnectivityManager connections;
    private final Handler main = new Handler(Looper.getMainLooper());
    private final Runnable checkUnread = this::checkUnread;
    // Unread messages when we last notified or the screen was closed, so that only new ones are announced.
    private static volatile int notifiedUnread;

    private final ConnectivityManager.NetworkCallback changes = new ConnectivityManager.NetworkCallback() {
        @Override public void onAvailable(Network n) { updateNetwork(); }
        @Override public void onLost(Network n) { updateNetwork(); }
        @Override public void onCapabilitiesChanged(Network n, NetworkCapabilities c) { updateNetwork(); }
    };

    /** The one Chat of this process, opened on first use. */
    static synchronized Chat chat(Context context) throws Exception {
        if (chat == null) {
            Context app = context.getApplicationContext();
            FieldLogs logs = fieldLogs(app);
            // elapsedRealtime counts deep sleep; System.nanoTime, the default, does not.
            chat = new Chat(app.getFilesDir(), c -> new Net(c, SystemClock::elapsedRealtime, null), true,
                    logs == null ? null : logs::event, new AndroidKeys());
            if (logs != null) {
                chat.enableRelay();
                describeDevice(logs);
                logRights(app);
            }
        }
        return chat;
    }

    /** What the field test report shows about this phone. */
    private static void describeDevice(FieldLogs logs) {
        logs.event(("DEVICE Android " + Build.VERSION.RELEASE + " " + Build.MANUFACTURER + " " + Build.MODEL).replaceAll("[^A-Za-z0-9 ._-]", "_"));
        try {
            logs.event("KEYS hardware=" + AndroidKeys.inHardware());
        } catch (Exception e) {
            logs.event("KEYS unknown");
        }
    }

    /** Whether messages can come while the app is closed; for the report too. */
    static void logRights(Context context) {
        String now = "RIGHTS background=" + BackgroundRights.canRun(context) + " notifications=" + BackgroundRights.canNotify(context);
        if (fieldLogs != null && !now.equals(loggedRights)) {
            loggedRights = now;
            fieldLogs.event(now);
        }
    }

    /** Diagnostics are on only in the field test build. */
    static synchronized FieldLogs fieldLogs(Context context) {
        if (fieldLogs == null && context.getPackageName().endsWith(".field")) {
            fieldLogs = FieldLogs.get(context.getApplicationContext());
        }
        return fieldLogs;
    }

    static void start(Context context) {
        context.startForegroundService(new Intent(context, Background.class));
    }

    @Override
    public void onCreate() {
        super.onCreate();
        startForeground(NOTIFICATION, notification());
        try {
            chat(this);
        } catch (Exception e) {
            stopSelf(); // the screen shows the error when it opens
            return;
        }
        connections = getSystemService(ConnectivityManager.class);
        // Chat calls this under its lock, so the count is taken later on the main thread.
        chat.onChange = () -> {
            main.removeCallbacks(checkUnread);
            main.postDelayed(checkUnread, 500);
        };
        connections.registerDefaultNetworkCallback(changes, main);
        updateNetwork();
        scheduleWake(this);
    }

    @Override
    public int onStartCommand(Intent intent, int flags, int startId) {
        if (connections != null) {
            updateNetwork(); // the screen starts us again after the profile is created
        }
        return START_STICKY; // if Android kills the process for memory, it starts the service again later
    }

    @Override
    public void onDestroy() {
        if (connections != null) {
            connections.unregisterNetworkCallback(changes);
        }
        getSystemService(AlarmManager.class).cancel(wakeIntent(this));
        synchronized (Background.class) {
            if (chat != null) {
                chat.onChange = null;
                chat.close();
                chat = null;
            }
        }
        super.onDestroy();
    }

    @Override
    public IBinder onBind(Intent intent) {
        return null;
    }

    private void updateNetwork() {
        Chat c;
        synchronized (Background.class) {
            c = chat;
        }
        if (c == null) {
            return;
        }
        Network network = connections.getActiveNetwork();
        NetworkCapabilities caps = network == null ? null : connections.getNetworkCapabilities(network);
        String type = caps == null ? "OFFLINE"
                : caps.hasTransport(NetworkCapabilities.TRANSPORT_WIFI) ? "WIFI"
                : caps.hasTransport(NetworkCapabilities.TRANSPORT_CELLULAR) ? "CELL" : "OTHER";
        c.network(type, network);
        if (fieldLogs != null && type.equals("CELL")) {
            String operator = getSystemService(TelephonyManager.class).getNetworkOperator(); // country and network codes
            if (!operator.isEmpty() && !operator.equals(loggedOperator)) {
                loggedOperator = operator;
                fieldLogs.event("OPERATOR " + operator);
            }
        }
    }

    private Notification notification() {
        NotificationManager manager = getSystemService(NotificationManager.class);
        // Lowest importance: no sound and no icon in the status bar, only a line in the shade.
        manager.createNotificationChannel(new NotificationChannel(CHANNEL, "Работа в фоне", NotificationManager.IMPORTANCE_MIN));
        Intent open = new Intent(this, Phone.class).setFlags(Intent.FLAG_ACTIVITY_SINGLE_TOP);
        return new Notification.Builder(this, CHANNEL)
                .setSmallIcon(android.R.drawable.stat_notify_chat)
                .setContentTitle("Чаты на связи")
                .setContentText("Принимает сообщения и хранит почту друзей")
                .setContentIntent(PendingIntent.getActivity(this, 0, open, PendingIntent.FLAG_IMMUTABLE))
                .setOngoing(true)
                .build();
    }

    // ---- New messages -----------------------------------------------------------------------

    /**
     * Shows who wrote, not what: the text stays inside the app. One
     * notification for all chats; it goes away when the user opens the app.
     */
    private void checkUnread() {
        Chat c;
        synchronized (Background.class) {
            c = chat;
        }
        if (c == null) {
            return;
        }
        List<String> from = new ArrayList<>();
        int total = unread(c, from);
        NotificationManager manager = getSystemService(NotificationManager.class);
        if (total == 0) {
            manager.cancel(MESSAGE_NOTIFICATION);
        } else if (total > notifiedUnread && !screenOpen) {
            manager.createNotificationChannel(new NotificationChannel(MESSAGES, "Новые сообщения", NotificationManager.IMPORTANCE_HIGH));
            Intent open = new Intent(this, Phone.class).setFlags(Intent.FLAG_ACTIVITY_SINGLE_TOP);
            manager.notify(MESSAGE_NOTIFICATION, new Notification.Builder(this, MESSAGES)
                    .setSmallIcon(android.R.drawable.stat_notify_chat)
                    .setContentTitle(from.size() == 1 ? from.get(0) : "Сообщения в " + from.size() + " чатах")
                    .setContentText("Новых сообщений: " + total)
                    .setNumber(total)
                    .setContentIntent(PendingIntent.getActivity(this, 1, open, PendingIntent.FLAG_IMMUTABLE))
                    .setAutoCancel(true)
                    .build());
        }
        notifiedUnread = total;
    }

    /** Unread messages in all chats; the titles of chats that have them go to `from`. */
    private static int unread(Chat c, List<String> from) {
        int total = 0;
        for (String id : c.conversations()) {
            int n = c.unread(id);
            if (n > 0) {
                total += n;
                from.add(c.title(id));
            }
        }
        return total;
    }

    /** Phone calls this when its screen is shown or hidden. */
    static void screen(Context context, boolean open) {
        screenOpen = open;
        if (open) {
            context.getSystemService(NotificationManager.class).cancel(MESSAGE_NOTIFICATION);
            return;
        }
        Chat c;
        synchronized (Background.class) {
            c = chat;
        }
        if (c != null) {
            notifiedUnread = unread(c, new ArrayList<>()); // what the user has already seen on screen
        }
    }

    // ---- Waking from deep sleep ----------------------------------------------------------------

    private static PendingIntent wakeIntent(Context context) {
        Intent intent = new Intent(context, Wake.class);
        return PendingIntent.getBroadcast(context, 0, intent, PendingIntent.FLAG_IMMUTABLE | PendingIntent.FLAG_UPDATE_CURRENT);
    }

    /** One alarm at a time; each one schedules the next. Inexact, so it needs no special permission. */
    private static void scheduleWake(Context context) {
        long interval;
        synchronized (Background.class) {
            if (chat == null) {
                return;
            }
            interval = chat.settings.greetMs;
        }
        context.getSystemService(AlarmManager.class).setAndAllowWhileIdle(
                AlarmManager.ELAPSED_REALTIME_WAKEUP, SystemClock.elapsedRealtime() + interval, wakeIntent(context));
    }

    /**
     * Keeps the CPU on for AWAKE_MS. The transport thread runs in that time,
     * sees by its clock that a greeting is due and greets the mailbox nodes.
     */
    public static final class Wake extends BroadcastReceiver {
        @Override
        public void onReceive(Context context, Intent intent) {
            PowerManager power = context.getSystemService(PowerManager.class);
            power.newWakeLock(PowerManager.PARTIAL_WAKE_LOCK, "mesh:greet").acquire(AWAKE_MS); // released by the timeout
            scheduleWake(context);
        }
    }

    /** Starts the service after a reboot, so that mail does not wait until the user opens the app. */
    public static final class Boot extends BroadcastReceiver {
        @Override
        public void onReceive(Context context, Intent intent) {
            if (Intent.ACTION_BOOT_COMPLETED.equals(intent.getAction())) {
                start(context);
            }
        }
    }
}
