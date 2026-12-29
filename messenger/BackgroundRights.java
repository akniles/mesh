package mesh.direct;

import android.app.Activity;
import android.app.ActivityManager;
import android.app.NotificationManager;
import android.content.ActivityNotFoundException;
import android.content.Context;
import android.content.Intent;
import android.content.pm.PackageManager;
import android.net.Uri;
import android.os.Build;
import android.os.PowerManager;
import android.provider.Settings;
import java.util.ArrayDeque;
import java.util.Arrays;
import java.util.Deque;
import java.util.HashSet;
import java.util.Locale;
import java.util.Set;

/**
 * What the user must allow so that messages come while the app is closed.
 *
 * - No battery limits. Otherwise Android puts off our wake-ups for hours, and
 *   a mailbox node closes the connection of a phone that keeps silent.
 * - Notifications. Otherwise a message comes and nobody knows.
 * - Some makers stop apps in their own way and have one more switch. Android
 *   cannot tell us whether it is on, so we can only explain where it is.
 *
 * Phone shows a card while something is missing and leads through the steps
 * one by one: each opens a system screen, and the next one comes when the user
 * is back.
 */
final class BackgroundRights {
    private static final String NOTIFY = "android.permission.POST_NOTIFICATIONS";
    private static final int NOTIFY_SINCE = 33; // before Android 13 notifications are on unless the user turns them off
    private static final Set<String> MAKERS_WITH_OWN_SWITCH = new HashSet<>(Arrays.asList(
            "xiaomi", "redmi", "poco", "huawei", "honor", "oppo", "realme", "oneplus", "vivo", "iqoo", "meizu", "tecno", "infinix"));

    interface Step {
        void open();
    }

    private final Activity screen;
    private final Deque<Step> steps = new ArrayDeque<>();

    BackgroundRights(Activity screen) {
        this.screen = screen;
    }

    static boolean canRun(Context context) {
        return context.getSystemService(PowerManager.class).isIgnoringBatteryOptimizations(context.getPackageName())
                && !context.getSystemService(ActivityManager.class).isBackgroundRestricted();
    }

    static boolean canNotify(Context context) {
        return context.getSystemService(NotificationManager.class).areNotificationsEnabled();
    }

    static boolean complete(Context context) {
        return canRun(context) && canNotify(context);
    }

    static boolean makerHasOwnSwitch() {
        return MAKERS_WITH_OWN_SWITCH.contains(Build.MANUFACTURER.toLowerCase(Locale.ROOT));
    }

    /** Starts from the first thing that is missing; `makerSwitch` explains the maker's own one, last. */
    void ask(Step makerSwitch) {
        steps.clear();
        if (!canNotify(screen)) {
            steps.add(this::askToNotify);
        }
        if (screen.getSystemService(ActivityManager.class).isBackgroundRestricted()) {
            steps.add(this::openAppSettings);
        }
        if (!screen.getSystemService(PowerManager.class).isIgnoringBatteryOptimizations(screen.getPackageName())) {
            steps.add(() -> open(new Intent(Settings.ACTION_REQUEST_IGNORE_BATTERY_OPTIMIZATIONS, thisApp())));
        }
        if (makerHasOwnSwitch()) {
            steps.add(makerSwitch);
        }
        next();
    }

    /** Call when the screen is shown again. */
    void next() {
        Step step = steps.poll();
        if (step != null) {
            step.open();
        }
    }

    void openAppSettings() {
        open(new Intent(Settings.ACTION_APPLICATION_DETAILS_SETTINGS, thisApp()));
    }

    private void askToNotify() {
        boolean canAsk = Build.VERSION.SDK_INT >= NOTIFY_SINCE
                && screen.checkSelfPermission(NOTIFY) != PackageManager.PERMISSION_GRANTED
                && (screen.shouldShowRequestPermissionRationale(NOTIFY) || !askedBefore());
        if (canAsk) {
            screen.requestPermissions(new String[]{NOTIFY}, 0);
        } else { // after two refusals Android shows no question any more
            open(new Intent(Settings.ACTION_APP_NOTIFICATION_SETTINGS).putExtra(Settings.EXTRA_APP_PACKAGE, screen.getPackageName()));
        }
    }

    private boolean askedBefore() {
        android.content.SharedPreferences saved = screen.getSharedPreferences("phone", Context.MODE_PRIVATE);
        boolean asked = saved.getBoolean("asked-notifications", false);
        saved.edit().putBoolean("asked-notifications", true).apply();
        return asked;
    }

    private Uri thisApp() {
        return Uri.parse("package:" + screen.getPackageName());
    }

    private void open(Intent settings) {
        try {
            screen.startActivity(settings);
        } catch (ActivityNotFoundException e) {
            next(); // this phone has no such screen
        }
    }
}
