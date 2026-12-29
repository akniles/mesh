package mesh.direct;

import android.app.Activity;
import android.app.AlertDialog;
import android.content.*;
import android.content.res.ColorStateList;
import android.graphics.Bitmap;
import android.graphics.BitmapFactory;
import android.graphics.Typeface;
import android.graphics.drawable.GradientDrawable;
import android.graphics.drawable.RippleDrawable;
import android.net.*;
import android.os.*;
import android.text.InputFilter;
import android.text.InputType;
import android.text.TextUtils;
import android.util.LruCache;
import android.view.*;
import android.view.inputmethod.InputMethodManager;
import android.widget.*;
import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.IOException;
import java.io.InputStream;
import java.text.SimpleDateFormat;
import java.util.*;
import mesh.core.Vault;

public final class Phone extends Activity {
    private static final int PAPER = 0xfff2f6f7, WHITE = 0xffffffff, INK = 0xff142e3b,
            MUTED = 0xff506572, TEAL = 0xff006d65, MINT = 0xffd5f3eb;
    private static final int PICK_PICTURE = 1;
    private static final String[] REACTIONS = {"👍", "❤", "😂", "😮", "😢", "🔥"};
    private static final String NOTICE = "Без интернета чат работает только в локальной сети. "
            + "С интернетом сообщения идут напрямую или ждут на устройствах других пользователей: те видят IP-адреса, "
            + "время и кто кому пишет, но не текст. Если собеседника не найти, приложение ищет его через публичные "
            + "MQTT-серверы: они видят IP-адрес и время. Сообщения через них не идут.";
    private final Handler ui = new Handler(Looper.getMainLooper());
    private Chat chat;
    private FieldLogs fieldLogs;
    private final BackgroundRights rights = new BackgroundRights(this);
    private boolean active, sending;
    private String peer;
    private LinearLayout contacts;
    private List<String> previous;
    private ScrollView history;
    private LinearLayout entriesView;
    private List<Chat.Entry> shownEntries; // chat.entries returns the same list until something changes
    private TextView status, mode;
    private EditText input;
    private final Map<String,String> drafts = new HashMap<>();
    // Decoded pictures by file path; a quarter of the app's memory at most.
    private final LruCache<String, Bitmap> pictures = new LruCache<String, Bitmap>((int) (Runtime.getRuntime().maxMemory() / 4)) {
        @Override protected int sizeOf(String path, Bitmap bitmap) { return bitmap.getByteCount(); }
    };

    private final Runnable tick = new Runnable() {
        @Override public void run() {
            if (!active || chat == null) return;
            if (peer != null) refreshChat(false);
            else if (contacts != null) refreshContacts();
            ui.postDelayed(this, 1000);
        }
    };
    @Override public void onCreate(Bundle state) {
        super.onCreate(state);
        getWindow().setStatusBarColor(INK);
        getWindow().setNavigationBarColor(INK);
        fieldLogs = Background.fieldLogs(this);
        try { chat = Background.chat(this); }
        catch (Vault.OldProfile e) { startAgain(); return; }
        catch (Exception e) {
            LinearLayout box = page();
            label(box, "Не удалось открыть чаты", 24, INK, true);
            action(box, "Закрыть", true, v -> finish());
            return;
        }
        Background.start(this); // the transport keeps running after the screen is closed
        if (!chat.name().isEmpty()) explainBackground();
        String saved = state == null ? null : state.getString("peer");
        if (chat.name().isEmpty()) setup();
        else if (saved != null && Arrays.asList(chat.conversations()).contains(saved)) {
            drafts.put(saved, state.getString("draft", ""));
            open(saved);
        } else home();
    }
    /** Files of version 0.6 and older cannot be continued: encryption is different. */
    private void startAgain() {
        LinearLayout box = page();
        label(box, "Новая версия шифрует иначе", 24, INK, true);
        label(box, Texts.OLD_PROFILE, 16, MUTED, false);
        action(box, "Удалить и начать заново", true, v -> {
            try { OldProfile.delete(getFilesDir()); }
            catch (IOException e) { toast("Не удалось удалить старые файлы"); return; }
            recreate();
        });
        action(box, "Закрыть", false, v -> finish());
    }
    @Override protected void onSaveInstanceState(Bundle out) {
        super.onSaveInstanceState(out);
        if (peer != null && input != null) {
            out.putString("peer", peer);
            out.putString("draft", input.getText().toString());
        }
    }
    private android.net.wifi.WifiManager.MulticastLock lock;
    @Override protected void onResume() {
        super.onResume();
        try {
            android.net.wifi.WifiManager wifi=getApplicationContext().getSystemService(android.net.wifi.WifiManager.class);
            lock=wifi.createMulticastLock("mesh-lan");lock.acquire();
        } catch(Exception ignored){}
        if (chat != null) {
            // Android may have stopped the service while this screen was hidden; then it opens a new Chat.
            Background.start(this);
            try { chat = Background.chat(this); } catch (Exception e) { finish(); return; }
        }
        Background.screen(this, true);
        if (fieldLogs != null) fieldLogs.event("FOREGROUND");
        active = true;
        rights.next();
        Background.logRights(this);
        tick.run();
    }
    @Override protected void onPause() {
        if(lock!=null && lock.isHeld())lock.release();
        Background.screen(this, false);
        if (fieldLogs != null) fieldLogs.event("BACKGROUND");
        active = false;
        ui.removeCallbacks(tick);
        super.onPause(); // Keep transport and network callbacks live while sharing links.
    }
    // No onDestroy: the Chat belongs to Background and outlives this screen.
    /** Once by itself, after the profile is made; later the card on the first screen reminds. */
    private void explainBackground() {
        SharedPreferences saved = getSharedPreferences("phone", MODE_PRIVATE);
        if (BackgroundRights.complete(this) || saved.getBoolean("explained-background", false)) return;
        saved.edit().putBoolean("explained-background", true).apply();
        askForBackground();
    }
    private void askForBackground() {
        new AlertDialog.Builder(this).setTitle(Texts.BACKGROUND_TITLE).setMessage(Texts.BACKGROUND)
                .setNegativeButton("Не сейчас", null)
                .setPositiveButton("Разрешить", (d, w) -> rights.ask(this::explainMakerSwitch)).show();
    }
    private void explainMakerSwitch() {
        new AlertDialog.Builder(this).setTitle("Ещё один шаг").setMessage(Texts.MAKER_SWITCH)
                .setNegativeButton("Не сейчас", null)
                .setPositiveButton("Открыть настройки", (d, w) -> rights.openAppSettings()).show();
    }
    @Override public void onBackPressed() {
        if (peer != null) home(); else super.onBackPressed();
    }

    private int dp(int value) { return Math.round(value * getResources().getDisplayMetrics().density); }
    private GradientDrawable shape(int color, int radius) {
        GradientDrawable bg = new GradientDrawable();
        bg.setColor(color);
        bg.setCornerRadius(dp(radius));
        return bg;
    }
    private LinearLayout layout(boolean row, int pad) {
        LinearLayout l = new LinearLayout(this);
        l.setOrientation(row ? LinearLayout.HORIZONTAL : LinearLayout.VERTICAL);
        if (row) l.setGravity(Gravity.CENTER_VERTICAL);
        l.setPadding(dp(pad), dp(pad), dp(pad), dp(pad));
        return l;
    }
    private LinearLayout page() {
        ScrollView scroll = new ScrollView(this);
        scroll.setBackgroundColor(PAPER);
        LinearLayout body = layout(false, 18);
        scroll.addView(body);
        setContentView(scroll);
        return body;
    }
    private void block(LinearLayout parent, View v, int gap) {
        LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(-1, -2);
        lp.topMargin = dp(gap);
        parent.addView(v, lp);
    }
    private void style(TextView v, String text, int size, int color, boolean bold) {
        v.setText(text);
        v.setTextColor(color);
        v.setTextSize(size);
        if (bold) v.setTypeface(Typeface.create("sans-serif-medium", Typeface.NORMAL));
        v.setLineSpacing(dp(2), 1f);
    }
    private TextView label(LinearLayout parent, String text, int size, int color, boolean bold) {
        TextView v = new TextView(this);
        style(v, text, size, color, bold);
        block(parent, v, size >= 20 ? 16 : 4);
        return v;
    }
    private TextView button(String title, boolean strong, View.OnClickListener click) {
        Button v = new Button(this);
        v.setAllCaps(false);
        v.setStateListAnimator(null);
        v.setMinWidth(0);
        v.setMinimumWidth(dp(48));
        v.setMinimumHeight(dp(48));
        v.setPadding(dp(13), dp(10), dp(13), dp(10));
        style(v, title, 15, strong ? WHITE : TEAL, true);
        v.setBackground(new RippleDrawable(ColorStateList.valueOf(0x25000000), shape(strong ? TEAL : MINT, 16), null));
        v.setOnClickListener(click);
        return v;
    }
    private void action(LinearLayout parent, String text, boolean strong, View.OnClickListener click) {
        block(parent, button(text, strong, click), 10);
    }
    private EditText field(String hint, int limit) {
        EditText v = new EditText(this);
        style(v, "", 16, INK, false);
        v.setHint(hint);
        v.setHintTextColor(MUTED);
        v.setBackground(shape(WHITE, 16));
        v.setPadding(dp(14), dp(12), dp(14), dp(12));
        v.setMinHeight(dp(48));
        v.setFilters(new InputFilter[]{new InputFilter.LengthFilter(limit)});
        return v;
    }
    private void toast(String message) { Toast.makeText(this, message, Toast.LENGTH_SHORT).show(); }
    private CheckBox permission(LinearLayout box, boolean enabled) {
        CheckBox option = new CheckBox(this);
        style(option, "Связь через интернет", 16, INK, true);
        option.setMinHeight(dp(48));
        option.setButtonTintList(ColorStateList.valueOf(TEAL));
        option.setChecked(enabled);
        block(box, option, 12);
        label(box, NOTICE, 14, MUTED, false);
        if(fieldLogs!=null)label(box, Texts.FIELD_TEST, 14, MUTED, false);
        return option;
    }
    private void setup() {
        LinearLayout box = page();
        label(box, "Личные чаты", 30, INK, true);
        label(box, "Как вас будут видеть собеседники?", 16, MUTED, false);
        EditText name = field("Ваше имя", 32);
        name.setSingleLine(true);
        block(box, name, 16);
        CheckBox internet = permission(box, false);
        action(box, "Продолжить", true, v -> {
            String value = name.getText().toString().trim();
            if (value.isEmpty()) { name.setError("Введите имя"); return; }
            try { chat.setup(value, internet.isChecked()); }
            catch (Exception e) { toast("Не удалось сохранить профиль. Проверьте имя."); return; }
            Background.start(this);
            home();
            explainBackground();
        });
    }
    private String modeTitle() { return chat.internet() ? "Интернет и локальная сеть  ·  Изменить" : "Только локальная сеть  ·  Изменить"; }
    private void settings() {
        ScrollView scroll = new ScrollView(this);
        LinearLayout box = layout(false, 20);
        scroll.addView(box);
        CheckBox option = permission(box, chat.internet());
        new AlertDialog.Builder(this).setTitle("Настройки связи").setView(scroll)
                .setNegativeButton("Отмена", null).setPositiveButton("Сохранить", (d, w) -> {
                    chat.internet(option.isChecked());
                    mode.setText(modeTitle());
                }).show();
    }
    private void home() {
        if (peer != null) drafts.put(peer, input.getText().toString());
        peer = null;
        chat.viewing("");
        View focus = getCurrentFocus();
        if (focus != null) getSystemService(InputMethodManager.class).hideSoftInputFromWindow(focus.getWindowToken(), 0);
        LinearLayout body = page();
        LinearLayout profile = layout(false, 16);
        profile.setBackground(shape(INK, 22));
        block(body, profile, 0);
        label(profile, "МОЙ ПРОФИЛЬ", 12, MINT, true).setLetterSpacing(.1f);
        label(profile, chat.name(), 24, WHITE, true);
        mode = button(modeTitle(), false, v -> settings());
        block(profile, mode, 12);
        action(body, Texts.INVITE, true, v -> invite());
        action(body, "Добавить из буфера", false, v -> addPeer());
        action(body, "Новая группа", false, v -> newGroup());
        action(body, "Новый канал", false, v -> newChannel());
        action(body, Texts.PUBLIC_LINK_TITLE, false, v -> publicLink());
        label(body, "Чаты", 24, INK, true);
        contacts = layout(false, 0);
        block(body, contacts, 0);
        previous = null;
        refreshContacts();
        if (!chat.blocked().isEmpty()) action(body, "Заблокированные", false, v -> showBlocked());
        if (fieldLogs != null) action(body, "Диагностика теста", false, v -> fieldSettings());
        action(body, "Поделиться логами", false, v -> shareLogs());
    }
    private void refreshContacts() {
        boolean silentWhenClosed = !BackgroundRights.complete(this), flooded = chat.tooManyRequests();
        List<String> rows = new ArrayList<>();
        for (String id : chat.conversations()) {
            rows.add(id);
            rows.add(chat.title(id));
            rows.add(chat.status(id));
            rows.add(Integer.toString(chat.unread(id)));
        }
        List<String> shown = new ArrayList<>(rows);
        shown.add(silentWhenClosed + " " + flooded);
        if (shown.equals(previous)) return;
        previous = shown;
        contacts.removeAllViews();
        if (silentWhenClosed) warning(Texts.BACKGROUND_MISSING, "Разрешить", this::askForBackground);
        if (flooded) warning(Texts.TOO_MANY_REQUESTS, Texts.REJECT_ALL, this::rejectAll);
        if (rows.isEmpty()) label(contacts, "Здесь пока нет чатов. Нажмите «Пригласить друга» и отправьте ему приглашение. Если приглашение или ссылку на канал прислали вам, скопируйте сообщение и нажмите «Добавить из буфера».", 15, MUTED, false);
        for (int i = 0; i < rows.size(); i += 4) {
            String id = rows.get(i), count = rows.get(i + 3);
            LinearLayout card = layout(true, 14);
            card.setBackground(new RippleDrawable(ColorStateList.valueOf(0x17006d65), shape(WHITE, 18), null));
            card.setOnClickListener(v -> open(id));
            LinearLayout details = layout(false, 0);
            card.addView(details, new LinearLayout.LayoutParams(0, -2, 1));
            label(details, rows.get(i+1), 17, INK, true);
            label(details, rows.get(i+2), 14, MUTED, false);
            if (!count.equals("0")) {
                TextView badge = new TextView(this);
                style(badge, count, 14, WHITE, true);
                badge.setContentDescription("Непрочитанных: " + count);
                badge.setBackground(shape(TEAL, 20));
                badge.setPadding(dp(10), dp(4), dp(10), dp(4));
                card.addView(badge);
            }
            block(contacts, card, 8);
        }
    }
    private void warning(String text, String button, Runnable click) {
        LinearLayout card = layout(false, 14);
        card.setBackground(shape(WHITE, 18));
        label(card, text, 15, INK, false);
        action(card, button, true, v -> click.run());
        block(contacts, card, 8);
    }
    private void rejectAll() {
        new AlertDialog.Builder(this).setTitle("Отклонить все запросы?").setMessage(Texts.REJECT_ALL_EXPLAINED)
                .setNegativeButton("Отмена", null)
                .setPositiveButton("Отклонить", (d, w) -> background(() -> chat.rejectAllAndReplaceLink(), "Не удалось отклонить запросы", this::home))
                .show();
    }
    private void invite() {
        String[] link = new String[1];
        background(() -> link[0] = chat.invitation(), "Не удалось создать приглашение",
                () -> linkDialog(Texts.INVITE, chat.linkAdvice(true), Texts.invitation(link[0])).show());
    }
    private void publicLink() {
        linkDialog(Texts.PUBLIC_LINK_TITLE, chat.linkAdvice(false), chat.link()).setNegativeButton("Заменить", (d, w) -> replaceLink()).show();
    }
    private void replaceLink() {
        new AlertDialog.Builder(this).setTitle("Заменить ссылку?")
                .setMessage(Texts.REPLACE_LINK)
                .setNegativeButton("Отмена", null)
                .setPositiveButton("Заменить", (d, w) -> background(() -> chat.replaceLink(), "Не удалось заменить ссылку", this::publicLink))
                .show();
    }
    private void showLink(String title, String advice, String link) {
        linkDialog(title, advice, link).show();
    }
    private AlertDialog.Builder linkDialog(String title, String advice, String link) {
        return new AlertDialog.Builder(this).setTitle(title).setMessage(advice + "\n\n" + link)
                .setNeutralButton("Копировать", (d, w) -> {
                    getSystemService(ClipboardManager.class).setPrimaryClip(ClipData.newPlainText(title, link));
                    if (Build.VERSION.SDK_INT < 33) toast("Ссылка скопирована");
                }).setPositiveButton("Поделиться", (d, w) -> share(new Intent(Intent.ACTION_SEND).putExtra(Intent.EXTRA_TEXT, link), title));
    }

    /** Runs slow work on Chat's storage thread; `done` runs on the screen's thread if it succeeded. */
    private void background(Chat.Task task, String failureText, Runnable done) {
        chat.async(task, failure -> ui.post(() -> {
            if (chat == null || isDestroyed()) return;
            if (failure == null) done.run();
            else toast(failure instanceof IOException && failure.getMessage() != null ? failure.getMessage() : failureText);
        }));
    }

    private void newGroup() {
        List<String> ids = chat.contacts();
        if (ids.isEmpty()) { toast("Сначала добавьте собеседников"); return; }
        ScrollView scroll = new ScrollView(this);
        LinearLayout box = layout(false, 20);
        scroll.addView(box);
        EditText title = field("Название группы", Content.MAX_TITLE);
        title.setSingleLine(true);
        block(box, title, 0);
        label(box, "Участники", 14, MUTED, false);
        List<CheckBox> choices = new ArrayList<>();
        for (String id : ids) {
            CheckBox c = new CheckBox(this);
            style(c, chat.title(id), 16, INK, false);
            c.setMinHeight(dp(48));
            c.setButtonTintList(ColorStateList.valueOf(TEAL));
            block(box, c, 0);
            choices.add(c);
        }
        AlertDialog dialog = new AlertDialog.Builder(this).setTitle("Новая группа").setView(scroll)
                .setNegativeButton("Отмена", null).setPositiveButton("Создать", null).create();
        dialog.show();
        dialog.getButton(AlertDialog.BUTTON_POSITIVE).setOnClickListener(v -> {
            String name = title.getText().toString().trim();
            List<String> members = new ArrayList<>();
            for (int i = 0; i < ids.size(); i++) if (choices.get(i).isChecked()) members.add(ids.get(i));
            if (name.isEmpty()) { title.setError("Введите название"); return; }
            if (members.isEmpty()) { toast("Выберите хотя бы одного участника"); return; }
            dialog.dismiss();
            String[] created = new String[1];
            background(() -> created[0] = chat.createGroup(name, members), "Не удалось создать группу", () -> open(created[0]));
        });
    }

    private void newChannel() {
        LinearLayout box = layout(false, 20);
        EditText title = field("Название канала", Content.MAX_TITLE);
        title.setSingleLine(true);
        block(box, title, 0);
        label(box, "Читать канал сможет каждый, у кого есть ссылка, до " + chat.settings.channelMaxSubscribers
                + " подписчиков. Писать — только вы.", 14, MUTED, false);
        AlertDialog dialog = new AlertDialog.Builder(this).setTitle("Новый канал").setView(box)
                .setNegativeButton("Отмена", null).setPositiveButton("Создать", null).create();
        dialog.show();
        dialog.getButton(AlertDialog.BUTTON_POSITIVE).setOnClickListener(v -> {
            String name = title.getText().toString().trim();
            if (name.isEmpty()) { title.setError("Введите название"); return; }
            dialog.dismiss();
            String[] created = new String[1];
            background(() -> created[0] = chat.createChannel(name), "Не удалось создать канал", () -> open(created[0]));
        });
    }

    private void channelLink() {
        String link;
        try { link = chat.channelLink(peer); }
        catch (IOException e) { toast("Не удалось подготовить ссылку"); return; }
        if (link == null) {
            new AlertDialog.Builder(this).setTitle("Ссылка на канал")
                    .setMessage("Ссылка появится, когда у вас будут почтовые узлы: включите интернет и подождите.")
                    .setPositiveButton("Понятно", null).show();
            return;
        }
        showLink("Ссылка на канал", "По этой ссылке канал сможет читать любой. Новые почтовые узлы попадут только в новую ссылку.", link);
    }

    private void leaveGroup() {
        String id = peer;
        new AlertDialog.Builder(this).setTitle("Покинуть группу?").setMessage("Новые сообщения группы перестанут приходить.")
                .setNegativeButton("Отмена", null)
                .setPositiveButton("Покинуть", (d, w) -> background(() -> chat.leaveGroup(id), "Не удалось покинуть группу", this::home))
                .show();
    }

    private void unfollow() {
        String id = peer;
        new AlertDialog.Builder(this).setTitle("Отписаться от канала?").setMessage("Посты канала на этом устройстве будут удалены из списка.")
                .setNegativeButton("Отмена", null)
                .setPositiveButton("Отписаться", (d, w) -> { chat.unfollow(id); home(); })
                .show();
    }

    // ---- Strangers and keys -----------------------------------------------------------------

    private void acceptRequest(String id) {
        new AlertDialog.Builder(this).setTitle("Принять контакт?").setMessage(chat.requestNotice(id))
                .setNegativeButton("Отмена", null)
                .setPositiveButton("Принять", (d, w) -> background(() -> chat.acceptRequest(id), "Не удалось принять контакт", () -> open(id)))
                .show();
    }

    private void block(String id) {
        new AlertDialog.Builder(this).setTitle("Заблокировать?")
                .setMessage(Texts.block(chat.title(id)))
                .setNegativeButton("Отмена", null)
                .setPositiveButton("Заблокировать", (d, w) -> background(() -> chat.block(id), "Не удалось заблокировать", this::home))
                .show();
    }

    private void showBlocked() {
        List<String> ids = chat.blocked();
        String[] names = new String[ids.size()];
        for (int i = 0; i < names.length; i++) names[i] = chat.title(ids.get(i));
        new AlertDialog.Builder(this).setTitle("Кого разблокировать?").setNegativeButton("Закрыть", null)
                .setItems(names, (d, which) -> background(() -> chat.unblock(ids.get(which)), "Не удалось разблокировать", this::home))
                .show();
    }

    private void contactMenu(String id) {
        new AlertDialog.Builder(this).setTitle(chat.title(id)).setItems(new String[]{"Сверить ключи", "Заблокировать"},
                (d, which) -> { if (which == 0) compareKeys(id); else block(id); }).show();
    }

    private void compareKeys(String id) {
        String number;
        try { number = chat.safetyNumber(id); }
        catch (Exception e) { toast("Не удалось показать число"); return; }
        if (number == null) { toast(Texts.NO_NUMBER_YET); return; }
        LinearLayout box = layout(false, 20);
        label(box, Texts.COMPARE_KEYS, 15, MUTED, false);
        TextView digits = label(box, number, 20, INK, false);
        digits.setTypeface(Typeface.MONOSPACE);
        digits.setTextIsSelectable(true);
        new AlertDialog.Builder(this).setTitle(chat.isVerified(id) ? "Ключи уже сверены" : "Сверка ключей").setView(box)
                .setNeutralButton("Закрыть", null)
                .setNegativeButton("Не совпадает", (d, w) -> background(() -> chat.setVerified(id, false), "Не удалось сохранить", this::keysDiffer))
                .setPositiveButton("Совпадает", (d, w) -> background(() -> chat.setVerified(id, true), "Не удалось сохранить", () -> open(id)))
                .show();
    }

    private void keysDiffer() {
        new AlertDialog.Builder(this).setTitle("Ключи разные")
                .setMessage(Texts.KEYS_DIFFER)
                .setPositiveButton("Понятно", null).show();
    }

    private void addPeer() {
        try {
            ClipData clip = getSystemService(ClipboardManager.class).getPrimaryClip();
            CharSequence value = clip == null || clip.getItemCount() == 0 ? null : clip.getItemAt(0).getText();
            if (value == null || value.length() == 0) { toast("Сначала скопируйте ссылку собеседника"); return; }
            String id = chat.addLink(value.toString().trim());
            if (id != null && !id.isEmpty()) { open(id); return; }
        } catch (IOException e) {
            toast(e.getMessage() == null ? "Не удалось добавить. Проверьте ссылку." : e.getMessage()); // our own texts, without clipboard data
            return;
        } catch (Exception ignored) { /* Do not expose clipboard data in errors. */ }
        toast("Не удалось добавить. Проверьте ссылку.");
    }
    private void share(Intent intent, String title) {
        try { startActivity(Intent.createChooser(intent.setType("text/plain"), title)); }
        catch (ActivityNotFoundException e) { toast("Нет приложений для отправки"); }
    }
    private void fieldSettings() {
        LinearLayout box = layout(false, 20);
        label(box, Texts.FIELD_TEST, 14, MUTED, false);
        label(box, fieldLogs.status(), 14, TEAL, true);
        EditText url = field("https://…/mesh/logs", 240);
        url.setInputType(InputType.TYPE_CLASS_TEXT | InputType.TYPE_TEXT_VARIATION_URI);
        String current = fieldLogs.endpoint();
        url.setText(current.isEmpty() ? FieldLogs.builtIn(this, "mesh_field_endpoint") : current);
        block(box, url, 8);
        EditText code = field("Код теста", 128);
        code.setInputType(InputType.TYPE_CLASS_TEXT | InputType.TYPE_TEXT_VARIATION_PASSWORD);
        code.setText(FieldLogs.builtIn(this, "mesh_field_code"));
        block(box, code, 8);
        AlertDialog dialog = new AlertDialog.Builder(this).setTitle("Диагностика теста").setView(box)
                .setNegativeButton("Закрыть", null)
                .setNeutralButton("Выключить", (d, w) -> fieldLogs.configure("", ""))
                .setPositiveButton("Включить", null).create();
        dialog.show();
        dialog.getButton(AlertDialog.BUTTON_POSITIVE).setOnClickListener(v -> {
            String address = url.getText().toString().trim();
            String token = code.getText().toString().trim();
            if (!FieldLogs.validEndpoint(address)) { url.setError("Нужен HTTPS-адрес /mesh/logs"); return; }
            if (!token.matches("[A-Za-z0-9_-]{24,128}")) { code.setError("Проверьте код теста"); return; }
            fieldLogs.configure(address, token);
            fieldLogs.event("NETWORK " + chat.network());
            dialog.dismiss();
        });
    }
    private void shareLogs() {
        try {
            Uri uri = Logs.export(this, chat.logs());
            Intent intent = new Intent(Intent.ACTION_SEND).putExtra(Intent.EXTRA_STREAM, uri);
            intent.setClipData(ClipData.newRawUri("Журнал", uri));
            share(intent.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION), "Поделиться логами");
        } catch (Exception e) { toast("Не удалось подготовить журнал"); }
    }
    private void open(String id) {
        peer = id;
        contacts = null;
        chat.viewing(id);
        LinearLayout body = layout(false, 0);
        body.setBackgroundColor(PAPER);
        LinearLayout bar = layout(true, 8);
        bar.setBackgroundColor(INK);
        TextView back = button("←", false, v -> home());
        back.setContentDescription("К списку чатов");
        bar.addView(back);
        LinearLayout info = layout(false, 6);
        bar.addView(info, new LinearLayout.LayoutParams(0, -2, 1));
        TextView title = label(info, chat.title(id), 17, WHITE, true);
        title.setSingleLine();
        title.setEllipsize(TextUtils.TruncateAt.MIDDLE);
        status = label(info, "", 13, MINT, false);
        status.setMaxLines(2);
        if (chat.isChannel(id) && chat.canWrite(id)) bar.addView(button("Ссылка", false, v -> channelLink()));
        else if (chat.isChannel(id)) bar.addView(button("Отписаться", false, v -> unfollow()));
        else if (chat.isGroup(id)) bar.addView(button("Покинуть", false, v -> leaveGroup()));
        else if (!chat.isRequest(id)) {
            TextView menu = button("⋯", false, v -> contactMenu(id));
            menu.setContentDescription("Сверить ключи или заблокировать");
            bar.addView(menu);
        }
        block(body, bar, 0);
        history = new ScrollView(this);
        entriesView = layout(false, 12);
        history.addView(entriesView);
        body.addView(history, new LinearLayout.LayoutParams(-1, 0, 1));
        LinearLayout compose = layout(true, 8);
        TextView picture = button("＋", false, v -> pickPicture());
        picture.setTextSize(21);
        picture.setContentDescription("Отправить картинку");
        LinearLayout.LayoutParams side = new LinearLayout.LayoutParams(-2, -2);
        side.rightMargin = dp(8);
        compose.addView(picture, side);
        input = field("Сообщение", Content.MAX_TEXT);
        input.setInputType(InputType.TYPE_CLASS_TEXT | InputType.TYPE_TEXT_FLAG_MULTI_LINE | InputType.TYPE_TEXT_FLAG_CAP_SENTENCES);
        input.setMaxLines(3);
        input.setText(drafts.remove(id));
        input.setSelection(input.length());
        LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(0, -2, 1);
        lp.rightMargin = dp(8);
        compose.addView(input, lp);
        TextView send = button("↑", true, v -> send());
        send.setTextSize(21);
        send.setContentDescription("Отправить");
        compose.addView(send);
        if (chat.canWrite(id)) {
            block(body, compose, 0);
        } else if (chat.isRequest(id)) {
            LinearLayout answer = layout(false, 12);
            label(answer, chat.requestNotice(id), 14, MUTED, false);
            action(answer, "Принять", true, v -> acceptRequest(id));
            action(answer, "Заблокировать", false, v -> block(id));
            block(body, answer, 0);
        } else {
            LinearLayout note = layout(false, 12);
            label(note, "Только автор пишет в канал", 14, MUTED, false);
            block(body, note, 0);
        }
        setContentView(body);
        shownEntries = null;
        refreshChat(true);
    }
    private void send() {
        String original = input.getText().toString(), text = original.trim(), id = peer;
        if (text.isEmpty() || sending || chat == null) return;
        sending = true;
        chat.sendAsync(id, text, failure -> ui.post(() -> {
            sending = false;
            if (chat == null || isDestroyed()) return;
            if (failure != null) { toast("Не удалось отправить сообщение"); return; }
            if (Objects.equals(peer, id)) {
                if (original.contentEquals(input.getText())) input.setText("");
                refreshChat(true);
            } else if (original.equals(drafts.get(id))) drafts.remove(id);
        }));
    }
    private void refreshChat(boolean forceBottom) {
        String state = chat.status(peer);
        if (!TextUtils.equals(status.getText(), state)) status.setText(state);
        List<Chat.Entry> list = chat.entries(peer);
        boolean follow = forceBottom || !history.canScrollVertically(1);
        if (active && follow && chat.unread(peer) > 0) chat.read(peer);
        if (list == shownEntries && !forceBottom) return;
        shownEntries = list;
        entriesView.removeAllViews();
        if (list.isEmpty()) {
            label(entriesView, chat.canWrite(peer) ? "Начните разговор — напишите первое сообщение." : chat.isRequest(peer) ? Texts.REQUEST_WITHOUT_TEXT : "В канале пока нет постов.", 16, MUTED, false);
        }
        for (Chat.Entry e : list) block(entriesView, entryView(e), 8);
        ScrollView scroll = history;
        if (follow) scroll.post(() -> scroll.scrollTo(0, scroll.getChildAt(0).getHeight()));
    }

    // ---- One line of a conversation -------------------------------------------------------

    private View entryView(Chat.Entry e) {
        LinearLayout box = layout(false, 12);
        box.setBackground(shape(e.own ? MINT : WHITE, 16));
        String time = new SimpleDateFormat("HH:mm", Locale.getDefault()).format(new Date(e.time));
        TextView header = label(box, time + "   " + e.author + (e.delivery.isEmpty() ? "" : "  ·  " + e.delivery), 12, MUTED, false);
        if (e.picture != null) {
            Bitmap bitmap = picture(e.picture);
            if (bitmap != null) {
                ImageView image = new ImageView(this);
                image.setAdjustViewBounds(true);
                image.setImageBitmap(bitmap);
                image.setContentDescription(e.text.isEmpty() ? "Картинка" : "Картинка: " + e.text);
                block(box, image, 6);
            } else {
                label(box, "Не удалось показать картинку", 14, MUTED, false);
            }
        }
        if (!e.note.isEmpty()) label(box, e.note, 14, MUTED, false);
        if (!e.text.isEmpty()) label(box, e.text, 16, INK, false).setTextIsSelectable(true);
        if (!e.reactions.isEmpty()) label(box, e.reactions, 15, TEAL, false);
        if (e.ref != null) {
            // Selectable text takes long presses for itself, so the header and the frame open reactions.
            View.OnLongClickListener react = v -> { chooseReaction(e); return true; };
            box.setOnLongClickListener(react);
            header.setOnLongClickListener(react);
            box.setContentDescription("Удерживайте, чтобы поставить реакцию");
        }
        return box;
    }

    private void chooseReaction(Chat.Entry e) {
        List<String> options = new ArrayList<>(Arrays.asList(REACTIONS));
        if (!e.myReaction.isEmpty()) options.add("Убрать реакцию");
        String id = peer;
        new AlertDialog.Builder(this).setTitle("Реакция").setItems(options.toArray(new String[0]), (d, which) -> {
            String emoji = which < REACTIONS.length ? REACTIONS[which] : "";
            background(() -> chat.react(id, e.ref, emoji), "Не удалось поставить реакцию", () -> { if (id.equals(peer)) refreshChat(false); });
        }).show();
    }

    /** A picture scaled down to the screen width, decoded once and kept in the cache. */
    private Bitmap picture(File file) {
        Bitmap cached = pictures.get(file.getPath());
        if (cached != null) return cached;
        byte[] bytes;
        try { bytes = chat.picture(file); }
        catch (IOException e) { return null; }
        BitmapFactory.Options bounds = new BitmapFactory.Options();
        bounds.inJustDecodeBounds = true;
        BitmapFactory.decodeByteArray(bytes, 0, bytes.length, bounds);
        if (bounds.outWidth <= 0) return null;
        BitmapFactory.Options options = new BitmapFactory.Options();
        options.inSampleSize = sampleSize(bounds.outWidth, getResources().getDisplayMetrics().widthPixels);
        Bitmap bitmap = BitmapFactory.decodeByteArray(bytes, 0, bytes.length, options);
        if (bitmap != null) pictures.put(file.getPath(), bitmap);
        return bitmap;
    }

    /** The largest power of two that keeps `size` at or above `target`. */
    private static int sampleSize(int size, int target) {
        int sample = 1;
        while (size / (sample * 2) >= target) sample *= 2;
        return sample;
    }

    // ---- Sending a picture -----------------------------------------------------------------

    private void pickPicture() {
        Intent pick = new Intent(Intent.ACTION_GET_CONTENT).setType("image/*").addCategory(Intent.CATEGORY_OPENABLE);
        try { startActivityForResult(Intent.createChooser(pick, "Картинка"), PICK_PICTURE); }
        catch (ActivityNotFoundException e) { toast("Нет приложения для выбора картинок"); }
    }

    @Override protected void onActivityResult(int request, int result, Intent data) {
        super.onActivityResult(request, result, data);
        if (request != PICK_PICTURE || result != RESULT_OK || data == null || data.getData() == null || peer == null || chat == null) return;
        Uri uri = data.getData();
        String id = peer, original = input.getText().toString(), caption = original.trim();
        if (caption.length() > Content.MAX_TEXT) { toast("Подпись до " + Content.MAX_TEXT + " символов"); return; }
        if (sending) return;
        sending = true;
        toast("Готовим картинку…");
        chat.async(() -> chat.sendPicture(id, preparePicture(uri), "image/jpeg", caption), failure -> ui.post(() -> {
            sending = false;
            if (chat == null || isDestroyed()) return;
            if (failure != null) {
                toast(failure instanceof IOException && failure.getMessage() != null ? failure.getMessage() : "Не удалось отправить картинку");
                return;
            }
            if (Objects.equals(peer, id)) {
                if (original.contentEquals(input.getText())) input.setText("");
                refreshChat(true);
            }
        }));
    }

    /**
     * Reads the picture, scales it so the longer side is at most
     * mediaMaxSide, and compresses it to JPEG of at most mediaMaxBytes:
     * lower quality first, then smaller size. Runs off the screen's thread.
     */
    private byte[] preparePicture(Uri uri) throws IOException {
        int maxSide = chat.settings.mediaMaxSide, maxBytes = chat.settings.mediaMaxBytes;
        BitmapFactory.Options bounds = new BitmapFactory.Options();
        bounds.inJustDecodeBounds = true;
        try (InputStream in = getContentResolver().openInputStream(uri)) {
            BitmapFactory.decodeStream(in, null, bounds);
        }
        if (bounds.outWidth <= 0 || bounds.outHeight <= 0) throw new IOException("Это не картинка");
        BitmapFactory.Options options = new BitmapFactory.Options();
        options.inSampleSize = sampleSize(Math.max(bounds.outWidth, bounds.outHeight), maxSide);
        Bitmap bitmap;
        try (InputStream in = getContentResolver().openInputStream(uri)) {
            bitmap = BitmapFactory.decodeStream(in, null, options);
        }
        if (bitmap == null) throw new IOException("Не удалось прочитать картинку");
        bitmap = upright(bitmap, uri);
        int side = Math.min(maxSide, Math.max(bitmap.getWidth(), bitmap.getHeight()));
        while (side >= 64) {
            Bitmap scaled = scale(bitmap, side);
            for (int quality = 85; quality >= 40; quality -= 10) {
                ByteArrayOutputStream out = new ByteArrayOutputStream();
                scaled.compress(Bitmap.CompressFormat.JPEG, quality, out);
                if (out.size() <= maxBytes) return out.toByteArray();
            }
            side = side * 3 / 4;
        }
        throw new IOException("Картинку не удалось сжать до " + maxBytes / 1000 + " КБ");
    }

    /** Camera photos are stored sideways with an EXIF note on how to turn them; JPEG we send has no EXIF, so we turn the pixels. */
    private Bitmap upright(Bitmap bitmap, Uri uri) {
        int orientation;
        try (InputStream in = getContentResolver().openInputStream(uri)) {
            orientation = new android.media.ExifInterface(in).getAttributeInt(
                    android.media.ExifInterface.TAG_ORIENTATION, android.media.ExifInterface.ORIENTATION_NORMAL);
        } catch (Exception e) {
            return bitmap; // not a JPEG, or no EXIF
        }
        android.graphics.Matrix turn = new android.graphics.Matrix();
        switch (orientation) {
            case android.media.ExifInterface.ORIENTATION_ROTATE_90: turn.postRotate(90); break;
            case android.media.ExifInterface.ORIENTATION_ROTATE_180: turn.postRotate(180); break;
            case android.media.ExifInterface.ORIENTATION_ROTATE_270: turn.postRotate(270); break;
            case android.media.ExifInterface.ORIENTATION_FLIP_HORIZONTAL: turn.postScale(-1, 1); break;
            case android.media.ExifInterface.ORIENTATION_FLIP_VERTICAL: turn.postScale(1, -1); break;
            default: return bitmap;
        }
        return Bitmap.createBitmap(bitmap, 0, 0, bitmap.getWidth(), bitmap.getHeight(), turn, true);
    }

    private static Bitmap scale(Bitmap bitmap, int longerSide) {
        int w = bitmap.getWidth(), h = bitmap.getHeight();
        if (Math.max(w, h) <= longerSide) return bitmap;
        float k = (float) longerSide / Math.max(w, h);
        return Bitmap.createScaledBitmap(bitmap, Math.max(1, Math.round(w * k)), Math.max(1, Math.round(h * k)), true);
    }
}
