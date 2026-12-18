package mesh.direct;

import android.app.Activity;
import android.app.AlertDialog;
import android.content.*;
import android.content.res.ColorStateList;
import android.graphics.Typeface;
import android.graphics.drawable.GradientDrawable;
import android.graphics.drawable.RippleDrawable;
import android.net.*;
import android.os.*;
import android.text.InputFilter;
import android.text.InputType;
import android.text.TextUtils;
import android.view.*;
import android.view.inputmethod.InputMethodManager;
import android.widget.*;
import java.util.*;

public final class Phone extends Activity {
    private static final int PAPER = 0xfff2f6f7, WHITE = 0xffffffff, INK = 0xff142e3b,
            MUTED = 0xff506572, TEAL = 0xff006d65, MINT = 0xffd5f3eb;
    private static final String NOTICE = "Без интернета чат работает только в локальной сети. "
            + "При включении используется Google STUN. Публичный сервер HiveMQ (MQTT) видит IP-адрес и время обмена. "
            + "Через него проходят зашифрованные данные поиска и, если прямой связи нет, сообщения.";
    private final Handler ui = new Handler(Looper.getMainLooper());
    private Chat chat;
    private FieldLogs fieldLogs;
    private ConnectivityManager connections;
    private boolean registered, active, sending;
    private String peer, lastText;
    private LinearLayout contacts;
    private List<String> previous;
    private ScrollView history;
    private TextView transcript, status, mode;
    private EditText input;
    private final Map<String,String> drafts = new HashMap<>();

    private final ConnectivityManager.NetworkCallback changes = new ConnectivityManager.NetworkCallback() {
        @Override public void onAvailable(Network n) { updateNetwork(); }
        @Override public void onLost(Network n) { updateNetwork(); }
        @Override public void onCapabilitiesChanged(Network n, NetworkCapabilities c) { updateNetwork(); }
    };
    private void updateNetwork() {
        if (chat == null) return;
        Network network = connections.getActiveNetwork();
        NetworkCapabilities c = network == null ? null : connections.getNetworkCapabilities(network);
        chat.network(c == null ? "OFFLINE" : c.hasTransport(NetworkCapabilities.TRANSPORT_WIFI) ? "WIFI"
                : c.hasTransport(NetworkCapabilities.TRANSPORT_CELLULAR) ? "CELL" : "OTHER", network);
    }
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
        if (getPackageName().endsWith(".field")) fieldLogs = FieldLogs.get(this);
        try { chat = new Chat(getFilesDir(), Net::new, true, fieldLogs == null ? null : fieldLogs::event); if(fieldLogs!=null)chat.enableRelay(); }
        catch (Exception e) {
            LinearLayout box = page();
            label(box, "Не удалось открыть чаты", 24, INK, true);
            action(box, "Закрыть", true, v -> finish());
            return;
        }
        connections = getSystemService(ConnectivityManager.class);
        connections.registerDefaultNetworkCallback(changes, ui);
        registered = true;
        updateNetwork();
        String saved = state == null ? null : state.getString("peer");
        if (chat.name().isEmpty()) setup();
        else if (saved != null && Arrays.asList(chat.ids()).contains(saved)) {
            drafts.put(saved, state.getString("draft", ""));
            open(saved);
        } else home();
    }
    @Override protected void onSaveInstanceState(Bundle out) {
        super.onSaveInstanceState(out);
        if (peer != null) {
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
        if (fieldLogs != null) fieldLogs.event("FOREGROUND");
        active = true;
        tick.run();
    }
    @Override protected void onPause() {
        if(lock!=null && lock.isHeld())lock.release();
        if (fieldLogs != null) fieldLogs.event("BACKGROUND");
        active = false;
        ui.removeCallbacks(tick);
        super.onPause(); // Keep transport and network callbacks live while sharing links.
    }
    @Override protected void onDestroy() {
        if (registered) connections.unregisterNetworkCallback(changes);
        if (chat != null) chat.close();
        chat = null;
        super.onDestroy();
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
        if(fieldLogs!=null)label(box, "Тестовая версия помогает контактам хранить и пересылать зашифрованные письма.", 14, MUTED, false);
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
            updateNetwork();
            home();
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
        action(body, "Моя ссылка", false, v -> myLink());
        action(body, "Добавить из буфера", true, v -> addPeer());
        label(body, "Чаты", 24, INK, true);
        contacts = layout(false, 0);
        block(body, contacts, 0);
        previous = null;
        refreshContacts();
        if (fieldLogs != null) action(body, "Диагностика теста", false, v -> fieldSettings());
        action(body, "Поделиться логами", false, v -> shareLogs());
    }
    private void refreshContacts() {
        List<String> rows = new ArrayList<>();
        for (String id : chat.ids()) {
            rows.add(id);
            rows.add(chat.title(id));
            rows.add(chat.status(id));
            rows.add(Integer.toString(chat.unread(id)));
        }
        if (rows.equals(previous)) return;
        previous = rows;
        contacts.removeAllViews();
        if (rows.isEmpty()) label(contacts, "Здесь пока нет чатов. Отправьте свою ссылку собеседнику или скопируйте его ссылку и нажмите «Добавить из буфера».", 15, MUTED, false);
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
    private void myLink() {
        String link = chat.link();
        new AlertDialog.Builder(this).setTitle("Моя ссылка").setMessage("Отправьте ссылку лично собеседнику. Не публикуйте её.\n\n" + link)
                .setNeutralButton("Копировать", (d, w) -> {
                    getSystemService(ClipboardManager.class).setPrimaryClip(ClipData.newPlainText("Моя ссылка", link));
                    if (Build.VERSION.SDK_INT < 33) toast("Ссылка скопирована");
                }).setPositiveButton("Поделиться", (d, w) -> share(new Intent(Intent.ACTION_SEND).putExtra(Intent.EXTRA_TEXT, link), "Моя ссылка")).show();
    }
    private void addPeer() {
        try {
            ClipData clip = getSystemService(ClipboardManager.class).getPrimaryClip();
            CharSequence value = clip == null || clip.getItemCount() == 0 ? null : clip.getItemAt(0).getText();
            if (value == null || value.length() == 0) { toast("Сначала скопируйте ссылку собеседника"); return; }
            String id = chat.add(value.toString().trim());
            if (id != null && !id.isEmpty()) { open(id); return; }
        } catch (Exception ignored) { /* Do not expose clipboard data in errors. */ }
        toast("Не удалось добавить собеседника. Проверьте ссылку.");
    }
    private void share(Intent intent, String title) {
        try { startActivity(Intent.createChooser(intent.setType("text/plain"), title)); }
        catch (ActivityNotFoundException e) { toast("Нет приложений для отправки"); }
    }
    private void fieldSettings() {
        LinearLayout box = layout(false, 20);
        label(box, "Отправляет на указанный сервер время, смену сети и события доставки. "
                + "Без текста сообщений, имён, ссылок-приглашений и ключей.", 14, MUTED, false);
        label(box, fieldLogs.status(), 14, TEAL, true);
        EditText url = field("https://…/mesh/logs", 240);
        url.setInputType(InputType.TYPE_CLASS_TEXT | InputType.TYPE_TEXT_VARIATION_URI);
        int builtInUrl = getResources().getIdentifier("mesh_field_endpoint", "string", getPackageName());
        String current = fieldLogs.endpoint();
        url.setText(current.isEmpty() && builtInUrl != 0 ? getString(builtInUrl) : current);
        block(box, url, 8);
        EditText code = field("Код теста", 128);
        code.setInputType(InputType.TYPE_CLASS_TEXT | InputType.TYPE_TEXT_VARIATION_PASSWORD);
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
            fieldLogs.event("NETWORK " + chat.type);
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
        block(body, bar, 0);
        history = new ScrollView(this);
        transcript = new TextView(this);
        style(transcript, "", 16, INK, false);
        transcript.setPadding(dp(16), dp(16), dp(16), dp(16));
        transcript.setTextIsSelectable(true);
        history.addView(transcript);
        body.addView(history, new LinearLayout.LayoutParams(-1, 0, 1));
        LinearLayout compose = layout(true, 8);
        input = field("Сообщение", 500);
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
        block(body, compose, 0);
        setContentView(body);
        lastText = null;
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
        String text = chat.transcript(peer);
        boolean follow = forceBottom || !history.canScrollVertically(1);
        if (active && follow && chat.unread(peer) > 0) chat.read(peer);
        if (text == lastText && !forceBottom) return;
        lastText = text;
        transcript.setText(text.isEmpty() ? "Начните разговор — напишите первое сообщение." : text);
        ScrollView scroll = history;
        if (follow) scroll.post(() -> scroll.scrollTo(0, scroll.getChildAt(0).getHeight()));
    }
}
