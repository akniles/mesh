package chat.mesh.gesh;

import android.app.*;
import android.content.*;
import android.graphics.*;
import android.graphics.drawable.GradientDrawable;
import android.os.*;
import android.text.*;
import android.view.*;
import android.widget.*;
import java.security.SecureRandom;
import java.util.*;
import org.json.JSONObject;

public final class Chat extends Activity {
    private static final int ORANGE = 0xffff7644, BLACK = 0xff0a0a0a, GRAY = 0xff242424;
    private SharedPreferences prefs;
    private String id, name;
    private Network network;
    private Internet internet;
    private Logbook book;
    private LinearLayout root, feed;
    private ScrollView scroll;
    private TextView status;
    private boolean started;

    protected void onCreate(Bundle state) {
        super.onCreate(state);
        prefs = getSharedPreferences("field", MODE_PRIVATE);
        id = prefs.getString("id",UUID.randomUUID().toString().substring(0,8));
        name = prefs.getString("name", "");
        prefs.edit().putString("id",id).apply();
        root = column();
        root.setBackgroundColor(BLACK);
        root.setOnApplyWindowInsetsListener((v,i) -> {
            v.setPadding(dp(16),dp(10)+i.getSystemWindowInsetTop(),dp(12),dp(12)+i.getSystemWindowInsetBottom());
            return i;
        });
        setContentView(root);
        String room = prefs.getString("room","");
        if (room.isEmpty()) lobby(); else enter(room);
    }

    private int dp(int size) { return Math.round(size*getResources().getDisplayMetrics().density); }
    private LinearLayout column() {
        LinearLayout l = new LinearLayout(this);
        l.setOrientation(LinearLayout.VERTICAL);
        return l;
    }
    private TextView label(String value,int size,int color) {
        TextView t = new TextView(this);
        t.setText(value);
        t.setTextSize(size);
        t.setTextColor(color);
        t.setPadding(0,dp(6),0,dp(6));
        return t;
    }
    private void panel(View v,int color) {
        GradientDrawable bg = new GradientDrawable();
        bg.setColor(color);
        bg.setCornerRadius(dp(18));
        v.setBackground(bg);
        v.setPadding(dp(14),dp(12),dp(14),dp(12));
    }
    private TextView action(String title, Runnable r) {
        TextView t = label(title,17,BLACK);
        t.setGravity(Gravity.CENTER);
        t.setMinHeight(dp(48));
        t.setTypeface(Typeface.DEFAULT_BOLD);
        panel(t,ORANGE);
        t.setOnClickListener(v -> r.run());
        return t;
    }
    private EditText field(String hint,int limit) {
        EditText e = new EditText(this);
        e.setHint(hint);
        e.setSingleLine(true);
        e.setTextColor(Color.WHITE);
        e.setFilters(new InputFilter[]{new InputFilter.LengthFilter(limit)});
        e.setMinHeight(dp(56));
        return e;
    }
    private void lobby() {
        root.removeAllViews();
        ScrollView sc = new ScrollView(this);
        LinearLayout box = column();
        sc.addView(box);
        root.addView(sc);
        box.addView(label("Mesh.",52,ORANGE));
        box.addView(label("Общий чат по Wi-Fi",25,Color.WHITE));
        box.addView(label("Только для тестов в своей сети. Любой в сети может читать и подменять сообщения. Храним последние 60 на каждом телефоне.",16,Color.LTGRAY));
        EditText nick = field("Имя",24);
        nick.setText(name);
        box.addView(nick);
        EditText code = field("6 цифр от друга",6);
        code.setInputType(InputType.TYPE_CLASS_NUMBER);
        box.addView(code);
        box.addView(action("Войти", () -> {
            String room = code.getText().toString();
            if (!room.matches("[0-9]{6}")) code.setError("Нужно 6 цифр");
            else join(nick,room);
        }));
        box.addView(label("или",15,Color.LTGRAY));
        box.addView(action("Создать комнату", () -> join(nick,Integer.toString(100000+new SecureRandom().nextInt(900000)))));
        box.addView(label("Интернет · эксперимент",23,ORANGE));
        box.addView(label("Только для знакомых. Сервер видит адреса. Все по приглашению получат историю. Имена не проверяются.",15,Color.LTGRAY));
        EditText url = field("wss://сервер/meet",180);
        url.setText(prefs.getString("url",""));
        box.addView(url);
        EditText token = field("Ключ или пусто для новой комнаты",32);
        box.addView(token);
        box.addView(action("Открыть интернет-чат",()->{
            String addr=url.getText().toString().trim();
            if(!addr.matches("wss://[a-zA-Z0-9.-]+(:[0-9]{1,5})?/meet")){url.setError("Нужен адрес wss://…/meet");return;}
            String key=token.getText().toString().trim();
            if(key.isEmpty()) key=String.format(Locale.ROOT,"%032x",new java.math.BigInteger(128,new SecureRandom()));
            if(!key.matches("[0-9a-f]{32}")){token.setError("Проверь ключ");return;}
            prefs.edit().putString("url",addr).apply();
            join(nick,key);
        }));
    }
    private void join(EditText nick,String room) {
        name = nick.getText().toString().trim();
        if (name.isEmpty()) { nick.setError("Укажи имя"); return; }
        prefs.edit().putString("name",name).putString("room",room).apply();
        enter(room);
    }
    private void enter(String room) {
        book = new Logbook(room,prefs.getString("log",""));
        root.removeAllViews();
        LinearLayout bar = new LinearLayout(this);
        boolean online=room.length()==32;
        bar.addView(label(online?"Mesh · Интернет":"Mesh  "+room,22,ORANGE),new LinearLayout.LayoutParams(0,-2,1));
        bar.addView(action("Выйти",() -> new AlertDialog.Builder(this).setMessage("Выйти и стереть историю на этом телефоне?")
                .setNegativeButton("Отмена",null).setPositiveButton("Выйти",(d,w) -> {
                    disconnect();
                    book=null;
                    prefs.edit().remove("room").remove("log").apply();
                    lobby();
                }).show()));
        root.addView(bar);
        if(online) root.addView(action("Поделиться приглашением",()->{
            Intent share=new Intent(Intent.ACTION_SEND).setType("text/plain");
            share.putExtra(Intent.EXTRA_TEXT,prefs.getString("url","")+"\n"+room);
            startActivity(Intent.createChooser(share,"Пригласить в Mesh"));
        }));
        status = label("",14,Color.LTGRAY);
        root.addView(status);
        scroll = new ScrollView(this);
        feed = column();
        scroll.addView(feed);
        root.addView(scroll,new LinearLayout.LayoutParams(-1,0,1));
        LinearLayout row = new LinearLayout(this);
        EditText input = field("Сообщение без шифрования",280);
        row.addView(input,new LinearLayout.LayoutParams(0,-2,1));
        TextView send = action("↑",() -> {
            String text=input.getText().toString().trim();
            if (text.isEmpty()) return;
            book.add(id,name,text);
            input.setText("");
            display();
            if (network!=null) network.sync();
            if (internet!=null) internet.sync();
        });
        send.setContentDescription("Отправить");
        row.addView(send,dp(52),dp(52));
        root.addView(row);
        display();
        if (started) connect();
    }
    private void display() {
        prefs.edit().putString("log",book.snapshot()).apply();
        feed.removeAllViews();
        for (JSONObject m:book.all()) {
            boolean mine=id.equals(m.optString("author"));
            String time=android.text.format.DateFormat.getTimeFormat(this).format(new Date(m.optLong("at")));
            TextView t=label(m.optString("name")+" · "+time+"\n"+m.optString("text"),17,mine?BLACK:Color.WHITE);
            panel(t,mine?ORANGE:GRAY);
            t.setMaxWidth((int)(getResources().getDisplayMetrics().widthPixels*.78));
            LinearLayout.LayoutParams pos=new LinearLayout.LayoutParams(-2,-2);
            pos.gravity=mine?Gravity.END:Gravity.START;
            pos.bottomMargin=dp(8);
            feed.addView(t,pos);
        }
        scroll.post(() -> scroll.fullScroll(View.FOCUS_DOWN));
    }
    private void connect() {
        if (book==null || network!=null || internet!=null) return;
        if(book.room.length()==32){
            status.setText("Подключение · ждём участников");
            try {
                internet=new Internet(this,book,prefs.getString("url",""),n->{
                    if(n==-2) display();
                    else status.setText(n<0?"Нет сервера · открой чат заново":"Соединений: "+n);
                });
            } catch(java.io.IOException e){ status.setText("Ошибка загрузки WebRTC"); }
            return;
        }
        Logbook active=book;
        status.setText("Ищем друзей в Wi-Fi · держите чат открытым");
        network=new Network(this,book,id,() -> {
            if (active!=book) return;
            status.setText("Обмен по Wi-Fi · "+new java.text.SimpleDateFormat("HH:mm:ss",Locale.ROOT).format(new Date()));
            if (!book.snapshot().equals(prefs.getString("log",""))) display();
        });
        network.start(() -> status.setText("Ошибка сети · открой чат заново"));
    }
    private void disconnect() {
        if(internet!=null) internet.stop();
        internet=null;
        if (network!=null) network.stop();
        network=null;
    }
    protected void onStart() { super.onStart(); started=true; connect(); }
    protected void onStop() { started=false; disconnect(); super.onStop(); }
}
