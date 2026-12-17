package mesh;
import android.app.Activity;
import android.content.*;
import android.os.Bundle;
import android.view.*;
import android.widget.*;
import android.net.*;
import java.net.InetAddress;
import java.util.ArrayList;
public class Phone extends Activity {
 LinearLayout body;
 TextView results,addr;
 EditText input;
 Probe probe;
 int generation;
 java.util.List<InetAddress> list;
 String net;
 int dp(int x){return (int)(x*getResources().getDisplayMetrics().density);}
 TextView label(String name,int size){
  TextView v=new TextView(this);v.setText(name);v.setTextSize(size);v.setTextColor(0xff162c42);
  v.setPadding(0,dp(8),0,dp(8));body.addView(v);return v;
 }
 void button(String text,Runnable action){
  Button b=new Button(this);b.setText(text);b.setAllCaps(false);b.setOnClickListener(v->action.run());body.addView(b);
 }
 void copy(String s){
  getSystemService(ClipboardManager.class).setPrimaryClip(ClipData.newPlainText("Mesh Probe",s));
  Toast.makeText(this,"Скопировано",Toast.LENGTH_SHORT).show();
 }
 void refresh(){
  list=new ArrayList<>();net="Сеть";
  ConnectivityManager cm=getSystemService(ConnectivityManager.class);
  Network current=cm.getActiveNetwork();NetworkCapabilities cap=cm.getNetworkCapabilities(current);
  if(cap!=null)net=cap.hasTransport(NetworkCapabilities.TRANSPORT_WIFI)?"Wi-Fi":cap.hasTransport(NetworkCapabilities.TRANSPORT_CELLULAR)?"Мобильная":"Другая сеть";
  LinkProperties props=cm.getLinkProperties(current);
  if(props!=null)for(LinkAddress l:props.getLinkAddresses()){
   InetAddress a=l.getAddress();if(Probe.v6(a))list.add(0,a);else if(Probe.lan(a))list.add(a);
  }
  select(0);
 }
 void select(int i){
  int run=++generation;
  if(probe!=null)probe.close();probe=null;
  results.setText("");
  if(list.isEmpty()){addr.setText(net+" · нет глобального IPv6 или локального IPv4");return;}
  InetAddress ip=list.get(i);
  addr.setText(net+" · "+Probe.label(ip)+"  ▾\n"+ip.getHostAddress());
  try{probe=new Probe(ip,s->runOnUiThread(()->{if(run==generation)results.append(s+"\n");}));
   results.setText(Probe.v6(ip)?"IPv6 найден. Жду друга…\n":"IPv4 — проверка в одной локальной сети.\n");
  }catch(Exception e){results.setText("Ошибка открытия порта. Обновите адреса.");}
 }
 public void onCreate(Bundle b){
  super.onCreate(b);getWindow().setStatusBarColor(0xff162c42);
  ScrollView view=new ScrollView(this);body=new LinearLayout(this);body.setOrientation(LinearLayout.VERTICAL);
  body.setPadding(dp(18),dp(16),dp(18),dp(24));view.addView(body);setContentView(view);
  label("Mesh Probe  /  0.1",26);addr=label("",16);
  addr.setOnClickListener(v->{String[] names=new String[list.size()];for(int i=0;i<names.length;i++)names[i]=list.get(i).getHostAddress();
   new android.app.AlertDialog.Builder(this).setItems(names,(d,i)->select(i)).show();});
  button("Обновить адреса",this::refresh);
  label("Код содержит IP и ключ. Только для друга. Сеанс — 10 минут.",14);
  button("Копировать мой код",()->{if(probe!=null)copy(probe.code());});
  input=new EditText(this);input.setSingleLine(true);input.setHint("Код друга MP1…");input.setInputType(0x80001);body.addView(input);
  button("Проверить связь",()->{if(probe!=null){results.append("Проверка…\n");probe.test(input.getText().toString());}});
  results=label("",16);
  button("Копировать отчёт без IP",()->copy(probe==null?addr.getText().toString().split("\n")[0]:"Android / "+net+" / "+probe.report()));
  refresh();
 }
 public void onDestroy(){generation++;if(probe!=null)probe.close();super.onDestroy();}
}
