package mesh;
import javax.swing.*;
import java.awt.*;
import java.awt.datatransfer.StringSelection;
import java.net.*;
public class Desktop {
 final JFrame f=new JFrame("Mesh Probe   /   0.1");
 final JPanel pane=new JPanel(new BorderLayout(0,12));
 final JPanel top=new JPanel(new GridLayout(0,1,0,6));
 final JTextField input=new JTextField();
 final JComboBox<String> ips=new JComboBox<>();
 final JTextArea results=new JTextArea();
 java.util.List<InetAddress> list;
 Probe probe;
 int generation;
 boolean updating;
 static JButton button(String name,Runnable r){JButton b=new JButton(name);b.addActionListener(e->r.run());return b;}
 void copy(String s){Toolkit.getDefaultToolkit().getSystemClipboard().setContents(new StringSelection(s),null);}
 void refresh(){
  updating=true;ips.removeAllItems();
  try{list=Probe.addresses();for(InetAddress ip:list)ips.addItem(Probe.label(ip)+"    "+ip.getHostAddress());}
  catch(Exception ignored){}updating=false;select();
 }
 void select(){
  int run=++generation;
  if(probe!=null)probe.close();probe=null;
  results.setText("");int i=ips.getSelectedIndex();
  if(i<0){results.setText("Нет глобального IPv6 или локального IPv4. Смените сеть и обновите адреса.");return;}
  try{
   InetAddress ip=list.get(i);
   probe=new Probe(ip,s->SwingUtilities.invokeLater(()->{if(run==generation)results.append(s+"\n");}));
   results.append(Probe.v6(ip)?"IPv6 найден. Жду друга…\n":"Только для проверки в одной локальной сети.\n");
  }catch(Exception e){results.setText("Не удалось открыть порт. Обновите адреса.");}
 }
 void show(){
  f.setDefaultCloseOperation(JFrame.EXIT_ON_CLOSE);
  pane.setBorder(BorderFactory.createEmptyBorder(18,22,18,22));
  JLabel title=new JLabel("Mesh Probe    /    UDP + TCP");title.setFont(title.getFont().deriveFont(22f));
  top.add(title);top.add(ips);
  JPanel controls=new JPanel(new GridLayout(1,2,8,0));
  controls.add(button("Обновить адреса",this::refresh));
  controls.add(button("Копировать мой код",()->{if(probe!=null){copy(probe.code());results.append("Код скопирован\n");}}));top.add(controls);
  top.add(new JLabel("Код содержит IP и ключ. Только для друга. Сеанс — 10 минут."));
  top.add(new JLabel("Вставьте код друга (MP1…) для исходящей проверки:"));top.add(input);
  top.add(button("Проверить связь",()->{if(probe!=null){results.append("Проверка…\n");probe.test(input.getText());}}));
  results.setEditable(false);results.setLineWrap(true);results.setWrapStyleWord(true);
  results.setFont(new Font("Dialog",0,15));
  pane.add(top,BorderLayout.NORTH);pane.add(new JScrollPane(results));
  pane.add(button("Копировать отчёт без IP",()->copy(probe==null?results.getText():"Windows / "+probe.report())),BorderLayout.SOUTH);
  ips.addActionListener(e->{if(!updating)select();});
  f.setContentPane(pane);f.setSize(610,570);f.setLocationRelativeTo(null);f.setVisible(true);refresh();
 }
 public static void main(String[] args){SwingUtilities.invokeLater(()->new Desktop().show());}
}
