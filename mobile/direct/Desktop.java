package mesh.direct;

import java.awt.*;
import java.awt.datatransfer.*;
import java.awt.event.*;
import java.io.File;
import java.nio.channels.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;
import javax.swing.*;
import javax.swing.Timer;
import javax.swing.border.EmptyBorder;
import javax.swing.event.*;

public final class Desktop {
    private static final Color INK = new Color(0x192F45), BLUE = new Color(0x1261AC),
            PALE = new Color(0xEDF4FB), MUTED = new Color(0x50687F), WHITE = Color.WHITE;
    private static final String NOTICE = "Без интернета чат работает только в локальной сети.\n\n"
            + "При включении используется Google STUN. Публичный сервер\n"
            + "HiveMQ (MQTT) видит IP-адрес и время подключений. Через него\n"
            + "идут зашифрованные данные поиска и, если прямое соединение\n"
            + "недоступно, зашифрованные сообщения.";
    private final Chat chat;
    private final DesktopField field;
    private final JFrame frame = new JFrame("Mesh — Личные чаты");
    private final JList<String> contacts = new JList<>();
    private final JLabel heading = label("Личный чат", 19, INK);
    private final JLabel status = label("", 13, MUTED);
    private final JLabel hint = label("", 12, MUTED);
    private final JTextArea history = new JTextArea(), input = new JTextArea(2, 20);
    private final JScrollPane scroll = new JScrollPane(history);
    private final JButton send = button("Отправить", true, this::send);
    private final Map<String,String> drafts = new HashMap<>();
    private String[] ids = {};
    private String current;
    private boolean updating, sending;
    private String shownText;
    private final Timer timer = new Timer(1000, e -> refresh(null));

    public static void main(String[] args) {
        Locale.setDefault(new Locale("ru", "RU"));
        SwingUtilities.invokeLater(() -> {
            try { UIManager.setLookAndFeel(UIManager.getSystemLookAndFeelClassName()); }
            catch (Exception ignored) { /* Swing defaults */ }
            UIManager.put("OptionPane.cancelButtonText", "Отмена");
            UIManager.put("OptionPane.yesButtonText", "Да");
            UIManager.put("OptionPane.noButtonText", "Нет");
            String base = System.getenv("LOCALAPPDATA");
            File dir = new File(base == null || base.isEmpty() ? System.getProperty("user.home") : base, DesktopField.included() ? "MeshFieldTest" : "MeshDirect");
            try {
                Files.createDirectories(dir.toPath());
                FileChannel channel = FileChannel.open(dir.toPath().resolve("desktop.lock"),
                        StandardOpenOption.CREATE, StandardOpenOption.WRITE);
                FileLock lock = channel.tryLock();
                if (lock == null) {
                    channel.close();
                    JOptionPane.showMessageDialog(null, "Mesh уже запущен.", "Mesh", JOptionPane.INFORMATION_MESSAGE);
                    return;
                }
                DesktopField field = DesktopField.included() ? new DesktopField(dir) : null;
                Chat core = new Chat(dir, Net::new, true, field == null ? null : field::event);
                if (field != null) { core.enableRelay(); field.monitor(core); }
                Runtime.getRuntime().addShutdownHook(new Thread(() -> {
                    if (field != null) field.stopMonitoring();
                    try { core.close(); } finally {
                        try { lock.release(); channel.close(); } catch (Exception ignored) {}
                    }
                }));
                new Desktop(core, field).open();
            } catch (Exception ex) {
                JOptionPane.showMessageDialog(null, "Не удалось запустить Mesh. Проверьте доступ к папке:\n" + dir,
                        "Ошибка запуска", JOptionPane.ERROR_MESSAGE);
                System.exit(1);
            }
        });
    }

    private Desktop(Chat chat, DesktopField field) {
        this.chat = chat;
        this.field = field;
        if (field != null) frame.setTitle("Mesh Field Test");
    }

    private static JLabel label(String text, int size, Color color) {
        JLabel l = new JLabel(text);
        l.putClientProperty("html.disable", Boolean.TRUE);
        l.setForeground(color);
        l.setFont(l.getFont().deriveFont(size >= 15 ? Font.BOLD : Font.PLAIN, (float)size));
        return l;
    }

    private static JButton button(String text, boolean primary, Runnable action) {
        JButton b = new JButton(text);
        b.setUI(new javax.swing.plaf.basic.BasicButtonUI());
        b.setBackground(primary ? BLUE : PALE);
        b.setForeground(primary ? WHITE : BLUE);
        b.setFont(b.getFont().deriveFont(Font.BOLD, 13f));
        b.setBorder(new EmptyBorder(10, 14, 10, 14));
        b.setCursor(Cursor.getPredefinedCursor(Cursor.HAND_CURSOR));
        b.getModel().addChangeListener(e -> b.setBackground(b.getModel().isRollover()
                ? (primary ? BLUE.darker() : new Color(0xDBEAF9)) : (primary ? BLUE : PALE)));
        b.addActionListener(e -> action.run());
        return b;
    }

    private static JPanel panel(int pad) {
        JPanel p = new JPanel(new BorderLayout(12, 10));
        p.setBackground(WHITE);
        p.setBorder(new EmptyBorder(pad, pad, pad, pad));
        return p;
    }

    private static JPanel stack(Component... parts) {
        JPanel p = new JPanel(new GridLayout(0, 1, 0, 6));
        p.setOpaque(false);
        for (Component part : parts) p.add(part);
        return p;
    }

    private void error(String text) {
        JOptionPane.showMessageDialog(frame, text, "Mesh", JOptionPane.WARNING_MESSAGE);
    }

    private boolean setup() {
        JTextField name = new JTextField(22);
        JCheckBox online = new JCheckBox("Разрешить связь через интернет", false);
        Object[] form = {label("Как вас зовут?", 19, INK), "Это имя увидят ваши собеседники.", name, online, NOTICE};
        if (field != null) form = new Object[]{form[0], form[1], name, online, NOTICE,
                "Тестовая версия хранит и пересылает зашифрованные письма для контактов."};
        while (JOptionPane.showOptionDialog(frame, form, "Добро пожаловать в Mesh", JOptionPane.OK_CANCEL_OPTION,
                JOptionPane.PLAIN_MESSAGE, null, new String[]{"Продолжить", "Отмена"}, "Продолжить") == 0) {
            String value = name.getText().trim();
            if (value.isEmpty()) { error("Введите имя."); continue; }
            try { chat.setup(value, online.isSelected()); return true; }
            catch (Exception ex) { error("Не удалось сохранить профиль. Проверьте имя и доступ к папке данных."); }
        }
        return false;
    }

    private void diagnostics() {
        JPasswordField pin = new JPasswordField(30);
        Object[] form = {field.status(), "Только события сети и доставки. Текст сообщений не отправляется.",
                "Код теста:", pin};
        int choice = JOptionPane.showOptionDialog(frame, form, "Диагностика теста",
                JOptionPane.DEFAULT_OPTION, JOptionPane.PLAIN_MESSAGE, null,
                new String[]{"Включить", "Выключить", "Закрыть"}, "Закрыть");
        if (choice != 0 && choice != 1) return;
        char[] chars = pin.getPassword();
        String code = choice == 1 ? "" : new String(chars).trim();
        Arrays.fill(chars, '\0');
        if (choice == 0 && !code.matches("[A-Za-z0-9_-]{24,128}")) {
            error("Проверьте код теста.");
            return;
        }
        try {
            synchronized (chat) { field.configure(code, chat.type); }
        } catch (java.io.IOException ex) {
            error("Не удалось сохранить настройки диагностики.");
        }
    }

    private void open() {
        if (chat.name().isEmpty() && !setup()) { frame.dispose(); System.exit(0); return; }
        if (field == null) chat.network("DESKTOP");
        frame.setDefaultCloseOperation(JFrame.EXIT_ON_CLOSE);
        JPanel side = panel(16);
        side.setPreferredSize(new Dimension(292, 0));
        JPanel profile = panel(0);
        profile.add(label(chat.name(), 19, INK), BorderLayout.NORTH);
        profile.add(stack(button("Моя ссылка", false, this::copy),
                button("Добавить из буфера", true, this::add)), BorderLayout.CENTER);
        profile.add(label("Личные чаты", 15, INK), BorderLayout.SOUTH);
        side.add(profile, BorderLayout.NORTH);
        contacts.setSelectionMode(ListSelectionModel.SINGLE_SELECTION);
        contacts.setFixedCellHeight(64);
        contacts.setCellRenderer((list, id, index, selected, focused) -> {
            JPanel row = panel(9);
            row.setBackground(selected ? PALE : WHITE);
            row.add(stack(label(chat.title(id), 15, INK), label(chat.status(id), 12, MUTED)));
            int count = chat.unread(id);
            if (count > 0) row.add(label("+" + count, 15, BLUE), BorderLayout.EAST);
            return row;
        });
        contacts.addListSelectionListener(e -> {
            if (!updating && !e.getValueIsAdjusting()) select(contacts.getSelectedValue());
        });
        JScrollPane list = new JScrollPane(contacts);
        list.setBorder(null);
        side.add(list);
        JCheckBox internet = new JCheckBox("Связь через интернет", chat.internet());
        internet.setOpaque(false);
        internet.setForeground(INK);
        internet.addActionListener(e -> {
            if (internet.isSelected() && JOptionPane.showConfirmDialog(frame, NOTICE, "Включить интернет?",
                    JOptionPane.YES_NO_OPTION, JOptionPane.QUESTION_MESSAGE) != JOptionPane.YES_OPTION) {
                internet.setSelected(false);
                return;
            }
            chat.internet(internet.isSelected());
            refresh(null);
        });
        JButton share = button("Поделиться логами", false, this::share);
        side.add(field == null ? stack(internet, share)
                : stack(internet, button("Диагностика теста", false, this::diagnostics), share), BorderLayout.SOUTH);

        JPanel main = panel(18);
        main.setBackground(PALE);
        main.add(stack(heading, status), BorderLayout.NORTH);
        for (JTextArea area : new JTextArea[]{history, input}) {
            area.setFont(label("", 14, INK).getFont().deriveFont(16f));
            area.setForeground(INK);
            area.setLineWrap(true);
            area.setWrapStyleWord(true);
            area.setMargin(new Insets(12, 14, 12, 14));
        }
        history.setEditable(false);
        scroll.setBorder(null);
        main.add(scroll);
        JPanel composer = panel(0);
        composer.setOpaque(false);
        JScrollPane editor = new JScrollPane(input);
        editor.setBorder(null);
        composer.add(editor);
        composer.add(send, BorderLayout.EAST);
        composer.add(hint, BorderLayout.SOUTH);
        main.add(composer, BorderLayout.SOUTH);
        input.getAccessibleContext().setAccessibleName("Сообщение");
        input.getInputMap().put(KeyStroke.getKeyStroke("shift ENTER"), "insert-break");
        input.getInputMap().put(KeyStroke.getKeyStroke("ENTER"), "send");
        input.getActionMap().put("send", new AbstractAction() {
            public void actionPerformed(ActionEvent e) { send(); }
        });
        input.getDocument().addDocumentListener(new DocumentListener() {
            public void changedUpdate(DocumentEvent e) { validateInput(); }
            public void insertUpdate(DocumentEvent e) { validateInput(); }
            public void removeUpdate(DocumentEvent e) { validateInput(); }
        });
        frame.add(side, BorderLayout.WEST);
        frame.add(main);
        frame.setMinimumSize(new Dimension(790, 510));
        frame.setSize(970, 665);
        frame.setLocationRelativeTo(null);
        refresh(null);
        frame.setVisible(true);
        timer.start();
    }

    private void refresh(String preferred) {
        String[] next = chat.ids();
        updating = true;
        try {
            if (!Arrays.equals(next, ids)) {
                ids = next;
                contacts.setListData(ids);
            }
            String id = preferred == null ? current : preferred;
            if (!Arrays.asList(ids).contains(id)) id = ids.length == 0 ? null : ids[0];
            if (id != null && !id.equals(contacts.getSelectedValue())) contacts.setSelectedValue(id, true);
            select(id);
            contacts.repaint();
        } finally { updating = false; }
    }

    private void select(String id) {
        boolean changed = !Objects.equals(current, id);
        if (changed) {
            if (current != null) drafts.put(current, input.getText());
            current = id;
            input.setText(drafts.getOrDefault(id, ""));
            input.requestFocusInWindow();
        }
        input.setEnabled(id != null);
        validateInput();
        heading.setText(id == null ? "Начните личный чат" : chat.title(id));
        status.setText(id == null ? (chat.internet() ? "Интернет разрешён" : "Только локальная сеть") : chat.status(id));
        String text = id == null ? "Нажмите «Моя ссылка» и отправьте ссылку собеседнику.\n\n"
                + "Уже получили ссылку? Скопируйте её и нажмите «Добавить из буфера»." : chat.transcript(id);
        JScrollBar bar = scroll.getVerticalScrollBar();
        int y = bar.getValue();
        boolean bottom = changed || y + bar.getVisibleAmount() >= bar.getMaximum() - 8;
        if (changed || text != shownText) {
            shownText = text;
            history.setText(text);
            SwingUtilities.invokeLater(() -> {
                if (Objects.equals(current, id)) bar.setValue(bottom ? bar.getMaximum() : y);
            });
        }
        if (id != null && frame.isActive() && bottom && chat.unread(id) > 0) chat.read(id);
    }

    private void validateInput() {
        int n = input.getDocument().getLength();
        hint.setForeground(n > 500 ? new Color(0xB12A32) : MUTED);
        hint.setText(current == null ? "Буфер обмена читается только по нажатию кнопки."
                : "Enter — отправить    Shift+Enter — новая строка       " + n + " / 500");
        send.setEnabled(!sending && current != null && n <= 500 && !input.getText().trim().isEmpty());
    }

    private void send() {
        if (!send.isEnabled()) return;
        String id = current, original = input.getText();
        sending = true;
        validateInput();
        chat.sendAsync(id, original.trim(), failure -> SwingUtilities.invokeLater(() -> {
            sending = false;
            validateInput();
            if (failure != null) { error("Не удалось отправить сообщение. Текст сохранён в поле ввода."); return; }
            if (Objects.equals(current, id)) {
                if (original.equals(input.getText())) input.setText("");
                select(id);
                history.setCaretPosition(history.getDocument().getLength());
                input.requestFocusInWindow();
            } else if (original.equals(drafts.get(id))) drafts.remove(id);
        }));
    }

    private void copy() {
        try {
            Toolkit.getDefaultToolkit().getSystemClipboard().setContents(new StringSelection(chat.link()), null);
            JOptionPane.showMessageDialog(frame, "Ссылка скопирована. Отправьте её собеседнику лично.",
                    "Моя ссылка", JOptionPane.INFORMATION_MESSAGE);
        } catch (Exception ex) { error("Не удалось скопировать ссылку."); }
    }

    private void add() {
        try {
            String link = (String) Toolkit.getDefaultToolkit().getSystemClipboard().getData(DataFlavor.stringFlavor);
            refresh(chat.add(link.trim()));
            input.requestFocusInWindow();
        } catch (Exception ex) { error("Не удалось добавить контакт. Скопируйте ссылку Mesh целиком и повторите."); }
    }

    private void share() {
        Path file;
        try {
            file = Files.createTempFile("Mesh-", ".txt");
            Files.write(file, chat.logs().getBytes(StandardCharsets.UTF_8));
        } catch (Exception ex) { error("Не удалось сохранить логи."); return; }
        try {
            if (System.getProperty("os.name").startsWith("Windows")) {
                new ProcessBuilder("explorer.exe", "/select,", file.toString()).start();
            }
        } catch (Exception ignored) { /* The full path is also shown below. */ }
        JTextField path = new JTextField(file.toString(), 38);
        path.setEditable(false);
        path.selectAll();
        JOptionPane.showMessageDialog(frame, new Object[]{"Логи сохранены. Проверьте файл перед отправкой в Telegram.", path},
                "Поделиться логами", JOptionPane.INFORMATION_MESSAGE);
    }
}
