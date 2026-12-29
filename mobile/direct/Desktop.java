package mesh.direct;

import java.awt.*;
import java.awt.datatransfer.*;
import java.awt.event.*;
import java.awt.image.BufferedImage;
import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.File;
import java.nio.channels.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.text.SimpleDateFormat;
import java.util.*;
import java.util.List;
import javax.imageio.IIOImage;
import javax.imageio.ImageIO;
import javax.imageio.ImageWriteParam;
import javax.imageio.ImageWriter;
import javax.imageio.stream.ImageOutputStream;
import javax.swing.*;
import javax.swing.Timer;
import javax.swing.border.EmptyBorder;
import javax.swing.event.*;
import javax.swing.filechooser.FileNameExtensionFilter;
import mesh.core.Net;
import mesh.core.Vault;

public final class Desktop {
    private static final Color INK = new Color(0x192F45), BLUE = new Color(0x1261AC),
            PALE = new Color(0xEDF4FB), MUTED = new Color(0x50687F), WHITE = Color.WHITE;
    private static final String NOTICE = "Без интернета чат работает только в локальной сети.\n\n"
            + "С интернетом сообщения идут напрямую или ждут на устройствах\n"
            + "других пользователей: те видят IP-адреса, время и кто кому\n"
            + "пишет, но не текст. Если собеседника не найти, приложение ищет\n"
            + "его через публичные MQTT-серверы: они видят IP-адрес и время.\n"
            + "Сообщения через них не идут.";
    private static final String[] REACTIONS = {"👍", "❤", "😂", "😮", "😢", "🔥"};
    private static final int PICTURE_WIDTH = 360, DIALOG_WIDTH = 320;
    private final Chat chat;
    private final DesktopField field;
    private final JFrame frame = new JFrame("Mesh — Чаты");
    private final JList<String> contacts = new JList<>();
    private final JLabel heading = label("Чаты", 19, INK);
    private final JLabel status = label("", 13, MUTED);
    private final JLabel hint = label("", 12, MUTED);
    private final JButton blocked = button("Заблокированные", false, this::showBlocked);
    private final JButton rejectAll = button("Слишком много запросов", false, this::rejectAll);
    private final JPanel actions = new JPanel(new FlowLayout(FlowLayout.RIGHT, 6, 0));
    private final JPanel history = new JPanel();
    private final JScrollPane scroll = new JScrollPane(history);
    private final JTextArea input = new JTextArea(2, 20);
    private final JButton send = button("Отправить", true, this::send);
    private final JButton picture = button("Картинка", false, this::sendPicture);
    private final JPanel composer = panel(0);
    private final Map<String,String> drafts = new HashMap<>();
    private final Map<String,ImageIcon> pictures = new HashMap<>(); // scaled, by file path
    private String[] ids = {};
    private String current;
    private String shownActions = "";
    private boolean updating, sending;
    private List<Chat.Entry> shownEntries;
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
                Chat core = openChat(dir, field);
                if (core == null) return;
                if (field != null) { core.enableRelay(); field.describeDevice(); field.monitor(core); }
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

    /** Null if the user does not want to start again after an old version. */
    private static Chat openChat(File dir, DesktopField field) throws Exception {
        deleteOldLibraries();
        Vault.KeyProtector protector = WindowsKeys.available() ? new WindowsKeys() : Vault.UNPROTECTED;
        while (true) {
            try {
                return new Chat(dir, Net::new, true, field == null ? null : field::event, protector);
            } catch (Vault.OldProfile e) {
                if (JOptionPane.showConfirmDialog(null, wrapped(Texts.OLD_PROFILE), "Mesh",
                        JOptionPane.YES_NO_OPTION, JOptionPane.WARNING_MESSAGE) != JOptionPane.YES_OPTION) return null;
                OldProfile.delete(dir);
            }
        }
    }

    /** The encryption library unpacks itself into the temporary directory at each start, and Windows cannot delete it while we run. */
    private static void deleteOldLibraries() {
        File[] files = new File(System.getProperty("java.io.tmpdir")).listFiles((d, name) -> name.startsWith("vodozemac") && name.endsWith(".dll"));
        for (File f : files == null ? new File[0] : files) f.delete();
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

    /** Runs slow work on the chat's storage thread; shows `failure` if it throws. */
    private void inBackground(Chat.Task task, String failure, Runnable after) {
        chat.async(task, problem -> SwingUtilities.invokeLater(() -> {
            if (problem != null) {
                String detail = problem.getMessage();
                error(failure + (detail == null || detail.isEmpty() ? "" : "\n" + detail));
            } else if (after != null) {
                after.run();
            }
            refresh(null);
        }));
    }

    private boolean setup() {
        JTextField name = new JTextField(22);
        JCheckBox online = new JCheckBox("Разрешить связь через интернет", false);
        Object[] form = {label("Как вас зовут?", 19, INK), "Это имя увидят ваши собеседники.", name, online, NOTICE};
        if (field != null) form = new Object[]{form[0], form[1], name, online, NOTICE,
                wrapped(Texts.FIELD_TEST)};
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
        JPasswordField pin = new JPasswordField(DesktopField.builtInCode(), 30);
        Object[] form = {field.status(), wrapped(Texts.FIELD_TEST),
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
            synchronized (chat) { field.configure(code, chat.network()); }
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
        profile.add(stack(button(Texts.INVITE, true, this::invite),
                button("Добавить из буфера", false, this::add),
                button("Новая группа", false, this::newGroup),
                button("Новый канал", false, this::newChannel),
                button(Texts.PUBLIC_LINK_TITLE, false, this::copyPublicLink), rejectAll), BorderLayout.CENTER);
        profile.add(label("Чаты", 15, INK), BorderLayout.SOUTH);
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
        side.add(field == null ? stack(internet, share, blocked)
                : stack(internet, button("Диагностика теста", false, this::diagnostics), share, blocked), BorderLayout.SOUTH);

        JPanel main = panel(18);
        main.setBackground(PALE);
        JPanel top = new JPanel(new BorderLayout(12, 0));
        top.setOpaque(false);
        top.add(stack(heading, status));
        actions.setOpaque(false);
        top.add(actions, BorderLayout.EAST);
        main.add(top, BorderLayout.NORTH);
        history.setLayout(new BoxLayout(history, BoxLayout.Y_AXIS));
        history.setBackground(WHITE);
        history.setBorder(new EmptyBorder(8, 8, 8, 8));
        scroll.setBorder(null);
        scroll.getVerticalScrollBar().setUnitIncrement(16);
        main.add(scroll);
        input.setFont(label("", 14, INK).getFont().deriveFont(16f));
        input.setForeground(INK);
        input.setLineWrap(true);
        input.setWrapStyleWord(true);
        input.setMargin(new Insets(12, 14, 12, 14));
        composer.setOpaque(false);
        JScrollPane editor = new JScrollPane(input);
        editor.setBorder(null);
        composer.add(editor);
        composer.add(stack(send, picture), BorderLayout.EAST);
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
        String[] next = chat.conversations();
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
            blocked.setVisible(!chat.blocked().isEmpty());
            rejectAll.setVisible(chat.tooManyRequests());
        } finally { updating = false; }
    }

    private void select(String id) {
        boolean changed = !Objects.equals(current, id);
        if (changed) {
            if (current != null) drafts.put(current, input.getText());
            current = id;
            chat.viewing(id == null ? "" : id);
            input.setText(drafts.getOrDefault(id, ""));
            input.requestFocusInWindow();
        }
        String wanted = id + "/" + (id != null && chat.isRequest(id));
        if (!wanted.equals(shownActions)) {
            shownActions = wanted;
            showActions(id);
        }
        boolean writable = id != null && chat.canWrite(id);
        input.setEnabled(writable);
        input.setVisible(id == null || writable);
        validateInput();
        heading.setText(id == null ? "Начните чат" : chat.title(id));
        status.setText(id == null ? (chat.internet() ? "Интернет разрешён" : "Только локальная сеть") : chat.status(id));
        List<Chat.Entry> entries = id == null ? null : chat.entries(id);
        JScrollBar bar = scroll.getVerticalScrollBar();
        int y = bar.getValue();
        boolean bottom = changed || y + bar.getVisibleAmount() >= bar.getMaximum() - 8;
        if (changed || entries != shownEntries) {
            shownEntries = entries;
            showEntries(id, entries);
            SwingUtilities.invokeLater(() -> {
                if (Objects.equals(current, id)) bar.setValue(bottom ? bar.getMaximum() : y);
            });
        }
        if (id != null && frame.isActive() && bottom && chat.unread(id) > 0) chat.read(id);
    }

    // ---- History ---------------------------------------------------------------------------

    private void showEntries(String id, List<Chat.Entry> entries) {
        history.removeAll();
        if (entries == null || entries.isEmpty()) {
            String text = id == null ? "Нажмите «Моя ссылка» и отправьте ссылку собеседнику.\n\n"
                    + "Уже получили ссылку? Скопируйте её и нажмите «Добавить из буфера»."
                    : chat.canWrite(id) ? "Начните разговор — напишите первое сообщение." : "Постов пока нет.";
            history.add(textBlock(text, MUTED));
        } else {
            for (Chat.Entry e : entries) history.add(entryPanel(id, e));
        }
        history.revalidate();
        history.repaint();
    }

    private JPanel entryPanel(String id, Chat.Entry e) {
        JPanel p = new JPanel();
        p.setLayout(new BoxLayout(p, BoxLayout.Y_AXIS));
        p.setBackground(e.own ? PALE : WHITE);
        p.setBorder(new EmptyBorder(8, 10, 8, 10));
        p.setAlignmentX(Component.LEFT_ALIGNMENT);
        String time = new SimpleDateFormat("HH:mm", Locale.ROOT).format(new Date(e.time));
        String header = time + "   " + e.author + (e.delivery.isEmpty() ? "" : "  ·  " + e.delivery);
        p.add(leftAligned(label(header, 12, MUTED)));
        if (e.picture != null) {
            ImageIcon icon = pictureIcon(e.picture);
            if (icon != null) p.add(leftAligned(new JLabel(icon)));
        }
        if (!e.note.isEmpty()) p.add(leftAligned(label(e.note, 13, MUTED)));
        if (!e.text.isEmpty()) p.add(textBlock(e.text, INK));
        if (!e.reactions.isEmpty()) p.add(leftAligned(label(e.reactions, 14, BLUE)));
        if (e.ref != null) {
            MouseAdapter menu = new MouseAdapter() {
                @Override public void mousePressed(MouseEvent m) { popup(m); }
                @Override public void mouseReleased(MouseEvent m) { popup(m); }
                private void popup(MouseEvent m) {
                    if (m.isPopupTrigger()) reactionMenu(id, e).show(m.getComponent(), m.getX(), m.getY());
                }
            };
            p.addMouseListener(menu);
            for (Component c : p.getComponents()) c.addMouseListener(menu);
        }
        p.setMaximumSize(new Dimension(Integer.MAX_VALUE, p.getPreferredSize().height));
        return p;
    }

    private JPopupMenu reactionMenu(String id, Chat.Entry e) {
        JPopupMenu menu = new JPopupMenu();
        for (String emoji : REACTIONS) {
            JMenuItem item = new JMenuItem(emoji);
            item.addActionListener(a -> react(id, e, emoji));
            menu.add(item);
        }
        if (!e.myReaction.isEmpty()) {
            JMenuItem remove = new JMenuItem("Убрать реакцию");
            remove.addActionListener(a -> react(id, e, ""));
            menu.add(remove);
        }
        return menu;
    }

    private void react(String id, Chat.Entry e, String emoji) {
        inBackground(() -> chat.react(id, e.ref, emoji), "Не удалось поставить реакцию.", null);
    }

    private static JComponent leftAligned(JComponent c) {
        c.setAlignmentX(Component.LEFT_ALIGNMENT);
        return c;
    }

    private JTextArea textBlock(String text, Color color) {
        JTextArea area = new JTextArea(text);
        area.setEditable(false);
        area.setOpaque(false);
        area.setLineWrap(true);
        area.setWrapStyleWord(true);
        area.setForeground(color);
        area.setFont(label("", 14, INK).getFont().deriveFont(16f));
        area.setBorder(new EmptyBorder(2, 0, 2, 0));
        area.setAlignmentX(Component.LEFT_ALIGNMENT);
        // Wrap to the visible width of the history, not to one long line.
        int width = Math.max(200, scroll.getViewport().getWidth() - 40);
        area.setSize(width, Short.MAX_VALUE);
        area.setMaximumSize(new Dimension(Integer.MAX_VALUE, area.getPreferredSize().height));
        return area;
    }

    /** A picture scaled to at most PICTURE_WIDTH; cached, since the history is rebuilt on every change. */
    private ImageIcon pictureIcon(File file) {
        String key = file.getPath();
        if (pictures.containsKey(key)) return pictures.get(key);
        ImageIcon icon = null;
        try {
            BufferedImage image = ImageIO.read(new ByteArrayInputStream(chat.picture(file)));
            if (image != null) {
                int w = Math.min(PICTURE_WIDTH, image.getWidth());
                int h = Math.max(1, image.getHeight() * w / image.getWidth());
                icon = new ImageIcon(image.getScaledInstance(w, h, Image.SCALE_SMOOTH));
            }
        } catch (Exception ignored) { /* An unreadable picture shows as nothing. */ }
        pictures.put(key, icon);
        return icon;
    }

    // ---- Header actions --------------------------------------------------------------------

    private void showActions(String id) {
        actions.removeAll();
        if (id != null && chat.isChannel(id)) {
            if (chat.canWrite(id)) actions.add(button("Ссылка на канал", false, () -> copyChannelLink(id)));
            else actions.add(button("Отписаться", false, () -> unfollow(id)));
        } else if (id != null && chat.isGroup(id)) {
            actions.add(button("Покинуть группу", false, () -> leaveGroup(id)));
        } else if (id != null && chat.isRequest(id)) {
            actions.add(button("Принять", true, () -> acceptRequest(id)));
            actions.add(button("Заблокировать", false, () -> block(id)));
        } else if (id != null) {
            actions.add(button("Сверить ключи", false, () -> compareKeys(id)));
            actions.add(button("Заблокировать", false, () -> block(id)));
        }
        actions.revalidate();
        actions.repaint();
    }

    // ---- Strangers and keys -------------------------------------------------------------------

    private void acceptRequest(String id) {
        if (JOptionPane.showConfirmDialog(frame, wrapped(chat.requestNotice(id)), "Принять контакт?",
                JOptionPane.OK_CANCEL_OPTION, JOptionPane.QUESTION_MESSAGE) != JOptionPane.OK_OPTION) return;
        inBackground(() -> chat.acceptRequest(id), "Не удалось принять контакт.", null);
    }

    private void block(String id) {
        if (JOptionPane.showConfirmDialog(frame, wrapped(Texts.block(chat.title(id))), "Заблокировать?",
                JOptionPane.YES_NO_OPTION, JOptionPane.WARNING_MESSAGE) != JOptionPane.YES_OPTION) return;
        inBackground(() -> chat.block(id), "Не удалось заблокировать.", null);
    }

    private void showBlocked() {
        List<String> people = chat.blocked();
        String[] names = new String[people.size()];
        for (int i = 0; i < names.length; i++) names[i] = chat.title(people.get(i));
        JList<String> list = new JList<>(names);
        list.setSelectionMode(ListSelectionModel.SINGLE_SELECTION);
        int choice = JOptionPane.showOptionDialog(frame, new JScrollPane(list), "Заблокированные", JOptionPane.DEFAULT_OPTION,
                JOptionPane.PLAIN_MESSAGE, null, new String[]{"Разблокировать", "Закрыть"}, "Закрыть");
        if (choice == 0 && list.getSelectedIndex() >= 0) {
            String id = people.get(list.getSelectedIndex());
            inBackground(() -> chat.unblock(id), "Не удалось разблокировать.", null);
        }
    }

    private void compareKeys(String id) {
        try {
            String number = chat.safetyNumber(id);
            if (number == null) {
                error(Texts.NO_NUMBER_YET);
                return;
            }
            JTextArea digits = new JTextArea(number);
            digits.setEditable(false);
            digits.setFont(new Font(Font.MONOSPACED, Font.PLAIN, 22));
            int choice = JOptionPane.showOptionDialog(frame, new Object[]{wrapped(Texts.COMPARE_KEYS), digits},
                    "Сверка ключей" + (chat.isVerified(id) ? " · уже сверены" : ""), JOptionPane.DEFAULT_OPTION, JOptionPane.PLAIN_MESSAGE, null,
                    new String[]{"Совпадает", "Не совпадает", "Закрыть"}, "Закрыть");
            if (choice == 0) chat.setVerified(id, true);
            if (choice == 1) {
                chat.setVerified(id, false);
                JOptionPane.showMessageDialog(frame, wrapped(Texts.KEYS_DIFFER), "Ключи разные", JOptionPane.WARNING_MESSAGE);
            }
            refresh(null);
        } catch (Exception ex) { error("Не удалось показать число."); }
    }

    private static JLabel wrapped(String text) {
        JLabel l = new JLabel();
        String safe = text.replace("&", "&amp;").replace("<", "&lt;");
        l.setText("<html><p style='width:" + DIALOG_WIDTH + "px'>" + safe + "</p></html>");
        return l;
    }

    private void copyChannelLink(String id) {
        try {
            String link = chat.channelLink(id);
            if (link == null) {
                error("Ссылка появится, когда у вас будут почтовые узлы: включите интернет и подождите.");
                return;
            }
            Toolkit.getDefaultToolkit().getSystemClipboard().setContents(new StringSelection(link), null);
            JOptionPane.showMessageDialog(frame, "Ссылка на канал скопирована.", "Канал", JOptionPane.INFORMATION_MESSAGE);
        } catch (Exception ex) { error("Не удалось скопировать ссылку."); }
    }

    private void leaveGroup(String id) {
        if (JOptionPane.showConfirmDialog(frame, "Покинуть группу «" + chat.title(id) + "»?", "Группа",
                JOptionPane.YES_NO_OPTION) != JOptionPane.YES_OPTION) return;
        inBackground(() -> chat.leaveGroup(id), "Не удалось покинуть группу.", null);
    }

    private void unfollow(String id) {
        if (JOptionPane.showConfirmDialog(frame, "Отписаться от канала «" + chat.title(id) + "»?", "Канал",
                JOptionPane.YES_NO_OPTION) != JOptionPane.YES_OPTION) return;
        chat.unfollow(id);
        refresh(null);
    }

    // ---- New group and channel -------------------------------------------------------------

    private void newGroup() {
        List<String> people = chat.contacts();
        if (people.isEmpty()) { error("Сначала добавьте контакты."); return; }
        JTextField title = new JTextField(24);
        JPanel boxes = new JPanel(new GridLayout(0, 1));
        List<JCheckBox> checks = new ArrayList<>();
        for (String id : people) {
            JCheckBox c = new JCheckBox(chat.title(id));
            checks.add(c);
            boxes.add(c);
        }
        JScrollPane list = new JScrollPane(boxes);
        list.setPreferredSize(new Dimension(320, Math.min(240, 28 * people.size() + 8)));
        Object[] form = {"Название группы:", title, "Участники:", list};
        if (JOptionPane.showConfirmDialog(frame, form, "Новая группа", JOptionPane.OK_CANCEL_OPTION,
                JOptionPane.PLAIN_MESSAGE) != JOptionPane.OK_OPTION) return;
        List<String> chosen = new ArrayList<>();
        for (int i = 0; i < people.size(); i++) if (checks.get(i).isSelected()) chosen.add(people.get(i));
        String name = title.getText();
        String[] created = new String[1];
        inBackground(() -> created[0] = chat.createGroup(name, chosen), "Не удалось создать группу.",
                () -> refresh(created[0]));
    }

    private void newChannel() {
        String title = JOptionPane.showInputDialog(frame, "Название канала:", "Новый канал", JOptionPane.PLAIN_MESSAGE);
        if (title == null) return;
        String[] created = new String[1];
        inBackground(() -> created[0] = chat.createChannel(title), "Не удалось создать канал.",
                () -> refresh(created[0]));
    }

    // ---- Composer --------------------------------------------------------------------------

    private void validateInput() {
        int n = input.getDocument().getLength();
        boolean writable = current != null && chat.canWrite(current);
        hint.setForeground(n > 500 ? new Color(0xB12A32) : MUTED);
        if (current == null) hint.setText("Буфер обмена читается только по нажатию кнопки.");
        else if (chat.isRequest(current)) hint.setText("Чтобы ответить, примите контакт.");
        else if (!writable) hint.setText("Только автор пишет в канал. Правая кнопка мыши — реакция.");
        else hint.setText("Enter — отправить    Shift+Enter — новая строка    Правая кнопка — реакция    " + n + " / 500");
        send.setVisible(current == null || writable);
        picture.setVisible(current == null || writable);
        send.setEnabled(!sending && writable && n <= 500 && !input.getText().trim().isEmpty());
        picture.setEnabled(!sending && writable && n <= 500);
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
            afterSend(id, original);
        }));
    }

    private void afterSend(String id, String original) {
        if (Objects.equals(current, id)) {
            if (original.equals(input.getText())) input.setText("");
            select(id);
            input.requestFocusInWindow();
        } else if (original.equals(drafts.get(id))) drafts.remove(id);
    }

    /** Picks a picture, shrinks it to fit the limits, and sends it with the typed text as its caption. */
    private void sendPicture() {
        if (!picture.isEnabled()) return;
        JFileChooser chooser = new JFileChooser();
        chooser.setFileFilter(new FileNameExtensionFilter("Картинки", "jpg", "jpeg", "png", "gif", "bmp"));
        if (chooser.showOpenDialog(frame) != JFileChooser.APPROVE_OPTION) return;
        File file = chooser.getSelectedFile();
        String id = current, caption = input.getText().trim();
        sending = true;
        validateInput();
        chat.async(() -> {
            BufferedImage image = ImageIO.read(file);
            if (image == null) throw new java.io.IOException("Это не картинка");
            byte[] bytes = compress(image, chat.settings.mediaMaxSide, chat.settings.mediaMaxBytes);
            chat.sendPicture(id, bytes, "image/jpeg", caption);
        }, failure -> SwingUtilities.invokeLater(() -> {
            sending = false;
            validateInput();
            if (failure != null) {
                error("Не удалось отправить картинку." + (failure.getMessage() == null ? "" : "\n" + failure.getMessage()));
                return;
            }
            if (Objects.equals(current, id) && input.getText().trim().equals(caption)) input.setText(""); // the caption went with it
            refresh(null);
        }));
    }

    /** JPEG with the longer side at most maxSide; lower quality first, then smaller, until it fits maxBytes. */
    static byte[] compress(BufferedImage source, int maxSide, int maxBytes) throws java.io.IOException {
        double scale = Math.min(1.0, (double) maxSide / Math.max(source.getWidth(), source.getHeight()));
        while (true) {
            BufferedImage image = scaled(source, scale);
            for (float quality = 0.85f; quality >= 0.39f; quality -= 0.1f) {
                byte[] bytes = jpeg(image, quality);
                if (bytes.length <= maxBytes) return bytes;
            }
            scale *= 0.75;
            if (image.getWidth() < 32 || image.getHeight() < 32) throw new java.io.IOException("Картинка слишком большая");
        }
    }

    private static BufferedImage scaled(BufferedImage source, double scale) {
        int w = Math.max(1, (int) Math.round(source.getWidth() * scale));
        int h = Math.max(1, (int) Math.round(source.getHeight() * scale));
        BufferedImage out = new BufferedImage(w, h, BufferedImage.TYPE_INT_RGB); // JPEG has no transparency
        Graphics2D g = out.createGraphics();
        g.setColor(Color.WHITE);
        g.fillRect(0, 0, w, h);
        g.setRenderingHint(RenderingHints.KEY_INTERPOLATION, RenderingHints.VALUE_INTERPOLATION_BILINEAR);
        g.drawImage(source, 0, 0, w, h, null);
        g.dispose();
        return out;
    }

    private static byte[] jpeg(BufferedImage image, float quality) throws java.io.IOException {
        ImageWriter writer = ImageIO.getImageWritersByFormatName("jpeg").next();
        ByteArrayOutputStream buf = new ByteArrayOutputStream();
        try (ImageOutputStream out = ImageIO.createImageOutputStream(buf)) {
            writer.setOutput(out);
            ImageWriteParam param = writer.getDefaultWriteParam();
            param.setCompressionMode(ImageWriteParam.MODE_EXPLICIT);
            param.setCompressionQuality(quality);
            writer.write(null, new IIOImage(image, null, null), param);
        } finally {
            writer.dispose();
        }
        return buf.toByteArray();
    }

    // ---- Links and logs --------------------------------------------------------------------

    private void invite() {
        try {
            Toolkit.getDefaultToolkit().getSystemClipboard().setContents(new StringSelection(Texts.invitation(chat.invitation())), null);
            JOptionPane.showMessageDialog(frame, wrapped("Приглашение скопировано. " + chat.linkAdvice(true)), Texts.INVITE, JOptionPane.INFORMATION_MESSAGE);
        } catch (Exception ex) { error("Не удалось создать приглашение."); }
    }

    private void rejectAll() {
        if (JOptionPane.showConfirmDialog(frame, wrapped(Texts.TOO_MANY_REQUESTS + " " + Texts.REJECT_ALL + "? " + Texts.REJECT_ALL_EXPLAINED),
                "Слишком много запросов", JOptionPane.OK_CANCEL_OPTION, JOptionPane.WARNING_MESSAGE) != JOptionPane.OK_OPTION) return;
        inBackground(() -> chat.rejectAllAndReplaceLink(), "Не удалось отклонить запросы.", null);
    }

    private void copyPublicLink() {
        try {
            Toolkit.getDefaultToolkit().getSystemClipboard().setContents(new StringSelection(chat.link()), null);
            int choice = JOptionPane.showOptionDialog(frame, wrapped("Ссылка скопирована. " + chat.linkAdvice(false)), Texts.PUBLIC_LINK_TITLE,
                    JOptionPane.DEFAULT_OPTION, JOptionPane.INFORMATION_MESSAGE, null, new String[]{"Понятно", "Заменить ссылку"}, "Понятно");
            if (choice == 1 && JOptionPane.showConfirmDialog(frame, wrapped(Texts.REPLACE_LINK), "Заменить ссылку?", JOptionPane.OK_CANCEL_OPTION) == JOptionPane.OK_OPTION) {
                chat.replaceLink();
                copyPublicLink();
            }
        } catch (Exception ex) { error("Не удалось скопировать ссылку."); }
    }

    private void add() {
        try {
            String link = (String) Toolkit.getDefaultToolkit().getSystemClipboard().getData(DataFlavor.stringFlavor);
            refresh(chat.addLink(link.trim()));
            input.requestFocusInWindow();
        } catch (Exception ex) { error("Не удалось добавить. Скопируйте ссылку Mesh на контакт или канал целиком и повторите."); }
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
