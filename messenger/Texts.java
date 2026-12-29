package mesh.direct;

import mesh.core.Identity;
import mesh.core.LinkException;
import mesh.core.Node;

/** What the Android and the Windows screens say in the same words. */
final class Texts {
    private static final long DAY_MS = 24 * 3600_000L;

    static final String OLD_PROFILE = "Здесь чаты от старой версии Mesh. Новая версия шифрует иначе и не может их продолжить. "
            + "Удалить старые чаты с этого устройства и начать заново?";

    static final String REPLACE_LINK = "По старой ссылке новые люди написать вам не смогут. С теми, кто уже есть в чатах, ничего не изменится.";

    static final String COMPARE_KEYS = "Сравните число с собеседником при встрече или по телефону. "
            + "Если у вас обоих оно одинаковое, ссылку по дороге никто не подменил.";
    static final String KEYS_DIFFER = "Не пишите сюда ничего важного: ссылку могли подменить. "
            + "Заблокируйте контакт и возьмите новую ссылку при встрече.";
    static final String NO_NUMBER_YET = "Число появится, когда придёт первый ответ от собеседника.";

    static final String BACKGROUND_TITLE = "Чтобы сообщения приходили";
    static final String BACKGROUND = "У Mesh нет сервера, который разбудил бы телефон. Поэтому приложение само следит за новыми сообщениями, "
            + "даже когда оно закрыто.\n\nРазрешите ему показывать уведомления и работать в фоне без ограничений батареи. "
            + "Иначе сообщения придут, только когда вы откроете Mesh.";
    static final String BACKGROUND_MISSING = "Пока Mesh закрыт, сообщения могут не приходить: не хватает разрешений.";
    static final String MAKER_SWITCH = "На вашем телефоне есть ещё одна настройка. Она называется «Автозапуск» или «Запуск приложений», "
            + "а иногда «Работа в фоновом режиме». Найдите её для Mesh и включите. Если такой настройки нет, ничего делать не нужно.";

    static final String HIDDEN_PICTURE = "картинка появится, когда вы примете контакт";
    static final String WANTS_TO_WRITE = "Хочет написать вам";
    static final String REQUEST_WITHOUT_TEXT = "Сообщение придёт, когда вы примете запрос.";
    static final String CAME_BY_INVITATION = "Пришёл по вашему приглашению";
    static final String NO_ANSWER_YET = "Ещё не ответил на ваше приглашение или запрос";

    static final String INVITE = "Пригласить друга";
    static final String PUBLIC_LINK_TITLE = "Общая ссылка";
    static final String PUBLIC_LINK = "Эту ссылку можно дать многим. По ней вам приходят запросы, и вы решаете, кого принять. "
            + "Пока вы не приняли запрос, человек не узнает, получили ли вы его. Другу лучше отправить личное приглашение.";
    static final String NO_NODES_IN_LINK = "Почтовых узлов в ссылке пока нет: первое сообщение дойдёт, только когда вы оба в сети.";
    static final String NODES_IN_LINK = "В ссылке есть IP-адреса ваших почтовых узлов. Через несколько дней они могут устареть.";
    static final String TOO_MANY_REQUESTS = "Запросов слишком много. Похоже, ваша общая ссылка попала к чужим людям.";
    static final String REJECT_ALL = "Отклонить все и заменить ссылку";
    static final String REJECT_ALL_EXPLAINED = "Все запросы без ответа удалятся, общая ссылка сменится. С вашими контактами ничего не изменится.";

    static final String FIELD_TEST = "Это тестовая версия. Она сама отправляет организатору теста журнал: время, модель устройства, "
            + "мобильного оператора, с какими устройствами вы переписываетесь и дошли ли сообщения. Текста, имён и ключей в нём нет. "
            + "Выключить можно в «Диагностике теста». Ещё она хранит и пересылает зашифрованные письма для контактов.";

    static final String BAD_NAME = "Имя от 1 до " + Identity.MAX_NAME + " символов";

    private Texts() {
    }

    /** How we reach a contact now. */
    static String route(Node.Route route) {
        switch (route) {
            case NO_NETWORK:
                return "Нет связи";
            case SEARCHING_LOCALLY:
                return "Поиск в локальной сети";
            case MAILBOX:
                return "Через почтовые узлы";
            case DIRECT:
                return "Напрямую · UDP";
            default:
                return "Ищем связь…";
        }
    }

    static String badLink(LinkException.Reason reason) {
        switch (reason) {
            case OTHER_VERSION:
                return "Эта ссылка от другой версии Mesh. Обновите приложение у обоих и попросите новую.";
            case OUR_OWN:
                return "Это твоя ссылка";
            case BLOCKED:
                return "Этот контакт заблокирован. Сначала разблокируйте его.";
            default:
                return "Скопируй ссылку mesh://contact/ целиком";
        }
    }

    static String invitationAdvice(long worksMs) {
        return "Приглашение для одного человека. Сработает один раз и только в ближайшие " + worksMs / DAY_MS
                + " дней. Кто первым его откроет, сразу станет вашим контактом, поэтому отправьте его лично.";
    }

    /** What goes to the friend, through any other app. */
    static String invitation(String link) {
        return "Давай переписываться в Mesh. Установи приложение, скопируй это сообщение и нажми в Mesh «Добавить из буфера».\n\n" + link;
    }

    static String block(String title) {
        return "Сообщения от «" + title + "» перестанут приходить, в общих группах тоже. "
                + "Если он пришёл не по личному приглашению, общая ссылка сменится: по старой новые люди написать не смогут.";
    }

    static String stranger(String name, boolean haveSameName) {
        return "«" + name + "» нет среди ваших контактов. Имя мог взять кто угодно. Пока вы не ответили, он не знает, дошёл ли запрос." + (haveSameName
                ? " У вас уже есть контакт с таким именем, и ключ у него другой. Если это тот же человек с новым телефоном, "
                + "проверьте это другим способом." : "");
    }
}
