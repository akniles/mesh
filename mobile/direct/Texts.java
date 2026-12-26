package mesh.direct;

/** What the Android and the Windows screens say in the same words about strangers and keys. */
final class Texts {
    static final String OLD_PROFILE = "Здесь чаты от старой версии Mesh. Новая версия шифрует иначе и не может их продолжить. "
            + "Удалить старые чаты с этого устройства и начать заново?";

    static final String REPLACE_LINK = "По старой ссылке новые люди написать вам не смогут. С теми, кто уже есть в чатах, ничего не изменится.";

    static final String COMPARE_KEYS = "Сравните число с собеседником при встрече или по телефону. "
            + "Если у вас обоих оно одинаковое, ссылку по дороге никто не подменил.";
    static final String KEYS_DIFFER = "Не пишите сюда ничего важного: ссылку могли подменить. "
            + "Заблокируйте контакт и возьмите новую ссылку при встрече.";
    static final String NO_NUMBER_YET = "Число появится, когда придёт первый ответ от собеседника.";

    static final String HIDDEN_PICTURE = "картинка появится, когда вы примете контакт";
    static final String WANTS_TO_WRITE = "Хочет написать вам";

    private Texts() {
    }

    static String block(String title) {
        return "Сообщения от «" + title + "» перестанут приходить, в общих группах тоже. "
                + "Ваша ссылка сменится: по старой новые люди написать не смогут.";
    }

    static String stranger(String name, boolean haveSameName) {
        return "«" + name + "» нет среди ваших контактов. Имя мог взять кто угодно." + (haveSameName
                ? " У вас уже есть контакт с таким именем, и ключ у него другой. Если это тот же человек с новым телефоном, "
                + "проверьте это другим способом." : "");
    }
}
