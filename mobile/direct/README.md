# Mesh Direct 0.7 — с чего начать

Чаты для Android 9+ и Windows x64: личные, группы до 100 человек, каналы до 10 000 читателей, картинки и реакции. Прототип для тестовых данных. Серверов у приложения нет: через интернет сообщения идут напрямую или через устройства других пользователей, а публичный брокер помогает только найти собеседника. Сообщения шифруются ключами, которые всё время меняются, а файлы на устройстве — ключом, который хранит система. Внешнего аудита не было. С версиями 0.6 и старше не переписывается и их чаты не открывает.

[Требования и полевой тест](REQUIREMENTS.md) · [Устройство и идеи](DESIGN.md) · [Как защищена переписка](SECURITY.md) · [Приёмка и обновления](ACCEPTANCE.md) · [Как находят друг друга](RENDEZVOUS.md) · [Почтовые узлы](MAILBOXES.md) · [Картинки, реакции, группы](CONTENT.md) · [Каналы](CHANNELS.md) · [Открытые проблемы](ISSUES.md)

## Запуск из исходников без Android SDK

Из корня репозитория в Bash (Linux или Git Bash), Python 3 и JDK 17 в PATH. Для последней команды нужен рабочий стол. Тест Wire отправляет UDP broadcast в локальную сеть: запускайте в доверенной сети с разрешённым broadcast.

```bash
python3 budget.py
. mobile/direct/build-env.sh
bash mobile/direct/libs.sh
out=$(mktemp -d)
javac -encoding UTF-8 --release $java_release -cp "$(class_path jvm windows)" -d "$out" "${core[@]}" "${desktop_only[@]}" mobile/direct/tests/*.java
java -ea -cp "$out:$(class_path jvm)" mesh.direct.Pair
java -ea -cp "$out:$(class_path jvm)" mesh.direct.Wire
java -cp "$out:$(class_path jvm windows)" mesh.direct.Desktop
```

`Pair` проверяет изоляцию диалогов, восстановление с диска, дубликат и ACK без сети. `Wire` поднимает два клиента в одной JVM, переключает получателя OFFLINE → WIFI и проверяет очередь из пяти сообщений по UDP. Это не переключение физического интерфейса. `budget.py` ограничивает долю тестовых строк в mobile/ до 10%.

## Сборка APK и переносимого EXE

`bash mobile/direct/build.sh` из корня на Linux. Сначала один раз `bash mobile/direct/libs.sh`: он скачает библиотеки из [libs.txt](libs.txt) и сверит хеши. Остальное окружение нужно подготовить самим. Сверяйте имена каталогов с [build.sh](build.sh). В `~/.cache/mesh-sdk/` нужны:

- `jdk/bin/` (JDK 17), `android-35/android.jar` и `android-15/` (Android Build Tools: aapt2, d8, zipalign, apksigner с библиотеками);
- `win.zip` — Windows x64 JRE 17 Azul Zulu, SHA-256 закреплён в скрипте; [метаданные пакета](https://api.azul.com/metadata/v1/zulu/packages/34d43d53-0815-42a8-ac90-042b9c8f1f9a);
- `nsis/usr/` — распакованные deb-пакеты nsis, nsis-common и 7zip. Нужен `lib/7zip/7z` относительно этого каталога.

Проверено 2026-12-24 с `platform-35_r02.zip` и `build-tools_r35_linux.zip` с dl.google.com, в контейнере `eclipse-temurin:17-jdk`. Build Tools собраны только под x86-64: на Mac с Apple Silicon запускайте контейнер с `--platform linux/amd64`.

Для своей тестовой подписи создайте отдельный PKCS12, если его ещё нет. Пример для Bash:

```bash
k="$HOME/.config/mesh-signing"
( set -euC; umask 077; mkdir -p "$k"; test ! -e "$k/android.p12"
  openssl rand -hex 24 > "$k/pass"
  keytool -genkeypair -alias debug -keystore "$k/android.p12" -storetype PKCS12 -storepass:file "$k/pass" -keyalg RSA -keysize 3072 -validity 3650 -dname CN=MeshTest )
bash mobile/direct/build.sh
```

Выход: `dist/Mesh-Direct.apk` и `dist/Mesh-Direct-win64.exe`. Не коммитьте ключи, пароли, инвайты, профили, реальные логи. Другой ключ не обновит уже установленный APK; удаление приложения стирает личность и историю. Корневой `build.py` собирает сайт, не клиент.
