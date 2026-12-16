import SwiftUI

private let paper = Color(red: 0.97, green: 0.95, blue: 0.90)
private let accent = Color(red: 1, green: 0.39, blue: 0.08)

@main
struct MeshGeshApp: App {
    @StateObject private var chat = Chat()
    @Environment(\.scenePhase) private var phase

    var body: some Scene {
        WindowGroup {
            VStack(spacing: 0) {
                if chat.room.isEmpty { Lobby(chat: chat) }
                else { Room(chat: chat) }
            }
            .frame(maxWidth: .infinity, maxHeight: .infinity)
            .background(Color.black.ignoresSafeArea())
            .foregroundColor(paper)
            .preferredColorScheme(.dark)
            .tint(accent)
            .environment(\.locale, Locale(identifier: "ru_RU"))
            .onAppear { chat.setActive(phase == .active) }
            .onChange(of: phase) { chat.setActive($0 == .active) }
        }
    }
}

private struct Lobby: View {
    @ObservedObject var chat: Chat
    @State private var code = ""

    var body: some View {
        ScrollView {
            VStack(alignment: .leading, spacing: 20) {
                Image(systemName: "point.3.connected.trianglepath.dotted").font(.largeTitle).foregroundColor(accent)
                Text("МешГеш").font(.system(size: 46, weight: .black))
                Text("Групповой чат без интернета. Подключитесь к одной сети Wi-Fi и откройте приложение.")
                TextField("Ваше имя", text: $chat.name)
                    .onChange(of: chat.name) { value in
                        if value.utf16.count > 24 { chat.name = value.clipped(24) }
                    }
                    .padding().background(paper.opacity(0.12), in: RoundedRectangle(cornerRadius: 16))
                Button {
                    chat.join(String(Int.random(in: 100000...999999)))
                } label: {
                    Label("Создать группу", systemImage: "plus")
                        .frame(maxWidth: .infinity).padding().background(accent, in: Capsule())
                }.foregroundColor(.black).font(.headline)
                Divider()
                Text("Есть код группы?").font(.headline)
                HStack {
                    TextField("6 цифр", text: $code)
                        .monospacedDigit().keyboardType(.numberPad)
                        .onChange(of: code) { value in
                            code = String(value.filter { $0.isASCII && $0.isNumber }.prefix(6))
                        }
                    Button("Войти") { chat.join(code) }.disabled(!code.isRoom).foregroundColor(code.isRoom ? accent : .gray)
                }.font(.title3.bold()).padding().background(paper.opacity(0.12), in: RoundedRectangle(cornerRadius: 16))
                Text("Без шифрования. Код виден в сети. Участники хранят и пересылают последние 60 сообщений, пока приложение открыто. Выход не удаляет историю.")
                    .font(.footnote).foregroundColor(paper.opacity(0.75))
            }.padding(24).padding(.top, 24).frame(maxWidth: 540)
        }.scrollDismissesKeyboard(.interactively)
    }
}

private struct Room: View {
    @ObservedObject var chat: Chat
    @State private var draft = ""

    var body: some View {
        VStack(spacing: 12) {
            HStack {
                VStack(alignment: .leading, spacing: 4) {
                    Text("Группа \(chat.room)").font(.title2.bold()).monospacedDigit().textSelection(.enabled)
                    Text(chat.unavailable ? "Проверьте доступ к локальной сети" : "Рядом: \(chat.nearby) · Без шифрования")
                        .font(.caption).foregroundColor(accent)
                }
                Spacer()
                Button("Выйти") { chat.leave() }.foregroundColor(paper)
            }.padding(.horizontal)
            Divider()
            ScrollViewReader { reader in
                ScrollView {
                    LazyVStack(spacing: 10) {
                        if chat.messages.isEmpty {
                            Text("Передайте код \(chat.room) участникам. Сообщения сохранятся и отправятся, когда кто-нибудь появится в сети.")
                                .multilineTextAlignment(.center).padding(28)
                        }
                        ForEach(chat.messages) { message in
                            bubble(message, mine: message.author == chat.peer)
                        }
                        Color.clear.frame(height: 1).id("end")
                    }.padding(.horizontal)
                }
                .scrollDismissesKeyboard(.interactively)
                .onAppear { reader.scrollTo("end", anchor: .bottom) }
                .onChange(of: chat.messages.last?.id) { _ in reader.scrollTo("end", anchor: .bottom) }
            }
            HStack(alignment: .bottom) {
                TextField("Сообщение", text: $draft, axis: .vertical)
                    .lineLimit(1...5).padding(14)
                    .background(paper.opacity(0.12), in: RoundedRectangle(cornerRadius: 22))
                    .onChange(of: draft) { value in
                        if value.utf16.count > 280 { draft = value.clipped(280) }
                    }
                Button {
                    chat.send(draft)
                    draft = ""
                } label: {
                    Image(systemName: "arrow.up").font(.title2.bold()).frame(width: 48, height: 48)
                        .foregroundColor(.black).background(accent, in: Circle())
                }.disabled(draft.clipped(280).isEmpty).accessibilityLabel("Отправить")
            }.padding(.horizontal)
        }.padding(.vertical, 10)
    }

    private func bubble(_ message: Message, mine: Bool) -> some View {
        VStack(alignment: .leading, spacing: 5) {
            Text(mine ? "Вы" : message.name).font(.caption.bold())
            Text(message.text).textSelection(.enabled)
            Text(Date(timeIntervalSince1970: Double(message.at) / 1000), style: .time)
                .font(.caption2).opacity(0.7)
        }
        .foregroundColor(.black).padding(13)
        .background(mine ? accent : paper, in: RoundedRectangle(cornerRadius: 18))
        .padding(mine ? .leading : .trailing, 40)
        .frame(maxWidth: .infinity, alignment: mine ? .trailing : .leading)
    }
}
