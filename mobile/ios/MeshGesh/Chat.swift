import Foundation
import Combine

extension String {
    func clipped(_ limit: Int) -> String {
        var result = ""
        for character in trimmingCharacters(in: .whitespacesAndNewlines) {
            guard result.utf16.count + String(character).utf16.count <= limit else { break }
            result.append(character)
        }
        return result.trimmingCharacters(in: .whitespacesAndNewlines)
    }

    var isRoom: Bool { utf8.count == 6 && utf8.allSatisfy { (48...57).contains($0) } }
    var isPeer: Bool {
        utf8.count == 8 && utf8.allSatisfy { (48...57).contains($0) || (97...102).contains($0) }
    }
}

struct Message: Codable, Identifiable {
    let id: String
    let author: String
    let name: String
    let text: String
    let at: Int64

    var valid: Bool {
        UUID(uuidString: id) != nil && author.isPeer && at > 0 && at < 253402300800000 &&
        name.utf16.count <= 24 && text.utf16.count <= 280 &&
        !name.clipped(24).isEmpty && !text.clipped(280).isEmpty
    }
}

struct Packet: Codable {
    let room: String
    var messages: [Message]
}

// State and Network.framework callbacks are confined to the main queue.
final class Chat: ObservableObject {
    private let defaults = UserDefaults.standard
    private let network = LocalNetwork()
    private var active = false
    let peer: String
    @Published private(set) var room: String = ""
    @Published private(set) var messages: [Message] = []
    @Published private(set) var nearby = 0
    @Published private(set) var unavailable = false
    @Published var name: String { didSet { defaults.set(name, forKey: "name") } }

    init() {
        let saved = UserDefaults.standard.string(forKey: "peer") ?? ""
        let identity = saved.isPeer ? saved : String(UUID().uuidString.lowercased().prefix(8))
        peer = identity
        name = UserDefaults.standard.string(forKey: "name") ?? "Гость-\(identity.prefix(4))"
        defaults.set(peer, forKey: "peer")
        network.status = { [weak self] count, error in
            self?.nearby = count
            self?.unavailable = error
        }
        network.receive = { [weak self] packet in
            guard let self, self.room == packet.room else { return }
            self.merge(packet.messages)
        }
        join(defaults.string(forKey: "room") ?? "")
    }

    func join(_ code: String) {
        guard code.isRoom else { return }
        room = code
        defaults.set(code, forKey: "room")
        messages = []
        if let data = defaults.data(forKey: "history.\(code)"),
           let packet = try? JSONDecoder().decode(Packet.self, from: data), packet.room == code {
            merge(packet.messages)
        }
        restart()
    }

    func leave() {
        room = ""
        defaults.removeObject(forKey: "room")
        messages = []
        restart()
    }

    func setActive(_ value: Bool) {
        active = value
        restart()
    }

    private func restart() {
        network.stop()
        guard active, room.isRoom else { return }
        network.start(peer: peer, packet: Packet(room: room, messages: messages))
    }

    func send(_ draft: String) {
        let text = draft.clipped(280)
        guard room.isRoom, !text.isEmpty else { return }
        let alias = name.clipped(24)
        merge([Message(id: UUID().uuidString.lowercased(), author: peer,
                       name: alias.isEmpty ? "Гость" : alias, text: text,
                       at: Int64(Date().timeIntervalSince1970 * 1000))])
    }

    private func merge(_ incoming: [Message]) {
        var ids = Set(messages.map { $0.id.lowercased() })
        let additions = incoming.filter { $0.valid && ids.insert($0.id.lowercased()).inserted }
        guard !additions.isEmpty else { return }
        let ordered = (messages + additions).sorted { ($0.at, $0.id) < ($1.at, $1.id) }
        messages = Array(ordered.suffix(60))
        let packet = Packet(room: room, messages: messages)
        if let data = try? JSONEncoder().encode(packet) {
            defaults.set(data, forKey: "history.\(room)")
        }
        network.packet = packet
    }
}
