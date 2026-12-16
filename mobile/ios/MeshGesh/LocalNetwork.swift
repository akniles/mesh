import Foundation
import Network

final class LocalNetwork {
    private static let service = "_meshgesh._tcp"
    private var listener: NWListener?
    private var browser: NWBrowser?
    private var timer: Timer?
    private var endpoints = Set<NWEndpoint>()
    private var sessions: [ObjectIdentifier: Exchange] = [:]
    private var listening = false
    private var browsing = false
    private var peer = ""
    var packet: Packet?
    var receive: ((Packet) -> Void)?
    var status: ((Int, Bool) -> Void)?

    func start(peer: String, packet: Packet) {
        self.peer = peer
        self.packet = packet
        discover()
        timer = Timer.scheduledTimer(withTimeInterval: 6, repeats: true) { [weak self] _ in
            guard let self else { return }
            if self.listener == nil || self.browser == nil { self.discover() }
            for endpoint in self.endpoints { self.exchange(NWConnection(to: endpoint, using: .tcp)) }
        }
    }

    func stop() {
        timer?.invalidate()
        timer = nil
        listener?.cancel()
        listener = nil
        browser?.cancel()
        browser = nil
        listening = false
        browsing = false
        endpoints.removeAll()
        packet = nil
        let current = Array(sessions.values)
        sessions.removeAll()
        current.forEach { $0.close() }
        status?(0, false)
    }

    private func report() { status?(endpoints.count, !listening || !browsing) }

    private func discover() {
        guard let room = packet?.room else { return }
        let prefix = "Mesh-\(room)-"
        if listener == nil {
            do {
                let server = try NWListener(using: .tcp)
                listener = server
                server.service = NWListener.Service(name: prefix + peer, type: Self.service)
                server.newConnectionHandler = { [weak self, weak server] connection in
                    guard let self, let server, self.listener === server else { connection.cancel(); return }
                    self.exchange(connection)
                }
                server.stateUpdateHandler = { [weak self, weak server] state in
                    guard let self, let server, self.listener === server else { return }
                    if case .ready = state { self.listening = true } else { self.listening = false }
                    if case .failed = state { self.listener = nil; server.cancel() }
                    self.report()
                }
                server.start(queue: .main)
            } catch { report() }
        }
        guard browser == nil else { return }
        let search = NWBrowser(for: .bonjour(type: Self.service, domain: nil), using: .tcp)
        browser = search
        search.stateUpdateHandler = { [weak self, weak search] state in
            guard let self, let search, self.browser === search else { return }
            if case .ready = state { self.browsing = true } else { self.browsing = false }
            if case .failed = state {
                self.endpoints.removeAll()
                self.browser = nil
                search.cancel()
            }
            self.report()
        }
        search.browseResultsChangedHandler = { [weak self, weak search] results, _ in
            guard let self, let search, self.browser === search else { return }
            let found = Set(results.compactMap { result -> NWEndpoint? in
                guard case let .service(name, _, _, _) = result.endpoint, name.hasPrefix(prefix) else { return nil }
                let id = String(name.dropFirst(prefix.count))
                return id.isPeer && id != self.peer ? result.endpoint : nil
            })
            let added = found.subtracting(self.endpoints)
            self.endpoints = found
            self.report()
            for endpoint in added { self.exchange(NWConnection(to: endpoint, using: .tcp)) }
        }
        search.start(queue: .main)
    }

    private func exchange(_ connection: NWConnection) {
        guard sessions.count < 64, let packet else { connection.cancel(); return }
        let key = ObjectIdentifier(connection)
        let session = Exchange(connection: connection) { [weak self] result in
            guard let self, self.sessions.removeValue(forKey: key) != nil else { return }
            if let result, result.room == packet.room { self.receive?(result) }
        }
        sessions[key] = session
        session.start(packet)
    }
}

// One full-duplex, LF-delimited snapshot per TCP connection.
private final class Exchange {
    private let limit = 256 * 1024
    private let connection: NWConnection
    private var completion: ((Packet?) -> Void)?
    private var buffer = Data()
    private var sent = false
    private var received: Packet?

    init(connection: NWConnection, completion: @escaping (Packet?) -> Void) {
        self.connection = connection
        self.completion = completion
    }

    func start(_ packet: Packet) {
        guard var data = try? JSONEncoder().encode(packet), data.count < limit else { close(); return }
        data.append(10)
        connection.stateUpdateHandler = { [weak self] state in
            if case .failed = state { self?.close() }
        }
        connection.start(queue: .main)
        connection.send(content: data, completion: .contentProcessed { [weak self] error in
            guard let self else { return }
            if error != nil { self.close(); return }
            self.sent = true
            if self.received != nil { self.close() }
        })
        read()
        DispatchQueue.main.asyncAfter(deadline: .now() + 5) { [weak self] in self?.close() }
    }

    private func read() {
        connection.receive(minimumIncompleteLength: 1, maximumLength: min(16384, limit - buffer.count)) {
            [weak self] chunk, _, complete, error in
            guard let self else { return }
            if let chunk {
                if let lf = chunk.firstIndex(of: 10) {
                    self.buffer.append(contentsOf: chunk[..<lf])
                    self.received = try? JSONDecoder().decode(Packet.self, from: self.buffer)
                    if self.sent { self.close() }
                    return
                }
                self.buffer.append(chunk)
            }
            if complete || error != nil || self.buffer.count >= self.limit { self.close() }
            else { self.read() }
        }
    }

    func close() {
        let finish = completion
        completion = nil
        connection.cancel()
        finish?(received)
    }
}
