"""Turns the events of a field test into numbers and a verdict. Used by `collector.py report`.

How it counts. Every private chat has two streams of numbered items, one each
way; a group post is one item in the stream to each member. The sender logs
`QUEUE p1 #57`, the receiver `RX p1 #57 UDP`. `p1` is only a local number, so
at each start, and when a chat gets its keys, a device logs which pair it
belongs to and how many items it has:

    PAIR p1 <tag> sent=57 received=40

Both devices compute the same tag, and only if their safety numbers are equal.
"""
import re
import statistics
from collections import Counter, defaultdict
from dataclasses import dataclass, field

MINUTE_MS = 60_000
PAIR = re.compile(r"PAIR (p\d+) (\S+) sent=(\d+) received=(\d+)")
ITEM = re.compile(r"(QUEUE|RX|ACK) (p\d+) #(\d+)(?: (LAN|UDP|MAILBOX|RELAY|BROKER))?( part)?")
START = re.compile(r"START contacts=\d+ unreadable=(\d+) pairs=(\d+)")
ABOUT_PEER = re.compile(r"(BLOCK|UNREADABLE|SESSION_RESTART|KEYS_REFUSED) (p\d+)")

ACCEPTED, REJECTED, NOT_ENOUGH = "ПРИНЯТО", "НЕ ПРИНЯТО", "МАЛО ДАННЫХ"
EXIT_CODES = {ACCEPTED: 0, REJECTED: 1, NOT_ENOUGH: 2}


@dataclass
class Limits:
    messages: int  # in each direction of a pair
    pairs: int  # with enough messages
    grace_ms: int  # an item is lost if both devices were heard from this long after it was sent


@dataclass
class Side:
    """What one device knows about one pair."""
    sent: int = 0
    received: int = 0
    queued_at: dict = field(default_factory=dict)  # number -> time
    arrived_at: dict = field(default_factory=dict)
    parts: int = 0  # of pictures, among those that arrived
    routes: Counter = field(default_factory=Counter)
    twice: list = field(default_factory=list)
    blocked: bool = False


@dataclass
class Device:
    id: str
    name: str = "?"
    keys: str = "?"
    closed: str = "-"  # whether it gets messages while the app is closed; only phones say
    versions: list = field(default_factory=list)
    operators: set = field(default_factory=set)
    networks: set = field(default_factory=set)
    starts: int = 0
    opened: bool = False  # it was an open node, so it could keep mail for others
    last_seen: int = 0  # by the server's clock
    missing_events: int = 0
    problems: list = field(default_factory=list)  # each of these fails the test
    pairs: dict = field(default_factory=lambda: defaultdict(Side))

    @property
    def short(self):
        return self.id[:8]


# ---- One device ---------------------------------------------------------------------------


def runs(events):
    """Splits a device's events at each start: `p1` means the same peer only until the next one."""
    run = []
    for event in events:
        if event[2].startswith("START ") and run:
            yield run
            run = []
        run.append(event)
    if run:
        yield run


def read_device(device_id, rows):
    """rows: (id, received, wall, event), ordered by id."""
    device = Device(device_id)
    device.last_seen = max(received for _, received, _, _ in rows)
    device.missing_events = rows[-1][0] - len(rows)
    # The server's clock is the common one. The fastest upload shows how far the device's clock is from it.
    offset = min(received - wall for _, received, wall, _ in rows)
    known = set()  # tags this device had at its last complete start
    for run in runs([(number, wall + offset, event) for number, _, wall, event in rows]):
        known = read_run(device, run, known)
    return device


def read_run(device, run, known):
    tags, at_start = {}, {}
    start = START.fullmatch(run[0][2])
    for _, _, event in run:
        if pair := PAIR.fullmatch(event):
            peer, tag, sent, received = pair.groups()
            tags[peer] = tag
            at_start.setdefault(tag, (int(sent), int(received)))
    if start:
        device.starts += 1
        if int(start[1]):
            device.problems.append(f"не читаются файлы чатов: {start[1]}")
        # The first PAIR lines belong to the start itself; the rest are new acquaintances.
        first = [PAIR.fullmatch(event) for _, _, event in run[1:1 + int(start[2])]]
        if len(first) == int(start[2]) and all(first):
            here = {pair[2] for pair in first}
            for tag in here:
                check_history(device, tag, *at_start[tag])
            for tag in known - here:
                device.problems.append(f"пропал чат {tag}")
            known = here
    for _, at, event in run:
        read_event(device, tags, at, event)
    for tag, (sent, received) in at_start.items():
        side = device.pairs[tag]
        side.sent, side.received = max(side.sent, sent), max(side.received, received)
    return known | set(tags.values())


def check_history(device, tag, sent, received):
    """After a restart a device must have at least what it had before."""
    before = device.pairs[tag]
    for what, had, has in (("отправленных", before.sent, sent), ("полученных", before.received, received)):
        if has < had:
            device.problems.append(f"пара {tag}: после запуска {what} {has}, а было {had}")


def read_event(device, tags, at, event):
    if item := ITEM.fullmatch(event):
        kind, peer, number, route = item[1], item[2], int(item[3]), item[4]
        if peer not in tags:
            return  # the peer never answered, so there is nothing to compare with
        side = device.pairs[tags[peer]]
        if kind == "QUEUE":
            side.queued_at.setdefault(number, at)
            side.sent = max(side.sent, number)
        elif kind == "RX":
            if number in side.arrived_at:
                side.twice.append(number)
            side.arrived_at.setdefault(number, at)
            side.received = max(side.received, number)
            side.routes[route] += 1
            side.parts += bool(item[5])
    elif about := ABOUT_PEER.match(event):
        tag = tags.get(about[2])
        if about[1] != "BLOCK":
            device.problems.append(f"пара {tag or '?'}: {event}")
        elif tag:
            device.pairs[tag].blocked = True
    elif event.startswith("DEVICE "):
        device.name = event[len("DEVICE "):]
    elif event.startswith("KEYS "):
        device.keys = event[len("KEYS "):]
    elif event.startswith("RIGHTS "):
        device.closed = "нет" if "false" in event else "да"
    elif event.startswith("VERSION "):
        version = event[len("VERSION "):]
        if version not in device.versions:
            device.versions.append(version)
    elif event.startswith("OPERATOR "):
        device.operators.add(event[len("OPERATOR "):])
    elif event.startswith("NETWORK "):
        device.networks.add(event[len("NETWORK "):])
    elif event == "MAILBOX_OPEN":
        device.opened = True


# ---- Two devices ------------------------------------------------------------------------------


@dataclass
class Stream:
    """Items from one device to another."""
    tag: str
    sender: Device
    receiver: Device
    sent: int
    arrived: int
    messages: int  # the same, but a picture is one
    lost: list
    waiting: int
    twice: list
    delays: list  # ms
    routes: Counter


def compare(tag, sender, receiver, grace_ms):
    out, into = sender.pairs[tag], receiver.pairs[tag]
    heard = min(sender.last_seen, receiver.last_seen)
    lost = []
    waiting = 0
    # Items are taken strictly in order, so everything up to `received` is there.
    for number in range(into.received + 1, out.sent + 1):
        if out.queued_at.get(number, 0) + grace_ms <= heard:
            lost.append(number)
        else:
            waiting += 1
    delays = [max(0, at - out.queued_at[number]) for number, at in into.arrived_at.items() if number in out.queued_at]
    return Stream(tag, sender, receiver, out.sent, into.received, into.received - into.parts, lost, waiting, into.twice, delays, into.routes)


def streams(devices, grace_ms):
    by_tag = defaultdict(list)
    for device in devices:
        for tag in device.pairs:
            by_tag[tag].append(device)
    found, silent, blocked = [], [], 0
    for tag, sides in sorted(by_tag.items()):
        if any(device.pairs[tag].blocked for device in sides):
            blocked += 1
        elif len(sides) != 2:
            silent.append((tag, sides[0]))
        else:
            found += [compare(tag, sides[0], sides[1], grace_ms), compare(tag, sides[1], sides[0], grace_ms)]
    return found, silent, blocked


# ---- Text -----------------------------------------------------------------------------------


def duration(ms):
    for size, unit in ((86_400_000, "д"), (3_600_000, "ч"), (60_000, "мин")):
        if ms >= size:
            return f"{ms / size:.1f} {unit}"
    return f"{ms / 1000:.0f} с"


def numbers(items, most=5):
    return ", ".join(f"№ {n}" for n in items[:most]) + (f" и ещё {len(items) - most}" if len(items) > most else "")


def table(header, rows):
    rows = [header] + [[str(cell) for cell in row] for row in rows]
    widths = [max(len(row[i]) for row in rows) for i in range(len(header))]
    return ["  ".join(cell.ljust(width) for cell, width in zip(row, widths)).rstrip() for row in rows]


def verdict(devices, found, silent, limits):
    """Reasons to reject, and reasons to wait."""
    wrong, thin = [], []
    for device in devices:
        wrong += [f"{device.short}: {problem}" for problem in device.problems]
        if device.missing_events:
            thin.append(f"{device.short}: журнал неполный, не хватает событий: {device.missing_events}")
    enough = Counter()
    for s in found:
        way = f"пара {s.tag}, {s.sender.short} → {s.receiver.short}"
        if s.lost:
            wrong.append(f"{way}: потеряно {len(s.lost)}: {numbers(s.lost)}")
        if s.twice:
            wrong.append(f"{way}: пришло дважды: {numbers(s.twice)}")
        if s.arrived > s.sent:
            thin.append(f"{way}: получено больше, чем есть в журнале отправителя")
        enough[s.tag] += s.messages >= limits.messages
    full = sum(1 for ways in enough.values() if ways == 2)
    if full < limits.pairs:
        thin.append(f"пар, где в каждую сторону дошло не меньше {limits.messages}: {full}, нужно {limits.pairs}")
    thin += [f"пара {tag}: журнал есть только с {device.short}" for tag, device in silent]
    if not any(device.opened for device in devices):
        thin.append("ни одно устройство не было открытым узлом: доставка через почтовые узлы не проверена")
    return wrong, thin


def report(rows, limits):
    """rows: (device, id, received, wall, event), ordered by device and id. Returns the text and the verdict."""
    by_device = defaultdict(list)
    for device, *event in rows:
        by_device[device].append(event)
    if not by_device:
        return "Событий нет.", NOT_ENOUGH
    devices = [read_device(device, events) for device, events in by_device.items()]
    end = max(device.last_seen for device in devices)
    found, silent, blocked = streams(devices, limits.grace_ms)

    text = ["УСТРОЙСТВА"]
    text += table(["id", "что это", "версии", "операторы", "сети", "ключ файлов", "работает в фоне", "запусков", "узел", "молчит"], [
        [d.short, d.name, " → ".join(d.versions), " ".join(sorted(d.operators)) or "-", " ".join(sorted(d.networks)), d.keys, d.closed,
         d.starts, "да" if d.opened else "-", duration(end - d.last_seen)] for d in devices])
    text += ["", "ПАРЫ"]
    text += table(["пара", "откуда → куда", "сообщений", "отправлено", "дошло", "потеряно", "в пути", "дважды", "медиана", "самое долгое"], [
        [s.tag, f"{s.sender.short} → {s.receiver.short}", s.messages, s.sent, s.arrived, len(s.lost), s.waiting, len(s.twice),
         duration(statistics.median(s.delays)) if s.delays else "-", duration(max(s.delays)) if s.delays else "-"] for s in found])

    routes = sum((s.routes for s in found), Counter())
    total = sum(routes.values())
    text += ["", "«Сообщений» — сколько дошло, если картинку считать за одно. В остальных числах картинка — это до 118 частей.",
             f"Всего дошло: {sum(s.arrived for s in found)}, потеряно: {sum(len(s.lost) for s in found)}, "
                 f"в пути: {sum(s.waiting for s in found)}."]
    if total:
        text.append("Каким путём: " + ", ".join(f"{route} {100 * n / total:.0f}%" for route, n in routes.most_common()) + ".")
    if blocked:
        text.append(f"Не считались пары, где кто-то заблокировал другого: {blocked}.")

    wrong, thin = verdict(devices, found, silent, limits)
    result = REJECTED if wrong else NOT_ENOUGH if thin else ACCEPTED
    text += ["", result] + [f"  - {reason}" for reason in wrong + thin]
    return "\n".join(text), result
