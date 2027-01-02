"""Five-round cyclic renewal. Global order is only a test oracle."""
from random import Random


class LossExceeded(Exception):
    pass


def views(order, x, width):
    i = order.index(x)
    rest = order[i+1:] + order[:i]
    return rest[:width], rest[::-1][:width]


def extend(x, row, mail, d, width):
    for i in reversed(range(len(row))):
        if row[i] in mail:
            chain = row[:i+1] + mail[row[i]][d]
            return chain[:chain.index(x) if x in chain else width][:width]
    return row


def splice(x, rows, pivot, remote, width):
    f, b = rows
    if x == pivot:
        return (remote[0] + f)[:width], (b + remote[1])[:width]
    if pivot in f:
        j = f.index(pivot) + 1
        f = (f[:j] + remote[0] + f[j:])[:width]
    if pivot in b:
        j = b.index(pivot)
        b = (b[:j] + remote[1] + b[j:])[:width]
    return f, b


def run(k, window, size, count, seed, saturate=False, *, balanced=False,
        traffic=None, retire=True, sliced=False, observe=None, renewals=()):
    assert balanced or (observe is None and not renewals)
    rng = Random(seed)
    width = max(size-1, 25*k+1)
    groups = [list(range(i*size, (i+1)*size)) for i in range(count)]
    state = {x: views(g, x, width) for g in groups for x in g}
    edges = {x: set(f+b) for x, (f, b) in state.items()}
    history = {x: [] for x in state}
    exits = peak = extra = 0
    last = set()
    active = set()

    def epoch(a, b, pair, departures=None):
        nonlocal active, exits, peak, extra
        if pair:
            def cut(g, p):
                j = g.index(p)+1
                return g[j:] + g[:j]
            merged = cut(a, pair[0]) + cut(b, pair[1])
        else:
            merged = a
        active = set(merged)
        live = merged
        plan = {}
        truth = {x: views(g, x, width) for g in ([a, b] if pair else [a]) for x in g}
        informed = {}
        marks = {}
        for step in range(5):
            # Select exits against pre-transition links, including departing observers.
            gone = set()
            if departures is not None:
                gone = departures.get(step, set()) & active
                assert gone.isdisjoint(pair or ())
            candidates = [] if departures is not None else sorted(active - set(pair or ()))
            rng.shuffle(candidates)
            if step == 0:
                candidates.sort(key=lambda x: x not in last)
            for y in candidates:
                if not saturate and y not in last and rng.random() > 0.008:
                    continue
                if all(sum(history[x]) + len(edges[x] & gone) < k for x in edges[y]):
                    gone.add(y)
            for x in active:
                history[x].append(len(edges[x] & gone))
                if sum(history[x]) > k:
                    raise LossExceeded(x, tuple(history[x]))
                if len(history[x]) == window:
                    history[x].pop(0)
            before = active.copy()
            active -= gone
            exits += len(gone)
            if step == 0:
                cap = 11 * ((width - 1) // 25)
                packets = {y: tuple(row[:cap] for row in state[y]) for y in before}
                for x in active:
                    mail = {y: packets[y] for y in edges[x] & active}
                    plan[x] = tuple(extend(x, state[x][d], mail, d, width) for d in range(2))
                    full = {y: state[y] for y in mail}
                    assert plan[x] == truth[x] == tuple(
                        extend(x, state[x][d], full, d, width) for d in range(2))
            if step == 1 and pair:
                for p, q in (pair, pair[::-1]):
                    f, bwd = plan[q]
                    informed[p] = p, ((f+[q])[:width], ([q]+bwd)[:width])
            if step == 2:
                # Per-recipient marks from the pivot, using its frozen rows.
                for p in informed:
                    for d, row in enumerate(state[p]):
                        for j, y in enumerate(row[10*k:14*k+1], 10*k+1):
                            if y in edges[p]:
                                marks.setdefault(y, []).append((d, j))

                informed = {y: info for x, info in informed.items() if x in active
                            for y in (edges[x] | {x}) & active}
            if step == 3:
                # Keep direct copies. Count repeat attempts before exits or deduplication.
                inbox = {}
                copies = {x: info for x, info in informed.items() if x in active}
                senders = marks.keys() & informed.keys()
                received = dict.fromkeys(before, 0)
                sent = dict.fromkeys(before, 0)
                for x in senders:
                    f, r = informed[x][1]
                    cost = 1 + len(f) + len(r)
                    recipients = edges[x]
                    if sliced:
                        # Index before removing lost links: distances are frozen.
                        recipients = set()
                        if len(marks[x]) == 1:
                            d, j = marks[x][0]
                            recipients = edges[x].intersection(state[x][d][width-10*k-j:width-j])
                        assert len(recipients) <= 10*k
                    for y in recipients:
                        sent[x] += cost
                        received[y] += cost
                        inbox[y] = inbox.get(y, 0) + 1
                        if x in active and y in active:
                            previous = copies.setdefault(y, informed[x])
                            assert previous == informed[x]
                assert max(inbox.values(), default=0) <= 2*(4*k+1)
                for x in before:
                    assert inbox.get(x, 0) + (x in senders) <= 2*(4*k+1)
                    assert sent[x] <= 2*width*(2*width+1)
                    if traffic is not None:
                        traffic.add((received[x], sent[x]))
                informed = copies
            if step == 4:
                survivors = [y for y in merged if y in active]
                targets = {}
                plans = {}
                # Departures suppress delivery, not the choice of attempts.
                for x in before:
                    rows = plan[x]
                    if x in informed:
                        pivot, remote = informed[x]
                        rows = splice(x, rows, pivot, remote, width)
                    assert rows == views(merged, x, width)
                    targets[x] = set(sum(rows, [])) - {x}
                    peak = max(peak, len(targets[x] - edges[x]))
                    plans[x] = rows
                # Include callers leaving now and targets lost in earlier rounds.
                offered = {x: set() for x in before}
                for x in before:
                    for y in (targets[x] - edges[x]) & before:
                        offered[y].add(x)
                for x in before:
                    assert offered[x] <= targets[x]
                    assert len(offered[x] | (targets[x] - edges[x])) <= 2*width
                incoming = {x: set() for x in active}
                for x in active:
                    for y in (targets[x] - edges[x]) & active:
                        incoming[y].add(x)
                for x in active:
                    # A unilateral close vetoes even a successful call.
                    kept_old = {y for y in edges[x] & active
                                if x in targets[y] and y in targets[x]}
                    new = kept_old | incoming[x] | ((targets[x] - edges[x]) & active)
                    assert all(x in targets[y] for y in new)
                    assert new == targets[x] & active
                    f, rev = plans[x]
                    state[x] = ([y for y in f if y in new], [y for y in rev if y in new])
                    for row, expected in zip(state[x], views(survivors, x, width)):
                        assert row == expected[:len(row)]
                        assert len(row) >= min(width-10*k, len(expected))
                    for old, kept in zip(plans[x], state[x]):
                        assert len(old) - len(kept) <= 10*k
                    extra += len(new - edges[x])
                    edges[x] = new
            else:
                for x in active:
                    edges[x] -= gone
            live = [x for x in merged if x in active]
            if observe is not None:
                observe(tick + step, before, active, edges, state,
                        targets if step == 4 else None)
            for g in ([a, b] if pair and step < 4 else [merged]):
                left = [x for x in g if x in active]
                assert all(y in edges[x] for x, y in zip(left, left[1:]))
        return live

    if balanced:
        # Merge every pair of equal-sized networks at each level. Choose fresh
        # introducers at the previous deadline, before the old pair leaves.
        assert count >= 2 and count.bit_count() == 1 and size >= 3
        tick = start = 0
        due = set()
        while len(groups) > 1:
            pivots = [(min(set(a)-due), min(set(b)-due))
                      for a, b in zip(groups[::2], groups[1::2])]
            switch = (start+4)//5*5
            while tick < switch:
                groups = [epoch(g, [], None, {start-tick: due}) for g in groups]
                due = set()
                tick += 5
            groups = [epoch(a, b, p, {start-tick: due})
                      for a, b, p in zip(groups[::2], groups[1::2], pivots)]
            due = {x for p in pivots for x in p} if retire else set()
            tick += 5
            start += 9
        active = set(epoch(groups[0], [], None, {start-tick: due}))
        assert exits == (2*(count-1) if retire else 0)
        live = [x for x in groups[0] if x in active]
        for schedule in renewals:
            tick += 5
            live = epoch(live, [], None, schedule)
        return len(active), exits, peak, extra//2

    joining = True
    while groups:
        a = groups.pop()
        b = groups.pop() if groups and joining else []
        pair = (rng.choice(a), rng.choice(b)) if b else None
        live = epoch(a, b, pair)
        last = set(pair or ())
        if live and (pair or groups):
            groups.append(live)
        joining = not joining
    return len(active), exits, peak, extra//2


if __name__ == '__main__':
    # Two waves nine transitions apart fit separate windows, but not ten rounds.
    assert run(2, 9, 3, 4, 42, balanced=True)[0] == 6
    try:
        run(2, 10, 3, 4, 42, balanced=True)
    except LossExceeded as error:
        x, losses = error.args
        assert losses == (2,) + (0,)*8 + (1 if x in (1, 7) else 2,)
    else:
        raise AssertionError('lost the history across the splice')
    traffic = set()
    assert run(2, 9, 6, 64, 42, balanced=True, traffic=traffic) == (258, 126, 52, 18026)
    assert max(a+b for a, b in traffic) == 1751 + 10300
    traffic.clear()
    run(2, 9, 6, 64, 42, balanced=True, traffic=traffic, retire=False)
    assert (1854, 0) in traffic and (1751, 10506) in traffic
    assert max(a+b for a, b in traffic) == 12257
    for retire in (True, False):
        traffic.clear()
        args = (2, 9, 6, 64, 42)
        assert run(*args, balanced=True, retire=retire, sliced=True, traffic=traffic) == run(
            *args, balanced=True, retire=retire)
        assert max(b for a, b in traffic) == 2060
        assert max(a+b for a, b in traffic) == (2987 if retire else 2060)
    # Device 4 chooses three calls on its last transition; survivors peak at two.
    assert run(1, 1, 2, 3, 112) == (0, 6, 3, 8)
    # Each clique can lose five non-introducers before the first crossing.
    assert run(1, 1, 6, 2, 42, True)[1] == 12
    for params in [(0, 1, 1, 50), (1, 3, 4, 60), (2, 1, 6, 80), (2, 4, 5, 65)]:
        assert run(*params, 42, sliced=True) == run(*params, 42)
        print(params, 'survivors, exits, peak outgoing, new links:', run(*params, 42))
