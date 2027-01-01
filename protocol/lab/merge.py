"""Check two ordered networks introduced at round zero under repeated departures."""
from collections import defaultdict, deque
from itertools import combinations


def front(ids, z, d):
    return set(sorted(v for v in ids if v <= z)[-d:] +
               sorted(v for v in ids if v > z)[:d])


def near(ids, u, d):
    return front(ids - {u}, u, d)


def ids(batch):
    total = 0
    for kind, data in batch:
        if kind == 'band':
            total += len(data)
        elif kind == 'jump':
            total += 1
        else:
            total += len(data) - 1 + len(data[-1])
    return total


def run(n, k, w, waves, turnover=False, bootstrap=None, stale=False, anchor=None,
        costs=None, peaks=None):
    p, q = 7*k+1, 2*k+1
    r, h = 2*p, 2*p+k
    sides = [set(range(i, 2*n, 2)) for i in range(2)]
    live = set.union(*sides)
    x, y = n - n % 2, n - n % 2 + 1
    if anchor is not None:
        x, y = anchor, anchor+1
    external = {x: y, y: x}
    inside = {u: near(side, u, h) for side in sides for u in side}
    cross = {u: set() for u in live}
    losses = {u: deque(maxlen=w) for u in live}
    if bootstrap:
        # Compare a single offer sampled before admission with one sampled
        # just afterwards. Deliver both at tick 2 (buffer the early one).
        early = {u: front(side, u, p) for side, u in zip(sides, (x, y))}
        # Two paths; emulate the sorted preparation stream on each separately.
        old = {u: near(side, u, 1) for side in sides for u in side}
        calls = {u: {v for v in side if v != u and (bootstrap == 'clique' or v > u)}
                 for side in sides for u in side}
        gone = waves.get(1, set())
        assert gone <= live and gone.isdisjoint(external)
        for u in live:
            losses[u].append(len(old[u] & gone))
            if sum(losses[u]) > k:
                return None
        live -= gone
        inside = {u: old[u] & live for u in live}
        peak = 0
        for v in live:
            inbox = sorted(u for u in live if v in calls[u])
            peak = max(peak, len(inbox))
            for u in (inbox if bootstrap == 'clique' else inbox[-h:]):
                inside[v].add(u)
                inside[u].add(v)
        for side in sides:
            for u in side & live:
                assert inside[u] == near(side & live, u, n if bootstrap == 'clique' else h)
        stats = sum(map(len, calls.values())), peak, max(map(len, inside.values()))
        # Relative t=0 is now physical tick 1. Keep the loss queues.
        waves = {t-1: gone for t, gone in waves.items() if t > 1}
    cuts, original = {}, set()
    band, marks, jumps, relay, dial = [defaultdict(set) for _ in range(5)]
    tx, rx = {}, {}
    closed = 0
    stable = max(waves, default=0) + 2*n.bit_length() + 3
    for t in range(stable + 1):
        # Oracle only: check against actual ranks and hidden side labels.
        for side in sides:
            order = sorted(side & live)
            for i, u in enumerate(order):
                assert near(side & live, u, r) <= inside[u] <= side & live
                assert cross[u] <= live - side
                if t == stable:
                    assert marks[u] == {(j, order[b]) for j in range(1, n.bit_length())
                                        for b in (i-2**j, i+2**j) if 0 <= b < len(order)}
        if stale and t >= 3:
            assert t != 3 or {(u, v) for u in live for v in cross[u]} == {
                (0, y), (y, 0), (1, x), (x, 1), (x, y), (y, x)}
            if t >= 4:
                assert live == {0, 1} and not any(cross.values())
                assert not any(relay.values()) and not any(dial.values())
        elif t >= 3:
            a, b = [front(side & live, z, q) for side, z in zip(sides, (x, y))]
            assert all(b <= cross[u] for u in a)
            if a and b:
                assert a | b <= cuts.keys()
            if t == 3:
                original = {u for u in live if cross[u]}
        if t == stable:
            if turnover:
                assert len(original) == 4*p and not original & live and closed
                assert all(side & live for side in sides)
            return (stats, closed) if bootstrap else closed

        # Local outboxes. No parity or global rank lookup.
        send = defaultdict(list)
        calls, other, close = {}, {}, {}
        for u in live:
            selected = near(inside[u], u, r)
            for v in selected:
                send[u, v].append(('band', selected))
            levels = defaultdict(set)
            levels[0] = near(selected, u, 1)
            for j, v in marks[u]:
                levels[j].add(v)
            for j, peers in levels.items():
                assert len(peers) <= 2
                if len(peers) == 2:
                    l, b = sorted(peers)
                    assert l < u < b
                    send[u, l].append(('jump', (j+1, b)))
                    send[u, b].append(('jump', (j+1, l)))
            calls[u] = (band[u] - {u}) | {v for _, v in jumps[u]}
            close[u] = inside[u] - near(inside[u], u, h if not t else r) - calls[u]
            closed += len(close[u])
            # Keep the full intent for retention above, but only dial missing peers.
            calls[u] -= inside[u]
            other[u] = set()
            for pkt in relay[u]:
                # The packet carries this side's fixed cut. Filter before
                # forwarding, not only when the recipient decides to call.
                for v in front(selected | {u}, pkt[0], p):
                    send[u, v].append(('dial', pkt))
            if not t and u in external:
                targets = early[u] if stale else front(selected | {u}, u, p)
                send[u, external[u]].append(('ext', (u, frozenset(targets))))
            if u in cuts:
                z, remote = cuts[u]
                local = frozenset(front(selected | {u}, z, p))
                if u in local:
                    for v in cross[u]:
                        send[u, v].append(('relay', (remote, z, local)))
                    for _, _, targets in dial[u]:
                        other[u].update(targets)

        proposed = sum(map(len, other.values()))
        for u in live:
            other[u] -= cross[u]
        # A marker repeats just this position. Missing tail slots expire.
        wire = {key: [None if i < len(tx.get(key, ())) and tx[key][i] == item else item
                      for i, item in enumerate(batch)] for key, batch in send.items()}
        if peaks is not None:
            messages, payload, repeats, whole, partial, cache = [defaultdict(int) for _ in range(6)]
            for (u, v), batch in tx.items():
                cache[u] += ids(batch)
                cache[v] += ids(rx[u, v])
            for (u, v), batch in send.items():
                if u != v:
                    messages[u] += len(batch)
                    changed = [item for item in wire[u, v] if item is not None]
                    repeats[u] += len(batch) - len(changed)
                    payload[u] += len(changed)
                    if tx.get((u, v)) != batch:
                        whole[u] += ids(batch)
                    partial[u] += ids(changed)
            peaks[t] = (max((len(calls[u] | other[u]) for u in live), default=0),
                        max(messages.values(), default=0), max(payload.values(), default=0),
                        max(repeats.values(), default=0), max(whole.values(), default=0),
                        max(partial.values(), default=0), max(cache.values(), default=0))
        # Count attempted work before departures, including stale targets.
        for side in sides:
            partners = {u for u in side & live if cross[u] or other[u]}
            assert len(partners) <= 2*p
            assert len(set().union(*(other[u] for u in partners))) <= 2*p
            recipients = {v for (_, v), batch in send.items() if v in side
                          and any(kind == 'dial' for kind, _ in batch)}
            assert len(recipients) <= 2*p

        gone = waves.get(t+1, set())
        assert gone <= live and (t >= 3 or not gone & external.keys())
        for u in live:
            losses[u].append(len((inside[u] | cross[u]) & gone))
            if sum(losses[u]) > k:
                return None
        live -= gone
        incoming = defaultdict(set)
        for u in live:
            for v in (calls[u] | other[u]) & live:
                incoming[v].add(u)
        band, marks, pending, relay, dial = [defaultdict(set) for _ in range(5)]
        received = {}
        for (u, v), frame in wire.items():
            if u not in live or v not in live:
                continue
            batch = [rx[u, v][i] if item is None else item for i, item in enumerate(frame)]
            assert batch == send[u, v]
            received[u, v] = batch
            for kind, data in batch:
                if kind == 'ext':
                    assert not t and v == external[u]
                    kind, data = 'relay', (v, *data)
                else:
                    assert v == u or v in inside[u] | cross[u]
                if kind == 'band':
                    band[v].update(data)
                elif kind == 'jump':
                    pending[v].add(data)
                else:
                    previous = cuts.setdefault(v, data[:2])
                    assert previous == data[:2]
                    (relay if kind == 'relay' else dial)[v].add(data)
        new_in, new_out = {}, {}
        for u in live:
            edges = ((inside[u] | cross[u] | incoming[u] | calls[u] | other[u]) & live) - close[u]
            edges = {v for v in edges if u not in close[v]}
            new_in[u] = edges & (inside[u] | calls[u])
            new_out[u] = edges - new_in[u]
            marks[u] = {(j, v) for j, v in jumps[u] if v in edges}
        successful = sum(len(other[u] & live) for u in live)
        fresh = {(u, v) for u in live for v in new_out[u] - cross[u]}
        delivered = {(u, v) for u in live for v in other[u] & live}
        assert fresh == delivered | {(v, u) for u, v in delivered}
        opened = len(fresh) // 2
        assert opened <= successful <= 2 * opened
        if costs is not None:
            costs[t] = proposed, sum(map(len, other.values())), successful, opened
        # Keep only batches on continuing ordinary links, in each direction.
        tx = {(u, v): batch for (u, v), batch in send.items() if u in live
              and v in inside[u] | cross[u] and v in new_in[u] | new_out[u]}
        rx = {(u, v): batch for (u, v), batch in received.items()
              if u in inside[v] | cross[v] and u in new_in[v] | new_out[v]}
        assert tx == rx
        inside, cross, jumps = new_in, new_out, pending


def test_joint():
    peaks = {}
    assert run(2, 1, 1, {}, peaks=peaks) is not None
    assert peaks[1][4:6] == (5, 4) and peaks[2][4:6] == (1, 0)
    assert run(6, 0, 1, {}, peaks=peaks) is not None
    assert peaks[1][:2] == (2, 7) and peaks[5] == (0, 11, 0, 11, 0, 0, 58)
    assert run(64, 1, 1, {6: {64}}, peaks=peaks) is not None
    assert peaks[6][4:6] == (1590, 1371)
    assert peaks[max(peaks)] == (0, 73, 0, 73, 0, 0, 3182)
    print('post-loss peak outgoing IDs (whole vs positional), quiet cache IDs:',
          peaks[6][4:6], peaks[max(peaks)][6])
    # A proposal can refer to an existing link or to a departed target.
    costs = {}
    assert run(4, 1, 1, {4: {4}}, costs=costs) is not None
    assert costs[2] == (32, 32, 32, 16)
    assert costs[5] == (28, 4, 0, 0)
    assert costs[6] == (24, 0, 0, 0)
    # With no losses, forwarding to all three local IDs would exceed two.
    assert run(3, 0, 1, {}) is not None
    # Search all extra pairs at the protection boundary, including cross losses.
    accepted = 0
    for a, b in combinations(set(range(12)) - {6, 7}, 2):
        for t in (2, 3, 5, 6):
            ok = run(6, 2, 2, {4: {6, 7}, t: {a, b}}) is not None
            assert ok == (t in (2, 6)), (a, b, t)
            accepted += ok
    assert accepted == 90, accepted
    # Remove the entire initial bridge in successive pairs, no quiet repair phase.
    waves = {4+2*i: {96+2*d, 97+2*d} for i, d in enumerate([0, *range(1, 16), *range(-14, 0)])}
    count = run(96, 2, 2, waves, turnover=True)
    assert count is not None
    print('admissible:', accepted, '/ 180; endpoint closures:', count)


def test_archive():
    # At the right endpoint the 15 advertised IDs can miss the only
    # other survivor on each path. Both runs pay the same startup cost.
    waves = {1: set(range(2, 30)), 5: {30, 31}}
    for stale in (True, False):
        assert run(16, 2, 2, waves, bootstrap='right', stale=stale, anchor=30) is not None
    for mode in ('clique', 'right'):
        # W=2: losing both neighbours in tick 1 bars a third loss in tick 2.
        for t in (2, 3):
            ok = run(6, 2, 2, {1: {4, 8}, t: {0}, 5: {6, 7}}, bootstrap=mode)
            assert (ok is not None) == (t == 3)
        waves = {1: set(range(2, 42)), 5: {96, 97}, 7: {98, 99}}
        stats, closed = run(96, 2, 2, waves, bootstrap=mode)
        assert stats == ((18240, 75, 75) if mode == 'clique' else (9120, 75, 64))
        print(mode, 'attempts, peak inbox, degree:', stats, 'closures:', closed)


if __name__ == '__main__':
    test_joint()
    test_archive()
