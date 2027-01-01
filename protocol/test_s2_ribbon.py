"""S2Ribbon.md: joint regression on two B(h) inputs, c=0. Run with python3."""
from collections import defaultdict, deque
from itertools import combinations


def front(ids, z, d):
    return set(sorted(v for v in ids if v <= z)[-d:] +
               sorted(v for v in ids if v > z)[:d])


def near(ids, u, d):
    return front(ids - {u}, u, d)


def run(n, k, w, waves, turnover=False):
    p, q = 7*k+1, 2*k+1
    r, h = 2*p, 2*p+k
    sides = [set(range(i, 2*n, 2)) for i in range(2)]
    live = set.union(*sides)
    x, y = n - n % 2, n - n % 2 + 1
    external = {x: y, y: x}
    inside = {u: near(side, u, h) for side in sides for u in side}
    cross = {u: set() for u in live}
    losses = {u: deque(maxlen=w) for u in live}
    cuts, original = {}, set()
    band, marks, jumps, relay, dial = [defaultdict(set) for _ in range(5)]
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
        if t >= 3:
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
            return closed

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
            other[u] = set()
            for pkt in relay[u]:
                for v in selected | {u}:
                    send[u, v].append(('dial', pkt))
            if not t and u in external:
                send[u, external[u]].append(('ext', (u, frozenset(front(selected | {u}, u, p)))))
            if u in cuts:
                z, remote = cuts[u]
                local = frozenset(front(selected | {u}, z, p))
                if u in local:
                    for v in cross[u]:
                        send[u, v].append(('relay', (remote, z, local)))
                    for _, _, targets in dial[u]:
                        other[u].update(targets)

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
        for (u, v), batch in send.items():
            if u not in live or v not in live:
                continue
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
        inside, cross, jumps = new_in, new_out, pending


def test_joint():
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


if __name__ == '__main__':
    test_joint()
