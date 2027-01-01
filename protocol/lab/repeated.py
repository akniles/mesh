"""Ordered path, k=1. Compare frozen offsets, one-shot archive, Flood and ribbon."""
from itertools import product
from collections import Counter


def near(ids, u, r):
    return set(sorted(x for x in ids if x < u)[-r:] + sorted(x for x in ids if x > u)[:r])


def replay(n, waves, mode, w=1):
    # Path preparation: d hops of forwarding right IDs suffice for offset d.
    live = set(range(n))
    adj = {u: near(live, u, 1) for u in live}
    depth = {'parent': 3, 'cache': 16, 'archive': n, 'Flood': n, 'band': 15}[mode]
    book = {u: set(sorted(x for x in live if x > u)[:depth]) for u in live}
    if mode == 'Flood':
        book = {u: live - {u} for u in live}
    peak = Counter()
    history = []
    failure = None
    for t, gone in enumerate(waves, 1):
        assert gone <= live
        selected = {u: near(adj[u], u, 4) for u in live}
        calls = {u: book[u] - {u} for u in live}
        if mode in ('parent', 'cache') and t == 1:
            calls = {u: ids - adj[u] for u, ids in calls.items()}
        if mode == 'archive' and t > 1:
            calls = {u: set() for u in live}
        send = {u: (selected[u] if mode == 'band' and t >= 2 else
                    adj[u] if mode == 'Flood' else set()) for u in live}
        history.append(Counter({u: len(adj[u] & gone) for u in live}))
        if any(sum(h[u] for h in history[-w:]) > 1 for u in live):
            return 'inadmissible', peak
        remain = live - gone
        nxt = {u: (adj[u] | calls[u]) & remain for u in remain}
        inbox = {u: set() for u in remain}
        incoming = Counter()
        received = Counter()
        for u in live:
            size = len(book[u]) + 1 if mode == 'Flood' else len(send[u])
            peak |= Counter(degree=len(adj[u]), out=len(calls[u]), stale=len(calls[u]-live),
                            failed=len(calls[u]-remain), sent_ids=size*len(send[u]), book=len(book[u]))
            if u in remain:
                for v in send[u] & remain:
                    received[v] += size
                for v in calls[u] & remain:
                    nxt[v].add(u)
                    incoming[v] += 1
                if mode == 'band':
                    for v in send[u] & remain:
                        inbox[v].update(send[u])
        if mode == 'band':
            book = inbox
        live, adj = remain, nxt
        peak |= Counter(incoming=max(incoming.values(), default=0),
                        received_ids=max(received.values(), default=0),
                        degree=max(map(len, adj.values()), default=0))
        seen = set()
        todo = sorted(live)[:1]
        while todo:
            u = todo.pop()
            if u not in seen:
                seen.add(u)
                todo.extend(adj[u] - seen)
        if seen != live and failure is None:
            failure = t
        if mode == 'band':
            assert all(near(live, u, 5 if t == 1 else 4) <= adj[u] <= near(live, u, 15) for u in live)
    return failure, peak


if __name__ == '__main__':
    modes = ('parent', 'cache', 'archive', 'Flood', 'band')
    results = Counter()
    first = None
    for n in range(2, 8):
        for times in product(range(3), repeat=n):
            waves = [{u for u, d in enumerate(times) if d == t} for t in (1, 2)]
            if not all(waves):
                continue
            verdict = tuple(replay(n, waves, m)[0] for m in modes)
            results[verdict] += 1
            if verdict[0] == 2 and first is None:
                first = n, waves
            assert all(x in (None, 'inadmissible') for x in verdict[1:])
    print(modes, results, first)
    assert first == (5, [{1, 2}, {3}])
    assert results[2, None, None, None, None] == 24
    waves = [{1, 2}] + [{i} for i in range(3, 35)] + [set(), set()]
    for m, expected in zip(modes, (2, 15, None, None, None)):
        result, costs = replay(64, waves, m)
        print(m, result, dict(costs))
        assert result == expected
        assert replay(64, waves, m, w=2)[0] == 'inadmissible'
