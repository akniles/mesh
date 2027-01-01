"""Repeated repair on fixed archive positions. Start after the initial calls."""
from random import Random


def run(n, k, window, initial, waves, narrow=False, trim_calls=True):
    r = 3*k + 1
    live = set(initial)
    history = {x: [] for x in live}

    def gap(x, y):
        return (y-x) % n

    def select(x, peers, width, reverse=False):
        def distance(y):
            return gap(y, x) if reverse else gap(x, y)
        return sorted((y for y in peers if 0 < distance(y) <= n//2), key=distance)[:width]

    # No inherited edges in this overlay test. A pair may qualify both ways.
    edges = {tuple(sorted((x, y))) for y in live for x in select(y, live, r+k, True)}
    mail = set()
    repaired = peak = 0
    for t, gone in enumerate(waves):
        assert gone <= live
        adj = {x: set() for x in live}
        for x, y in edges:
            adj[x].add(y)
            adj[y].add(x)
        for x in live:
            history[x].append(len(adj[x] & gone))
            assert sum(history[x][-window:]) <= k
        width = r+k-1 if narrow and t else r+k+1
        keep = {x: set(select(x, adj[x], width) + select(x, adj[x], width, True)) for x in live}
        calls = {(x, y) for x, y in mail if 0 < gap(x, y) <= n//2 and y not in adj[x]}
        if trim_calls:
            calls = {(x, y) for x, y in calls if
                     sum(gap(x, z) < gap(x, y) for z in adj[x]) < r+k+1}
        peak = max([peak] + [sum(a == x for a, _ in calls) for x in live])
        # The relay can mention a target departing during this send.
        mail = {(x, y) for v in live - gone for x in select(v, adj[v], r, True)
                if x not in gone for y in select(v, adj[v], r)}
        live -= gone
        edges = {(x, y) for x, y in edges if x in live and y in live and
                 y in keep[x] and x in keep[y]}
        added = {tuple(sorted((x, y))) for x, y in calls if x in live and y in live}
        repaired += len(added)
        edges |= added
        # Independent oracle: count intervening survivors, not linked neighbors.
        for x in live:
            for y in live:
                if 0 < gap(x, y) <= n//2 and sum(0 < gap(x, z) < gap(x, y) for z in live) < r:
                    if tuple(sorted((x, y))) not in edges:
                        return (t+1, x, y), repaired, peak
    return None, repaired, peak


if __name__ == '__main__':
    args = (10, 1, 1, range(10), [set(), {1}])
    assert run(*args, narrow=True)[0] == (2, 0, 5)
    assert run(*args)[0] is None
    quiet = (16, 1, 1, range(16), [set()]*6)
    assert run(*quiet, trim_calls=False) == (None, 88, 3)
    assert run(*quiet) == (None, 40, 3)
    rng = Random(9)
    for k, n in [(1, 11), (1, 24), (2, 32)]:
        total = peak = 0
        for i in range(300):
            initial = [x for x in range(n) if rng.random() < .9]
            rng.shuffle(initial)
            window = 1 + i % 2
            waves = [set(initial[t:t+k]) if (t // k) % window == 0 else set()
                     for t in range(0, 10*k, k)]
            failure, added, attempts = run(n, k, window, initial, waves)
            assert failure is None, failure
            total += added
            peak = max(peak, attempts)
        print(n, k, 'new links after startup:', total, 'peak attempts:', peak)
