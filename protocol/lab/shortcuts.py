"""Replay deterministic cyclic decisions over a shared physical switch."""
from epoch import run


class Replay:
    def __init__(self, window, limit):
        self.window, self.limit = window, limit
        self.links, self.slots, self.mail = {}, {}, {}
        self.losses, self.excess = {}, []
        self.peak_calls = self.peak_degree = self.peak_messages = 0

    def seed(self, x, rows):
        f, b = rows
        if f:
            self.slots[x][0, 1] = f[0], x
            self.slots[x][0, -1] = b[0], b[0]

    def __call__(self, t, before, live, base, rows, targets):
        for x in before:
            if t == 0:
                self.links[x] = set(sum(rows[x], []))
                self.slots[x] = {}
                self.seed(x, rows[x])
                self.losses[x] = []
            history = self.losses[x]
            history.append(len(self.links[x] & (before - live)))
            del history[:-self.window]
            if sum(history) > self.limit:
                self.excess.append((t, x, tuple(history)))
        if t % 5 == 3:
            for x in before:
                self.mail[x] = {}
            for m in before:
                sent = 0
                for (j, d), (x, a) in self.slots[m].items():
                    if d != -1 or (j, 1) not in self.slots[m]:
                        continue
                    y, b = self.slots[m][j, 1]
                    if x == y or a == b or not {x, y} <= self.links[m]:
                        continue
                    for u, v, role in [(x, y, 1), (y, x, -1)]:
                        sent += 1
                        if m in live and u in live:
                            assert (j+1, role) not in self.mail[u]
                            self.mail[u][j+1, role] = v, min(a, b)
                self.peak_messages = max(self.peak_messages, sent)
        if targets is None:
            for x in live:
                self.links[x] &= live
                assert base[x] <= self.links[x]
            return
        want = {x: targets[x] | {y for y, _ in self.mail[x].values()} for x in before}
        calls = {x: want[x] - self.links[x] for x in before}
        for x in live:
            kept = {y for y in self.links[x] & live if y in want[x] and x in want[y]}
            incoming = {y for y in live if x in calls[y]}
            new = kept | incoming | (calls[x] & live)
            assert new == want[x] & live and new & targets[x] == base[x]
            self.links[x] = new
            self.slots[x] = {key: pair for key, pair in self.mail[x].items() if pair[0] in new}
            self.seed(x, rows[x])
            self.peak_degree = max(self.peak_degree, len(new))
        self.peak_calls = max([self.peak_calls] + [len(calls[x]) for x in before])
        for x in live:
            for (j, d), (y, label) in self.slots[x].items():
                assert y in self.links[x] and self.slots[y][j, -d] == (x, label)


def replay(*renewals):
    trace = Replay(9, 1)
    run(1, 9, 7, 16, 42, balanced=True, retire=False, sliced=True,
        observe=trace, renewals=renewals)
    return trace


if __name__ == '__main__':
    old = replay({}, {}, {})
    new = replay({}, {}, {}, {})
    assert 81 not in old.links[0] and new.slots[0][5, 1] == (81, 0)
    assert old.slots[0][4, 1][0] == 93 and old.slots[93][4, 1][0] == 81
    for step in (3, 4):
        trace = replay({}, {}, {}, {step: {93}})
        assert not trace.excess
        assert (81 in trace.links[0]) == (step == 4)
        assert trace.slots[0].get((5, 1)) == ((81, 0) if step == 4 else None)
        assert trace.slots[81].get((5, -1)) == ((0, 0) if step == 4 else None)
    assert not old.links[21] & old.links[81]
    assert new.links[21] & new.links[81] == {0, 102}
    assert not replay({}, {}, {}, {4: {21, 81}}, {}, {}).excess
    late = replay({}, {}, {}, {}, {0: {21, 81}}, {})
    split = replay({}, {}, {}, {4: {21}}, {0: {81}}, {})
    assert {x for t, x, _ in late.excess if t == 60} == {0, 102}
    assert split.excess[0] == (60, 0, (0,)*7 + (1, 1))
    print('Quiet growth peaks (calls, links, midpoint sends):',
          new.peak_calls, new.peak_degree, new.peak_messages)
