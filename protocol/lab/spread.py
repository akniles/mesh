"""Static singleton merger: one ordinary crossing to the minimum ID.

Each epoch sends the singleton ID, forwards it, then calls it. Keep old
links and accept all calls. No exits, so both policies pay zero losses.
"""


def replay(n, radius, cap, epochs):
    links = {0}
    for epoch in range(1, epochs + 1):
        calls = set()
        for relay in links:
            packet = [i for i in range(n) if abs(relay - i) <= radius]
            calls.update(packet[:cap])
        fresh = calls - links
        links.update(calls)
        expected = min(n, 1 + radius * epoch, cap or n)
        assert calls == links == set(range(expected))
        yield len(calls), len(fresh), len(links)


if __name__ == '__main__':
    for n in (1, 2, 6, 7, 12, 13, 96):
        for cap in (None, 6):
            batches = list(replay(n, 11, cap, 10))
            print(n, cap, 'peak calls, new links, degree:', *map(max, zip(*batches)))
