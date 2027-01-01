# Can a few links replace a full address book?

Place devices in ID order. If a device leaves, its neighbors can try to reconnect by calling devices a few positions farther along the line. The first experiment shows why a rule that survives one wave of departures needs a second test.

Run from the repository root with Python 3 and assertions enabled:

```sh
python3 protocol/lab/first_wave.py
python3 protocol/lab/repeated.py
python3 protocol/lab/merge.py
```

- **One wave.** On a prepared path, calling the devices two and three positions to the right passes all 2,753 validation cases. Calling only the second misses 1,653. A failure means a surviving pair has no path immediately after the transition.
- **Repeated waves.** Compare fixed contacts, larger caches, full lists and refreshed neighborhoods. In the output, a number is the first disconnected round, `None` means no observed disconnection and `inadmissible` means the departures exceeded the [local limit](../MODEL.md) on that run’s links. Only compare repairs on schedules allowed for both methods.
- **Two networks.** Check which links survive an introduction and subsequent departures. The script counts attempted calls, the largest incoming batch and the largest number of open links. Rejecting calls can reduce open links without reducing how many calls arrive.

These are finite examples. The [neighbor selection proof](../lean/MeshProtocol/Neighbors.lean) checks a local property of an ordered network. Neither establishes that an arbitrary network can reach that layout, merge and maintain short routes at low cost.
