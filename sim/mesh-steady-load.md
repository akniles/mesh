# How to compare networks of different size

**Question.** If a simulation with 1,000 devices needs more traffic than one with 100, is it because the network is larger, or because each device did more?

**Answer.** Use `run.sh steady`. In it every device writes at the same moments in a network of any size, and has the same number of contacts and links. What changes is only the number of devices. With 100 to 1,000 devices, traffic per device stayed at about 9.3–9.7 kB ([RESULTS.md](RESULTS.md#the-same-number-of-messages-per-device)).

**Does it still apply?** The method and the tool do. The numbers are from version 0.4 in December 2026, in a simulated local network without mailbox nodes.

To study how devices join a network, use `run.sh growth` instead: see [README.md](README.md#a-growing-network).

## How it works

- **Devices.** All of them exist from the start. Each runs the real app.
- **Contacts and links.** They are drawn separately. In the example below a device has at most four contacts and six possible links. Having a contact does not mean that there is a link. The network is random: it has no regions, no groups of friends, and nobody with very many contacts.
- **Messages.** Each device has its own random moments for writing. They depend only on its number and the seed. Time is divided into slots, and in each slot a device writes at most one message, to one of its contacts. With 40 slots and a probability of 5% this is two messages per device on average. A device that is offline writes too, and its message waits.
- **Phases.** 10 seconds without messages, 20 seconds with messages, 5 seconds for the last ones to arrive.
- **What is counted.** All messages, from the moment they were written. Traffic includes searching, repeats, copies and lost packets, without network headers.

```sh
for n in 100 300 1000; do
  bash sim/runtime/run.sh steady --target "$n" --seed 42 \
    --profile fixed --trial-scheduler sparse --parents 2 --relay-underlay 1 \
    --send .05 --warmup-ms 10000 --measure-ms 20000 --observe-ms 5000 \
    --deadline-ms 5000 --messages-csv "/tmp/mesh-steady-$n.csv"
done

# The same generator of messages for a million senders, without the app
bash sim/runtime/run.sh load-audit 1000000 40 .05 42
```

The data are in [steady-app-results.csv](runtime/steady-app-results.csv) and [steady-load-audit.csv](runtime/steady-load-audit.csv). The second file only shows that the generator works for a million senders. Nothing was delivered there.

When you change the size, leave the duration, contacts, message probability and network quality as they are. Test other things, such as many devices failing together, in separate runs.
