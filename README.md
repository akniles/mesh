# Mesh

What if we stop paying the hosting bill? Friends should still be able to talk.

Mesh is a proposal for a text messenger whose users can volunteer a little storage and bandwidth for each other. This repository contains the landing page and the plan for our first test. We work in public, not for profit. The separate [field prototype](mobile/) is a local Wi-Fi group chat with no encryption or authentication. Use dummy data only. [How it works](https://akniles.github.io/mesh/how.html) illustrates delivery with fictional messages. [Photo credits](PHOTOS.md).

## First experiment: the missing overlap

Alice sends while Bob is offline. A volunteer device accepts a sealed envelope with a size cap and expiry. Alice disconnects. Bob comes online later and requests the envelope. Measure the cases where delivery **fails**, including no reachable peer, sleep, churn, partitions, expired envelopes and full queues. Relays are untrusted; even if content stays secret, timing and network metadata can leak.

Compare sender-only retries against 1, 3 and 5 copies under the same device traces. Count the fraction of all sends delivered within 60 seconds of the recipient's first reconnect, p95 delay, bytes per successful delivery and peak storage by device. Report never-reconnecting recipients separately. Include correlated outages. Turn off all project-controlled services, including discovery, during the test. Report cold start separately from existing contacts. No reliability figure is a result yet.

## Contribute

What resource budget would you volunteer on your own phone? Would charging-only uploads change that? Start by contributing a reproducible synthetic availability trace or a counterexample. Do not share real contacts, messages or device logs.

Related work: [LXMF](https://github.com/markqvist/LXMF), [bitchat](https://github.com/permissionlesstech/bitchat), [Briar](https://briarproject.org/).

## Preview

Run `python3 build.py` from a clean checkout of main. Open `dist/index.html` directly or serve it with `python3 -m http.server 8000 --bind 127.0.0.1 --directory dist`. The standalone HTML embeds the public Git history so both download links work even offline. Only commit public files. Clone a downloaded bundle with `git clone mesh.bundle mesh`. No third-party scripts or analytics. `test.py` uses Python Playwright and an existing local Chrome CDP endpoint on port 9222; pass an optional preview URL.
