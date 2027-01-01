# Why stay connected after the sender goes offline?

Alice sends Ben a message while his phone is off. Another device, Kim’s laptop, keeps an encrypted copy. Alice closes her laptop. When Ben comes back online, the two devices that need to communicate are Ben’s phone and Kim’s laptop. Their owners may never have met.

A network that connects only friends could leave the message on Kim’s laptop forever.

## What happens when two networks meet?

Suppose Kim and Ben are now online in separate networks. Two other people, Jo and Lee, introduce their networks to each other.

```text
Kim ─── Jo ··· Lee ─── Ben
           ↑
    temporary contact
```

If Jo and Lee leave after the introduction, Kim and Ben still need a route. In this example they can connect directly. In a larger network the route can pass through other devices. The network has to learn enough during the introduction to find that route without asking Jo or Lee again.

## Why cover every pair?

An application can choose where to store a copy and move it later. If the network keeps every pair of remaining devices within reach, it doesn't need to know who holds which message. The same network can serve applications with different storage policies.

A brief interruption is acceptable. A split that lasts until somebody happens to introduce the networks again is not. That distinction is why the [connectivity requirements](README.md) set a time limit on interruptions.

## What the application still has to do

A route is useful only if a copy survives. The application must keep enough copies, find one when Ben returns and transfer it while links change. Even a route that exists for one instant may disappear before a message can travel its full length.

The [network model](MODEL.md) studies what happens when devices leave. It does not yet cover Ben rejoining. The [prototype’s mailbox design](../sdk/java/MAILBOXES.md) describes how the app stores messages today.
