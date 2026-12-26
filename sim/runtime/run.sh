#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
sources=(mobile/direct/{Identity,Chat,Net,UdpAddress,Broker,Rendezvous,ContactLink,PeerRelay,Contacts,OverlayPacket,MailStore,TcpLinks,Settings,Mailboxes,Content,MediaFiles,Groups,Channels,ChannelStore}.java sim/runtime/{MeshRuntime,MeshGrowth,MeshTrials,MeshScale,MeshLoad,MeshBenchmark,MeshWan,WanInternet,ConnectivityTracker}.java)
if command -v javac >/dev/null; then
  javac -encoding UTF-8 --release 8 -d "$out" "${sources[@]}"
else
  # Some Java images have the compiler module but no javac launcher or ct.sym.
  java -m jdk.compiler/com.sun.tools.javac.Main -encoding UTF-8 -source 8 -target 8 -Xlint:-options -d "$out" "${sources[@]}"
fi
entry=MeshRuntime
if [[ "${1:-}" == growth ]]; then entry=MeshGrowth; shift; fi
if [[ "${1:-}" == scale ]]; then entry=MeshScale; shift; fi
if [[ "${1:-}" == steady ]]; then entry=MeshGrowth; shift; set -- --population steady "$@"; fi
if [[ "${1:-}" == load-audit ]]; then entry=MeshLoad; shift; fi
if [[ "${1:-}" == benchmark ]]; then entry=MeshBenchmark; shift; fi
if [[ "${1:-}" == wan ]]; then entry=MeshWan; shift; fi
java -ea -cp "$out" "mesh.direct.$entry" "$@"
