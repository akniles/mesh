#!/usr/bin/env python3
"""Receive consented Mesh field-test diagnostics over HTTPS or behind a local HTTPS reverse proxy."""
import argparse
import hmac
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from contextlib import closing
import json
import os
import re
import sqlite3
import ssl
import threading
import time
from datetime import datetime, timezone

import report

DAY_MS = 86_400_000
PURGE_EVERY_S = 60
UNRECOGNIZED = "UNRECOGNIZED"  # stored instead of an event that is not in the list below
# Only these are stored, so a client cannot send us a text or an address by mistake.
TOKEN = re.compile(r"[A-Za-z0-9_-]{24,128}")
UUID = re.compile(r"[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}")
EVENT = re.compile(
    r"DIAGNOSTICS_ENABLED|FOREGROUND|BACKGROUND|STOP|UDP_OPEN|LAN_BIND_ERROR"
    r"|RELAY_INTRO|RELAY_HINT_ERROR|RELAY_STORED|RELAY_RELEASED|RELAY_COPY [12]"
    r"|PROFILE_WRITE_ERROR|READ_MARK_ERROR|ADDRESS_CHANGED v[46]"
    r"|START contacts=[0-9]+ unreadable=[0-9]+(?: pairs=[0-9]+)?|VERSION [0-9a-z.]{1,20}|INTERNET=(?:true|false)"
    r"|NETWORK (?:OFFLINE|WIFI|CELL|OTHER)|BROKER (?:unneeded|[0-9]+ [a-zA-Z0-9_]{1,60})|RETRY [a-zA-Z0-9_]{1,60}"
    r"|PAIR p[0-9]+ [A-Za-z0-9_-]{11} sent=[0-9]+ received=[0-9]+|PAIR_ERROR"
    r"|DEVICE [A-Za-z0-9 ._-]{1,80}|OPERATOR [0-9]{5,6}|RIGHTS background=(?:true|false) notifications=(?:true|false)|KEYS (?:hardware=(?:true|false)|dpapi|unprotected|unknown)"
    r"|BROKER_HELLO p[0-9]+(?: invite)?"
    r"|ADD p[0-9]+(?: hidden| request)?|INVITE_CREATED|INVITE_USED|REQUEST_DROPPED|REQUESTS_REJECTED|(?:ACCEPT|BLOCK|UNBLOCK|KEYS_REFUSED|SESSION_RESTART|HISTORY_MISSING) p[0-9]+"
    r"|UNREADABLE p[0-9]+ #[0-9]+|LINK_REPLACED|START_KEY_RENEWED|SESSION_WRITE_ERROR|QUEUE p[0-9]+ #[0-9]+(?: part)?"
    r"|(?:RX|ACK) p[0-9]+ #[0-9]+ (?:LAN|UDP|MAILBOX|RELAY|BROKER)(?: part)?"
    r"|PATH p[0-9]+ (?:NO_NETWORK|SEARCHING|SEARCHING_LOCALLY|MAILBOX|DIRECT)"
    r"|(?:MAILBOX|GROUP|CHANNEL|MEDIA)_[A-Z_]{1,30}(?: [pv#]?[0-9]+){0,3}(?: [a-zA-Z0-9]{1,60}Exception)?"
    r"|SETTINGS_ERROR [ -~]{1,200}"
)


def connect(path):
    db = sqlite3.connect(path)
    db.execute("""CREATE TABLE IF NOT EXISTS events (
        received INTEGER NOT NULL, device TEXT NOT NULL, id INTEGER NOT NULL, wall INTEGER NOT NULL,
        mono INTEGER NOT NULL, session TEXT NOT NULL, event TEXT NOT NULL, PRIMARY KEY (device,id)
    )""")
    db.execute("CREATE INDEX IF NOT EXISTS by_receipt ON events(received)")
    return db


def ingest(db, body):
    if not isinstance(body, dict) or set(body) != {"device", "events"}:
        raise ValueError()
    device, events = body["device"], body["events"]
    if not isinstance(device, str) or not UUID.fullmatch(device) or not isinstance(events, list) or not 1 <= len(events) <= 100:
        raise ValueError()
    now = time.time_ns() // 1_000_000
    rows = []
    for row in events:
        if not isinstance(row, dict) or set(row) != {"id", "wall", "mono", "session", "event"}:
            raise ValueError()
        i, wall, mono, session, event = (row[k] for k in ("id", "wall", "mono", "session", "event"))
        if any(type(n) is not int or not 0 <= n < 2**53 for n in (i, wall, mono)):
            raise ValueError()
        if i == 0 or not isinstance(session, str) or not UUID.fullmatch(session):
            raise ValueError()
        if not isinstance(event, str):
            raise ValueError()
        if not EVENT.fullmatch(event):
            event = UNRECOGNIZED  # refusing it would stop everything this device sends later
        rows.append((now, device, i, wall, mono, session, event))
    with db:
        db.executemany("INSERT OR IGNORE INTO events VALUES (?,?,?,?,?,?,?)", rows)


def purge(db, keep_days, max_rows):
    with db:
        db.execute("DELETE FROM events WHERE received < ?", (time.time_ns() // 1_000_000 - keep_days * DAY_MS,))
        db.execute("""DELETE FROM events WHERE rowid IN
          (SELECT rowid FROM events ORDER BY received DESC,rowid DESC LIMIT -1 OFFSET ?)""", (max_rows,))


class Collector(ThreadingHTTPServer):
    slots = threading.BoundedSemaphore(16)
    tls = None

    def process_request(self, sock, addr):
        if not self.slots.acquire(blocking=False):
            self.shutdown_request(sock)
            return
        try:
            super().process_request(sock, addr)
        except Exception:
            self.slots.release()
            raise

    def process_request_thread(self, sock, addr):
        try:
            super().process_request_thread(sock, addr)
        finally:
            self.slots.release()

    def service_actions(self):
        if time.monotonic() >= getattr(self, "purge_at", 0):
            purge(self.db, self.keep_days, self.max_rows)
            self.purge_at = time.monotonic() + PURGE_EVERY_S

    def get_request(self):
        sock, addr = super().get_request()
        sock.settimeout(4)
        if self.tls:
            try:
                sock = self.tls.wrap_socket(sock, server_side=True, do_handshake_on_connect=False)
            except Exception:
                sock.close()
                raise
        return sock, addr

    def handle_error(self, request, client_address):
        # Avoid printing network addresses or request parameters in exception logs.
        print("Collector request error", flush=True)


class Handler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        pass

    def reply(self, status):
        self.send_response(status)
        self.send_header("Content-Length", "0")
        self.send_header("Cache-Control", "no-store")
        self.end_headers()

    def do_GET(self):
        self.reply(204 if self.path == "/mesh/health" else 404)

    def do_POST(self):
        if self.path != "/mesh/logs":
            return self.reply(404)
        supplied = self.headers.get("Authorization", "").encode("latin-1")
        if not hmac.compare_digest(supplied, self.server.authorization):
            return self.reply(401)
        if self.headers.get_content_type() != "application/json":
            return self.reply(415)
        try:
            n = int(self.headers.get("Content-Length", "0"))
        except ValueError:
            return self.reply(400)
        if not 1 <= n <= 32768:
            return self.reply(413)
        try:
            body = self.rfile.read(n)
            if len(body) != n:
                return self.reply(400)
            with closing(sqlite3.connect(self.server.db_path)) as db:
                ingest(db, json.loads(body))
        except (ValueError, RecursionError):
            return self.reply(400)
        except sqlite3.Error:
            return self.reply(503)
        self.reply(204)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("command", choices=["serve", "tail", "report"])
    p.add_argument("--bind", default="127.0.0.1")
    p.add_argument("--cert")
    p.add_argument("--key")
    p.add_argument("--db", default="field-logs.sqlite3")
    p.add_argument("--port", type=int, default=8766)
    p.add_argument("--device", default="", help="tail: only this device; the first characters of its id are enough")
    p.add_argument("--keep-days", type=int, default=30, help="serve: events older than this are deleted")
    p.add_argument("--max-rows", type=int, default=2_000_000, help="serve: the oldest events above this number are deleted")
    p.add_argument("--messages", type=int, default=100, help="report: a pair counts if so many messages arrived each way")
    p.add_argument("--pairs", type=int, default=28, help="report: how many such pairs are enough")
    p.add_argument("--grace-minutes", type=int, default=15,
                   help="report: an item is lost if both devices were heard from this long after it was sent")
    args = p.parse_args()
    if args.command != "serve" and not os.path.isfile(args.db):
        p.error(f"No database {args.db}")
    os.umask(0o077)
    with closing(connect(args.db)) as db:
        if args.command == "tail":
            rows = db.execute("""SELECT received,device,id,wall,mono,session,event FROM events
                WHERE substr(device,1,length(?)) = ? ORDER BY received DESC,rowid DESC LIMIT 300""",
                              (args.device, args.device)).fetchall()
            for receipt, device, i, wall, mono, session, event in reversed(rows):
                at = datetime.fromtimestamp(wall / 1000, timezone.utc).isoformat(timespec="milliseconds")
                print(f"{at} [{device[:8]}] #{i} session={session[:8]} uptime={mono}ms uploaded={receipt} {event}")
            return
        if args.command == "report":
            rows = db.execute("SELECT device,id,received,wall,event FROM events ORDER BY device,id")
            text, result = report.report(rows, report.Limits(args.messages, args.pairs, args.grace_minutes * report.MINUTE_MS))
            print(text)
            raise SystemExit(report.EXIT_CODES[result])
        token = os.environ.get("MESH_FIELD_CODE", "")
        if not TOKEN.fullmatch(token):
            p.error("Set MESH_FIELD_CODE to 24–128 URL-safe characters")
        if bool(args.cert) != bool(args.key) or (not args.cert and args.bind != "127.0.0.1"):
            p.error("Public listeners must provide both --cert and --key")
        with Collector((args.bind, args.port), Handler) as server:
            if args.cert:
                server.tls = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
                server.tls.minimum_version = ssl.TLSVersion.TLSv1_2
                server.tls.load_cert_chain(args.cert, args.key)
            server.authorization = ("Bearer " + token).encode("ascii")
            server.db = db
            server.keep_days, server.max_rows = args.keep_days, args.max_rows
            server.db_path = args.db
            print(f"Mesh collector listening on {args.bind}:{args.port}", flush=True)
            server.serve_forever()


if __name__ == "__main__":
    main()
