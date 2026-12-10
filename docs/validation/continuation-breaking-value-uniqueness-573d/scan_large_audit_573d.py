#!/usr/bin/env python3
"""Bounded-memory diagnostic scan of complete or partial audit JSON records.

This is diagnostic transport analysis, not a proof/evidence acceptance gate.
Lengths and hashes refer to JSON-encoded string payload bytes, excluding quotes.
The scanner never constructs a whole large line or decodes a large JSON value.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import tarfile
import zipfile

MARKER = b"CONTINUATION_VALUE_UNIQUENESS_"
SPECIAL = re.compile(rb'["\\]')
BIG_FIELDS = {"type", "type_expr", "body", "body_expr"}
META_FIELDS = {"name", "module", "kind"}


class ObjectStrings:
    def __init__(self):
        self.depth = 0
        self.want_key = True
        self.key = None
        self.quoted = False
        self.escaped = False
        self.role = None
        self.raw_count = 0
        self.small = bytearray()
        self.token_hash = None
        self.meta = {}
        self.fields = {}
        self.closed = False

    def fragment(self, data):
        self.raw_count += len(data)
        if self.token_hash is not None:
            self.token_hash.update(data)
        if len(self.small) < 4096:
            self.small.extend(data[:4096 - len(self.small)])

    def close_string(self):
        if self.role == "key":
            self.key = json.loads(b'"' + bytes(self.small) + b'"')
            self.want_key = False
        elif self.role == "value":
            if self.key in META_FIELDS and self.raw_count <= 4096:
                self.meta[self.key] = json.loads(b'"' + bytes(self.small) + b'"')
            if self.key in BIG_FIELDS:
                self.fields[self.key] = {
                    "json_payload_bytes": self.raw_count,
                    "json_payload_sha256": self.token_hash.hexdigest(),
                }
        self.quoted = False
        self.escaped = False

    def feed(self, data):
        pos = 0
        while pos < len(data):
            if self.quoted:
                if self.escaped:
                    self.fragment(data[pos:pos + 1])
                    self.escaped = False
                    pos += 1
                    continue
                match = SPECIAL.search(data, pos)
                if match is None:
                    self.fragment(data[pos:])
                    return
                stop = match.start()
                self.fragment(data[pos:stop])
                if data[stop] == 92:
                    self.fragment(data[stop:stop + 1])
                    self.escaped = True
                else:
                    self.close_string()
                pos = stop + 1
                continue
            char = data[pos]
            pos += 1
            if char == 34:
                self.quoted = True
                self.raw_count = 0
                self.small = bytearray()
                self.role = ("key" if self.depth == 1 and self.want_key else
                             "value" if self.depth == 1 else "nested")
                self.token_hash = (hashlib.sha256() if self.role == "value"
                                   and self.key in BIG_FIELDS else None)
            elif char in (123, 91):
                self.depth += 1
            elif char in (125, 93):
                self.depth -= 1
                if self.depth == 0:
                    self.closed = True
            elif char == 44 and self.depth == 1:
                self.want_key = True


class LogScan:
    def __init__(self):
        self.rows = []
        self.other_tail = []
        self.bytes = 0
        self.sha = hashlib.sha256()
        self.tail = b""
        self.lines = 0
        self.reset_line()

    def reset_line(self):
        self.head = bytearray()
        self.line_bytes = 0
        self.parser = None
        self.marker = None
        self.examined = 0

    def segment(self, piece):
        self.line_bytes += len(piece)
        if self.parser is not None:
            self.parser.feed(piece)
            return
        old = len(self.head)
        self.head.extend(piece[:max(0, 16384 - old)])
        where = self.head.find(MARKER)
        if where < 0:
            return
        brace = self.head.find(b"{", where)
        if brace < 0:
            return
        self.marker = bytes(self.head[where:brace]).strip().decode("ascii")
        self.parser = ObjectStrings()
        # All buffered bytes occur at the start of the current logical line.
        self.parser.feed(bytes(self.head[brace:]))
        consumed_piece = len(self.head) - old
        if consumed_piece < len(piece):
            self.parser.feed(piece[consumed_piece:])

    def end_line(self, terminated=True):
        self.lines += 1
        if self.parser is not None:
            self.rows.append({"line": self.lines, "marker": self.marker,
                              "line_bytes": self.line_bytes,
                              "complete": terminated and self.parser.closed
                                  and not self.parser.quoted,
                              **self.parser.meta, "fields": self.parser.fields})
        else:
            self.other_tail.append(bytes(self.head).decode("utf-8", errors="replace"))
            self.other_tail = self.other_tail[-30:]
        self.reset_line()

    def read(self, stream, chunk_size=1024 * 1024):
        while chunk := stream.read(chunk_size):
            self.bytes += len(chunk)
            self.sha.update(chunk)
            self.tail = (self.tail + chunk)[-32768:]
            pieces = chunk.split(b"\n")
            for piece in pieces[:-1]:
                self.segment(piece)
                self.end_line()
            self.segment(pieces[-1])
        if self.line_bytes:
            self.end_line(terminated=False)
        return {"acceptance": "none; bounded diagnostic scan only",
                "log_bytes": self.bytes, "log_sha256": self.sha.hexdigest(),
                "lines": self.lines, "rows": self.rows,
                "non_audit_tail": self.other_tail,
                "tail_utf8": self.tail.decode("utf-8", errors="replace")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    results = {}
    with zipfile.ZipFile(args.archive) as outer:
        infos = outer.infolist()
        nested = [i for i in infos if i.filename.endswith("evidence.tar.gz")]
        if nested:
            assert len(nested) == 1
            with outer.open(nested[0]) as inner:
                with tarfile.open(fileobj=inner, mode="r|gz") as archive:
                    for member in archive:
                        if member.isfile() and member.name.endswith(".log"):
                            with archive.extractfile(member) as stream:
                                results[member.name] = LogScan().read(stream)
        else:
            for info in infos:
                if not info.is_dir() and info.filename.endswith(".log"):
                    with outer.open(info) as stream:
                        results[info.filename] = LogScan().read(stream)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")
    for name, result in results.items():
        print(json.dumps({"log": name, "bytes": result["log_bytes"],
                          "rows": len(result["rows"]), "last_rows": result["rows"][-4:],
                          "non_audit_tail": result["non_audit_tail"][-8:]}))


if __name__ == "__main__":
    main()
