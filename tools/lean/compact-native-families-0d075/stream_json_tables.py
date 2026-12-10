"""Bounded JSON object-table selection; no external dependencies."""
import json
from pathlib import Path

MAX_ITEM_CHARS = 2 * 1024 * 1024

def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate JSON object key")
        result[key] = value
    return result

class Reader:
    def __init__(self, stream):
        self.stream = stream
        self.buffer = ""
        self.position = 0
        self.eof = False
        self.decoder = json.JSONDecoder(object_pairs_hook=unique)

    def fill(self):
        self.buffer = self.buffer[self.position:]
        self.position = 0
        chunk = self.stream.read(65536)
        if chunk:
            self.buffer += chunk
        else:
            self.eof = True

    def whitespace(self):
        while True:
            while self.position < len(self.buffer) and self.buffer[self.position].isspace():
                self.position += 1
            if self.position < len(self.buffer) or self.eof:
                return
            self.fill()

    def peek(self):
        self.whitespace()
        return self.buffer[self.position] if self.position < len(self.buffer) else ""

    def expect(self, character):
        if self.peek() != character:
            raise ValueError("Unexpected JSON delimiter")
        self.position += 1

    def value(self):
        self.whitespace()
        while True:
            try:
                value, end = self.decoder.raw_decode(self.buffer, self.position)
            except json.JSONDecodeError:
                if self.eof or len(self.buffer) - self.position >= MAX_ITEM_CHARS:
                    raise ValueError("Invalid or oversized JSON table item")
                self.fill()
            else:
                self.position = end
                return value

    def keys(self):
        self.expect("{")
        seen = set()
        if self.peek() == "}":
            self.position += 1
            return
        while True:
            key = self.value()
            if not isinstance(key, str) or key in seen:
                raise ValueError("Invalid or duplicate JSON table key")
            seen.add(key)
            self.expect(":")
            yield key
            delimiter = self.peek()
            if delimiter == "}":
                self.position += 1
                return
            self.expect(",")

    def finish(self):
        if self.peek():
            raise ValueError("Trailing JSON content")

def select_table(path, wanted, transform=lambda value: value):
    selected = {}
    count = 0
    with Path(path).open("r", encoding="utf8") as stream:
        reader = Reader(stream)
        for key in reader.keys():
            value = reader.value()
            count += 1
            if key in wanted:
                selected[key] = transform(value)
        reader.finish()
    return selected, count

def select_nested_tables(path, wanted_by_table):
    result = {}
    counts = {}
    with Path(path).open("r", encoding="utf8") as stream:
        reader = Reader(stream)
        for key in reader.keys():
            if key in wanted_by_table:
                selected = {}
                count = 0
                for subkey in reader.keys():
                    value = reader.value()
                    count += 1
                    if subkey in wanted_by_table[key]:
                        selected[subkey] = value
                result[key] = selected
                counts[key] = count
            elif key in ("accepted_modules", "files"):
                # Visit every entry without retaining the large unrequested table.
                count = 0
                for subkey in reader.keys():
                    reader.value()
                    count += 1
                counts[key] = count
            else:
                result[key] = reader.value()
        reader.finish()
    return result, counts
