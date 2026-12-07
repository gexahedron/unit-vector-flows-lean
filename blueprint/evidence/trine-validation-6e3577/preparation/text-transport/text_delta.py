#!/usr/bin/env python3
"""Transfer exact generated text as a small, source-bound delta.

This changes no files. The receiver must fetch the immutable baseline through
GitHub, verify base_sha256, apply the token-index edits, and verify result_sha256
before publishing. ASCII delimiter tokens avoid Python/JavaScript Unicode-index
differences and keep the blueprint's large inline JSON record reviewable.
"""
from __future__ import annotations

import argparse
import difflib
import hashlib
import json
from pathlib import Path
import re


def sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def tokens(text: str) -> list[str]:
    result = re.split(r"(?<=[,\n{}\[\]])", text)
    # JavaScript suppresses a final zero-width split; Python retains it.
    if len(result) > 1 and result[-1] == "":
        result.pop()
    return result


def delta(before: str, after: str) -> dict:
    left = tokens(before)
    right = tokens(after)
    edits = [[i, j, "".join(right[a:b])]
             for tag, i, j, a, b in difflib.SequenceMatcher(
                 None, left, right, autojunk=True).get_opcodes()
             if tag != "equal"]
    pieces, cursor = [], 0
    for i, j, replacement in edits:
        assert cursor <= i <= j <= len(left)
        pieces.extend(("".join(left[cursor:i]), replacement))
        cursor = j
    pieces.append("".join(left[cursor:]))
    assert "".join(pieces) == after
    return {"schema": "trine-text-delta-v1", "tokenizer": "ascii-json-delimiters-v1",
            "base_sha256": sha256(before), "result_sha256": sha256(after),
            "base_tokens": len(left), "edits": edits}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--repository-path", required=True)
    args = parser.parse_args()
    # Decode bytes directly: newline translation must never alter publication.
    value = delta(args.before.read_bytes().decode("utf-8"),
                  args.after.read_bytes().decode("utf-8"))
    value["path"] = args.repository_path
    print(json.dumps(value, ensure_ascii=False))


if __name__ == "__main__":
    main()
