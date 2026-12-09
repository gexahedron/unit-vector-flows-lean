"""Bounded-memory presentation of the authenticated continuation audit types.

This is a display helper, not a proof checker. It reads one original JSON
row at a time; it never constructs the complete Expr AST. Bracket positions
use two packed uint32 arrays. All outer binders and their kinds/type heads
are retained. Application views explicitly mark omitted inferred arguments
and depth/budget abbreviation. Exact raw row/type hashes and byte-bound
source audit remain the authority for the complete types.
"""
from array import array
from bisect import bisect_left
import gc
import hashlib
import json
from pathlib import Path
import re
import sys

AUDIT_SHA = "c6787b1de353b365dcff3cf639b14e638f50ed8c708c94319762201af708229a"
PREFIX = "JainFirst.Unconditional.ContinuationSmoothRecovery."
FRAME = "JainFirst.Unconditional.ContinuationBreakingFrames."
EXPECTED = {}
def require(module, namespace, names, kind="theorem"):
    for name in names:
        EXPECTED[namespace + name] = (PREFIX + module, kind)
require("Weak", FRAME, ["FramedSectionAt.zero_isWeakCauchyRiemannOn"])
require("Interior", FRAME, ["FramedSectionAt.zero_smooth_interior"])
require("Boundary", FRAME, ["FramedSectionAt.zero_smooth_closedStrip_fixed",
                           "FramedSectionAt.zero_smooth_closedStrip_moving"])
require("Ends", FRAME, ["FramedSectionAt.full_chord_limits",
                       "FramedSectionAt.full_boundary_of_centre",
                       "NegativeBreakingFrames.full_boundary",
                       "PositiveBreakingFrames.full_boundary"])
require("Compact", PREFIX, ["CompactSmoothRecovery"], "definition")
require("Compact", PREFIX, ["compactSmoothRecovery",
                           "compactSmoothRecovery_of_nondegenerateEnd"])
require("Moving", PREFIX, ["MovingSmoothRecovery"], "definition")
require("Moving", PREFIX, ["movingSmoothRecovery_of_geometry",
                          "selectedMovingSmoothRecovery"])
require("Paper", PREFIX, ["PaperSmoothRecovery"], "definition")
require("Paper", PREFIX, ["paperSmoothRecovery_of_nonnegative",
                         "paperSmoothRecovery", "retainedPaperSmoothRecovery"])
require("Consumer", PREFIX, ["FamilySmoothRecovery.recover_coherent_states",
                            "FamilySmoothRecovery.recover_coherent_states_of_ball"])
require("Interfaces", PREFIX, ["RecoveredMap"], "inductive")
require("Interfaces", PREFIX, ["FamilySmoothRecovery"], "definition")
assert len(EXPECTED) == 22

BACKTICK = chr(96)
NAME_PATTERN = BACKTICK + r"(?:«[^»]*»|[^\s()[\],«])+"
TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|' + NAME_PATTERN + r"|[()[\]]")
ATOM = re.compile(r"[^\s()[\],]+")
STRING = re.compile(r'"(?:\\.|[^"\\])*"')
NAME = re.compile(NAME_PATTERN)

TAILS = {
    "Eq": 2, "And": 2, "Or": 2, "Iff": 2,
    "LE.le": 2, "LT.lt": 2, "Membership.mem": 2,
    "Metric.closedBall": 2, "Metric.ball": 2, "Set.range": 1,
    "ContDiffOn": 3, "ContMDiffOn": 3, "ContMDiff": 2,
    "Filter.Tendsto": 3, "TendstoUniformly": 3,
    PREFIX + "RecoveredMap": 5,
    PREFIX + "FamilySmoothRecovery": 1,
    PREFIX + "CompactSmoothRecovery": 1,
    PREFIX + "MovingSmoothRecovery": 1,
    PREFIX + "PaperSmoothRecovery": 8,
    FRAME + "FramedSectionAt": 10,
    FRAME + "FramedSectionAt.sectionMap": 2,
    FRAME + "FramedSectionAt.tube": 1,
    FRAME + "FramedSectionAt.planes": 1,
    FRAME + "BreakingFrameFamily.frames": 3,
    FRAME + "BreakingFrameFamily.start": 1,
    "JainFirst.NativeInterface.V2.SpatialStripTube.map": 2,
    "JainFirst.NativeInterface.V2.SpatialStripTube.region": 1,
    "JainFirst.NativeInterface.V2.SpatialStripTube.fullBoundedValue": 2,
    "JainFirst.Analysis.StripW1p": 3,
    "JainFirst.Pairwise.NativeCylindricalCommonWeightPicker.OriginalPacketCylindricalWeight": 6,
}

class Reader:
    def __init__(self, source):
        self.source = source
        self.openings = array("I")
        self.closings = array("I")
        stack = array("I")
        for token in TOKEN.finditer(source):
            value = token.group()
            if value in ("(", "["):
                stack.append(len(self.openings))
                self.openings.append(token.start())
                self.closings.append(0)
            elif value in (")", "]"):
                index = stack.pop()
                kind = source[self.openings[index]]
                assert (kind, value) in (("(", ")"), ("[", "]"))
                self.closings[index] = token.start()
        assert not stack

    def close(self, opening):
        index = bisect_left(self.openings, opening)
        assert self.openings[index] == opening
        return self.closings[index]

    def trim(self, span):
        start, end = span
        while start < end and self.source[start].isspace():
            start += 1
        while end > start and self.source[end - 1].isspace():
            end -= 1
        return start, end

    def parts(self, span):
        start, end = self.trim(span)
        while start < end and self.source[start] == "(" and self.close(start) == end - 1:
            start, end = self.trim((start + 1, end - 1))
        output = []
        while start < end:
            if self.source[start].isspace() or self.source[start] == ",":
                start += 1
                continue
            if self.source[start] in "([":
                stop = self.close(start) + 1
            else:
                pattern = STRING if self.source[start] == '"' else NAME if self.source[start] == BACKTICK else ATOM
                match = pattern.match(self.source, start)
                assert match, (start, self.source[start:start + 80])
                stop = match.end()
            output.append((start, stop))
            start = stop
        assert start == end and output
        return output

    def raw(self, span):
        return self.source[slice(*span)]

    def binder_name(self, span, fallback):
        value = self.raw(span)
        return value[1:] if value.startswith(BACKTICK) else fallback

    def application(self, span):
        args = []
        while True:
            parts = self.parts(span)
            if self.raw(parts[0]) != "Lean.Expr.app":
                return span, list(reversed(args))
            assert len(parts) == 3
            args.append(parts[2])
            span = parts[1]

    def head(self, span, context):
        parts = self.parts(span)
        kind = self.raw(parts[0])
        if kind == "Lean.Expr.const":
            value = self.raw(parts[1])
            return value[1:] if value.startswith(BACKTICK) else value
        if kind == "Lean.Expr.bvar":
            index = int(self.raw(parts[1]))
            assert index < len(context), (index, len(context))
            return context[-1 - index]
        return kind.removeprefix("Lean.Expr.")

    def render(self, span, context, depth, budget):
        parts = self.parts(span)
        kind = self.raw(parts[0])
        if kind in ("Lean.Expr.bvar", "Lean.Expr.const"):
            return self.head(span, context)
        if kind == "Lean.Expr.sort":
            level = self.raw(parts[1])
            return "Prop" if level in ("(Lean.Level.zero)", "Lean.Level.zero") else "Type[raw level retained]"
        if budget[0] <= 0 or depth <= 0:
            head, args = self.application(span)
            return self.head(head, context) + "[" + str(len(args)) + " args; abbreviated]"
        budget[0] -= 1
        if kind in ("Lean.Expr.forallE", "Lean.Expr.lam"):
            assert len(parts) == 5
            name = self.binder_name(parts[1], "_binder" + str(len(context)))
            prefix = "forall " if kind.endswith("forallE") else "lambda "
            return prefix + name + " : " + self.render(parts[2], context, depth - 1, budget) + ", " + self.render(parts[3], context + [name], depth - 1, budget)
        if kind == "Lean.Expr.app":
            head, args = self.application(span)
            name = self.head(head, context)
            if "inst" in name.lower() or any(v in name for v in (".toNormed", ".toSeminormed", ".toPseudo")):
                return name + "[" + str(len(args)) + " inferred-structure args; abbreviated]"
            keep = TAILS.get(name, 6)
            selected = args[-keep:]
            marker = "[tail " + str(len(selected)) + "/" + str(len(args)) + "]" if len(args) > len(selected) else ""
            return name + marker + "(" + "; ".join(self.render(a, context, depth - 1, budget) for a in selected) + ")"
        if kind == "Lean.Expr.proj":
            assert len(parts) == 4
            return "projection(" + self.raw(parts[1]) + "; " + self.raw(parts[2]) + "; " + self.render(parts[3], context, depth - 1, budget) + ")"
        if kind == "Lean.Expr.mdata":
            return self.render(parts[-1], context, depth, budget)
        if kind == "Lean.Expr.letE":
            name = self.binder_name(parts[1], "_let" + str(len(context)))
            return "let " + name + " := " + self.render(parts[3], context, depth - 1, budget) + "; " + self.render(parts[4], context + [name], depth - 1, budget)
        if kind == "Lean.Expr.lit":
            return self.raw(parts[1])
        return kind + "[" + str(len(parts) - 1) + " fields; raw retained]"

    def view(self, span, context):
        head, args = self.application(span)
        # All direct argument heads are retained, including arguments omitted
        # from the compact tail view. Bound variables resolve in this context.
        argument_heads = []
        for arg in args:
            h, nested = self.application(arg)
            argument_heads.append({"head": self.head(h, context), "arity": len(nested)})
        return {
            "raw_character_span": list(span),
            "raw_expression_sha256": hashlib.sha256(self.raw(span).encode("utf-8")).hexdigest(),
            "head": self.head(head, context),
            "argument_count": len(args),
            "all_direct_argument_heads": argument_heads,
            "view": self.render(span, context, 8, [800]),
        }

    def summary(self):
        span = (0, len(self.source))
        context = []
        binders = []
        while True:
            parts = self.parts(span)
            if self.raw(parts[0]) != "Lean.Expr.forallE":
                break
            assert len(parts) == 5
            name = self.binder_name(parts[1], "_inst" + str(len(context)))
            kind = self.raw(parts[4]).split(".")[-1]
            binders.append({
                "index": len(context), "name": name,
                "raw_name": self.raw(parts[1]), "binder_kind": kind,
                "type": self.view(parts[2], context),
            })
            context.append(name)
            span = parts[3]
        return binders, self.view(span, context)

def sha_file(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

if len(sys.argv) != 3:
    raise SystemExit("usage: script.py ORIGINAL_AUDIT_LOG OUTPUT_DIRECTORY")
audit = Path(sys.argv[1])
out = Path(sys.argv[2])
out.mkdir(parents=True, exist_ok=True)
assert sha_file(audit) == AUDIT_SHA, "Wrong original source-bound audit"
results = []
seen = set()
all_rows = 0
private_rows = 0
axioms = set()
origin_counts = {}
for line_number, raw_line in enumerate(audit.open("rb"), 1):
    marker = b"CONTINUATION_SMOOTH_RECOVERY_AXIOMS "
    if marker not in raw_line:
        continue
    raw_row = raw_line.split(marker, 1)[1].strip()
    row = json.loads(raw_row)
    all_rows += 1
    private_rows += int(row["private"])
    axioms.update(row["axioms"])
    assert set(row["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    origin_counts[row["module"]] = origin_counts.get(row["module"], 0) + 1
    if not row["required_public"]:
        del raw_row, row
        continue
    name = row["name"]
    assert name in EXPECTED and name not in seen
    assert (row["module"], row["kind"]) == EXPECTED[name]
    assert row["private"] is False
    seen.add(name)
    source = row["required_type"]
    assert isinstance(source, str) and source
    reader = Reader(source)
    binders, conclusion = reader.summary()
    result = {
        "name": name, "module": row["module"], "kind": row["kind"],
        "audit_line": line_number,
        "raw_row_sha256": hashlib.sha256(raw_row).hexdigest(),
        "raw_type_utf8_sha256": hashlib.sha256(source.encode("utf-8")).hexdigest(),
        "raw_type_characters": len(source),
        "axioms": row["axioms"],
        "binder_count": len(binders), "binders": binders, "conclusion": conclusion,
    }
    filename = name + ".type-view.json"
    (out / filename).write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    results.append({"name": name, "file": filename,
                    "file_sha256": sha_file(out / filename),
                    "raw_row_sha256": result["raw_row_sha256"],
                    "raw_type_utf8_sha256": result["raw_type_utf8_sha256"],
                    "binder_count": len(binders)})
    # Compact but complete outer-binder log for remote review.
    print("TYPE_VIEW_BEGIN " + name, flush=True)
    for binder in binders:
        typ = binder["type"]
        print("TYPE_BINDER " + json.dumps({
            "index": binder["index"], "name": binder["name"],
            "kind": binder["binder_kind"], "head": typ["head"],
            "argument_heads": typ["all_direct_argument_heads"],
            "view": typ["view"],
            "raw_expression_sha256": typ["raw_expression_sha256"],
        }, ensure_ascii=False), flush=True)
    print("TYPE_CONCLUSION " + json.dumps(conclusion, ensure_ascii=False), flush=True)
    print("TYPE_VIEW_END " + name, flush=True)
    del raw_row, row, source, reader, binders, conclusion, result, raw_line
    gc.collect()
assert seen == set(EXPECTED)
assert all_rows == 180 and private_rows == 107 and len(origin_counts) == 9
summary = {
    "purpose": "human-readable views of actual compiled types; not a new proof check",
    "original_audit_sha256": AUDIT_SHA,
    "script_sha256": sha_file(Path(__file__)),
    "required_public_heads": len(seen), "all_origin_declarations": all_rows,
    "private_declarations": private_rows, "origins": origin_counts,
    "axioms": sorted(axioms), "views": results,
}
(out / "type-views-index.json").write_text(json.dumps(summary, indent=2) + "\n")
print("TYPE_VIEW_SUMMARY " + json.dumps(summary, separators=(",", ":")), flush=True)
