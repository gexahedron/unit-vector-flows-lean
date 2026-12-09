#!/usr/bin/env python3
"""Independent, fail-closed review of the autonomous continuation weights evidence.

This program never compiles a proof, changes a blueprint status, or trusts a
producer's acceptance summary. It reads the unchanged common checker's raw
receipts, hashes actual bytes, and parses the exhaustive audit log. Its only
Lean calls are --version, --deps and --src-deps on a hash-authenticated binary.

Use --preflight before an actual final eight-root run exists. Full local review
requires the private final run and its retained provenance. Hosted checkpoints
can be authenticated separately with --checkpoint; reviewing a hosted strict
run still requires its imported artifacts to be available (a missing artifact
is a rejection, never an exception). Large JSON inventories are streamed into
a temporary SQLite database rather than held in several Python dictionaries.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import sqlite3
import subprocess
import sys
import tarfile
import tempfile
import time

PROOF_HEAD = "64249185c6924e54ab153103e1688ec4a5a0ea0d"
PROOF_TREE = "7d1726b6d7281e35fbdc07643c663a1911e01eef"
BASE = "c952a73b297e3bfbe27fb8a72f28eb74abba758b"
ACTION = "cylindrical-comparison--autonomous-continuation-weights"
OLD = "JainFirst.Unconditional.CylindricalAutonomousContinuationWeights."
NEW = "JainFirst.Unconditional.AutonomousContinuationWeights."
ROOTS = [OLD + x for x in ("UpperTransport", "View", "Class", "Evaluation", "Retained")]
ROOTS += [NEW + "Matrix", NEW + "Consumer"]
AUDIT = NEW + "Audit"
OWNED = ROOTS + [AUDIT]
PARTS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
STD3 = {"propext", "Classical.choice", "Quot.sound"}
COMPILER_HASH = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
COMPILER_VERSION = "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)"
CI_HASH = "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be"
GATE_HASH = "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e"
AUDIT_HASH = "1d1560326ea8f9681db37a578577f75a1f37a315f8f7428b68713466514ca4e1"
PRIVATE_HELPER_HASH = "65492cb2e401b8299ee347a72a34e418e0cb14cdf636d7d91851d6331025910c"
EVIDENCE = "blueprint/evidence/autonomous-continuation-weights-6c82/"
MANIFEST = "ci/lean/contributions/autonomous-continuation-weights-6c82.json"
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
KINDS = {
    ROOTS[0]: [("retagUpperChord", "definition"), ("retagUpperChord_val", "theorem"),
               ("retagUpperStrip", "definition"), ("retagUpperStrip_map", "theorem")],
    ROOTS[1]: [("autonomousCoefficientView", "definition"), ("autonomousCoefficientView_map", "theorem"),
               ("autonomousCoefficientView_readback", "theorem")],
    ROOTS[2]: [("autonomousCoefficientClass_eq_movingClassMap", "theorem")],
    ROOTS[3]: [("installedClassWeight", "definition"), ("installedContinuationWeight", "definition"),
               ("autonomousContinuationWeight_eq_movingWeight", "theorem")],
    ROOTS[4]: [("retained_outgoing_autonomous_continuation_weight", "theorem"),
               ("retained_incoming_autonomous_continuation_weight", "theorem")],
    ROOTS[5]: [("native_continuation_weight_eq_retainedMovingWeight", "theorem"),
               ("nativeContinuationModuliWeight", "definition"),
               ("nativeContinuationModuliWeight_mk", "theorem"),
               ("nativeContinuationModuliWeight_eq_retainedMovingWeight", "theorem"),
               ("retained_outgoing_weight_eq", "theorem"), ("retained_incoming_weight_eq", "theorem")],
    ROOTS[6]: [("original_retained_outgoing_weight", "theorem"),
               ("original_retained_incoming_weight", "theorem")],
}
HEADS = {}
for _origin, _heads in KINDS.items():
    _namespace = OLD if _origin.startswith(OLD) else NEW
    if _origin == ROOTS[6]:
        _namespace += "Consumer."
    for _head, _kind in _heads:
        HEADS[_namespace + _head] = (_origin, _kind)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def distinct_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def read(path):
    with Path(path).open() as f:
        return json.load(f, object_pairs_hook=distinct_object)


class JSONStream:
    """Small standard-library streaming reader; one map value held at a time."""
    def __init__(self, file):
        self.file, self.buf, self.at, self.eof = file, "", 0, False
        self.decoder = json.JSONDecoder(object_pairs_hook=distinct_object)

    def more(self):
        self.buf = self.buf[self.at:]
        self.at = 0
        block = self.file.read(65536)
        self.buf += block
        self.eof = not block

    def peek(self):
        while True:
            while self.at < len(self.buf) and self.buf[self.at].isspace():
                self.at += 1
            if self.at < len(self.buf):
                return self.buf[self.at]
            if self.eof:
                return ""
            self.more()

    def take(self, token):
        require(self.peek() == token, "Malformed streamed JSON: expected " + token)
        self.at += 1

    def value(self):
        self.peek()
        while True:
            try:
                value, end = self.decoder.raw_decode(self.buf, self.at)
                if end == len(self.buf) and not self.eof:
                    self.more()
                    continue
                self.at = end
                return value
            except json.JSONDecodeError:
                if self.eof:
                    raise
                self.more()

    def skip(self):
        char = self.peek()
        if char == "{":
            self.take("{")
            if self.peek() != "}":
                while True:
                    self.value()
                    self.take(":")
                    self.skip()
                    if self.peek() != ",":
                        break
                    self.take(",")
            self.take("}")
        elif char == "[":
            self.take("[")
            if self.peek() != "]":
                while True:
                    self.skip()
                    if self.peek() != ",":
                        break
                    self.take(",")
            self.take("]")
        else:
            self.value()

    def pairs(self):
        self.take("{")
        if self.peek() != "}":
            while True:
                key = self.value()
                require(isinstance(key, str), "Non-string object key")
                self.take(":")
                yield key, self.value()
                if self.peek() != ",":
                    break
                self.take(",")
        self.take("}")


def stream_map(path, member=None):
    with Path(path).open() as f:
        parser = JSONStream(f)
        if member is None:
            yield from parser.pairs()
        else:
            parser.take("{")
            found = False
            keys = set()
            while parser.peek() != "}":
                key = parser.value()
                require(key not in keys, "Duplicate outer JSON key: " + key)
                keys.add(key)
                parser.take(":")
                if key == member:
                    require(not found, "Repeated inventory member")
                    found = True
                    yield from parser.pairs()
                else:
                    parser.skip()
                if parser.peek() != ",":
                    break
                parser.take(",")
            parser.take("}")
            require(found, "Missing inventory member: " + member)
        require(parser.peek() == "", "Trailing bytes after JSON document")


def source_name(module):
    return module.replace(".", "/") + ".lean"


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo)


def find_node(value):
    found = []
    def walk(v):
        if isinstance(v, dict):
            if v.get("id") == ACTION:
                found.append(v)
            else:
                for child in v.values():
                    walk(child)
        elif isinstance(v, list):
            for child in v:
                walk(child)
    walk(value)
    require(len(found) == 1, "Original action is missing or duplicated")
    return found[0]


def source_review(repo, checked_commit, integration_metadata=None):
    require(git(repo, "rev-parse", PROOF_HEAD + "^{tree}").decode().strip() == PROOF_TREE,
            "Designated proof-head tree changed")
    if checked_commit != PROOF_HEAD:
        require(integration_metadata is not None, "Integration source needs primary commit metadata")
        metadata = read(integration_metadata)
        parents = git(repo, "show", "-s", "--format=%P", checked_commit).decode().split()
        require(metadata["sha"] == checked_commit and len(parents) == 2 and PROOF_HEAD in parents
                and [p["sha"] for p in metadata["parents"]] == parents,
                "Checked source is not the authenticated two-parent integration of the proof head")
    specification = read(repo / MANIFEST)
    require(specification == {"action": ACTION, "roots": ROOTS, "audits": [AUDIT]},
            "Contribution action/root order/audit inventory changed")
    names = [source_name(m) for m in OWNED]
    names += [*CONFIGS, MANIFEST, "tools/lean/ci.py", "tools/lean/lean_gate.py"]
    hashes = {}
    for name in names:
        original = git(repo, "show", PROOF_HEAD + ":" + name)
        checked = git(repo, "show", checked_commit + ":" + name)
        require(original == checked == (repo / name).read_bytes(), "Source/config drift: " + name)
        hashes[name] = sha_bytes(original)
    require(hashes["tools/lean/ci.py"] == CI_HASH and hashes["tools/lean/lean_gate.py"] == GATE_HASH,
            "Common checker or admission gate differs from independent review")
    require(hashes[source_name(AUDIT)] == AUDIT_HASH, "Exhaustive audit source changed")
    provenance = read(repo / (EVIDENCE + "source-provenance.json"))
    require(provenance["base_commit"] == BASE and provenance["original_action"] == ACTION,
            "Adopted-source provenance base/action mismatch")
    require(set(provenance["preexisting_sources"]) == {source_name(m) for m in ROOTS[:5]},
            "Five preserved source inventory changed")
    for module in ROOTS[:5]:
        name = source_name(module)
        original = git(repo, "show", BASE + ":" + name)
        row = provenance["preexisting_sources"][name]
        require(sha_bytes(original) == hashes[name] == row["sha256"], "Adopted source bytes changed: " + name)
        require(git(repo, "rev-parse", BASE + ":" + name).decode().strip() == row["git_blob"],
                "Adopted git blob mismatch: " + name)
    captured = read(repo / (EVIDENCE + "original-action.json"))
    base_action = find_node(json.loads(git(repo, "show", BASE + ":blueprint/milestones.json")))
    checked_action = find_node(json.loads(git(repo, "show", checked_commit + ":blueprint/milestones.json")))
    require(captured == base_action == checked_action, "Original checked action has been rewritten")
    current = find_node(read(repo / "blueprint/milestones.json"))
    for key in ("id", "title", "statement", "assumptions", "needs", "paper", "paperLabel"):
        require(current[key] == captured[key], "Current original-action contract changed: " + key)
    return {"proof_head": PROOF_HEAD, "proof_tree": PROOF_TREE,
            "checked_commit": checked_commit,
            "checked_tree": git(repo, "rev-parse", checked_commit + "^{tree}").decode().strip(),
            "current_head": git(repo, "rev-parse", "HEAD").decode().strip(),
            "current_tree": git(repo, "rev-parse", "HEAD^{tree}").decode().strip(),
            "manifest_order": OWNED, "source_sha256": hashes,
            "original_action_unchanged": True, "five_adopted_sources_byte_identical": True}


def audit_review(path):
    rows, origins, summaries = {}, {}, []
    origin_order = []
    for line in Path(path).read_text().splitlines():
        marker = next((x for x in ("AUTONOMOUS_WEIGHTS_AXIOMS ", "AUTONOMOUS_WEIGHTS_ORIGIN ",
                                   "AUTONOMOUS_WEIGHTS_SUMMARY ") if x in line), None)
        if marker is None:
            require(not re.search(r"\b(error|warning):|sorryAx", line), "Audit compiler diagnostic: " + line[:200])
            continue
        data = json.loads(line.split(marker, 1)[1], object_pairs_hook=distinct_object)
        if marker.endswith("AXIOMS "):
            name, owner = data["name"], data["module"]
            require(name not in rows and owner in ROOTS, "Duplicate or foreign audit declaration: " + name)
            require(isinstance(data["private"], bool) and isinstance(data["required_public"], bool), "Bad audit boolean")
            require(data["private"] == name.startswith("_private."), "Private-declaration flag mismatch")
            require(isinstance(data["axioms"], list) and set(data["axioms"]) <= STD3,
                    "Nonstandard recursive axiom in " + name)
            require(data["kind"] in ("definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"),
                    "Unexpected originating declaration kind in " + name)
            required = name in HEADS
            require(data["required_public"] == required, "Public-head inventory differs: " + name)
            if required:
                require((owner, data["kind"]) == HEADS[name] and not data["private"], "Wrong public origin/kind: " + name)
                typ = data["required_type"]
                require(isinstance(typ, str) and typ and "sorryAx" not in typ and "…" not in typ,
                        "Missing or abbreviated elaborated type: " + name)
            else:
                require(data["required_type"] is None, "Unexpected unreviewed type field")
            rows[name] = data
        elif marker.endswith("ORIGIN "):
            owner = data["module"]
            require(owner in ROOTS and owner not in origins, "Duplicate/foreign origin summary")
            origins[owner] = data
            origin_order.append(owner)
        else:
            summaries.append(data)
    require(origin_order == ROOTS and len(summaries) == 1, "Incomplete seven-origin audit boundaries")
    require({n for n in rows if n in HEADS} == set(HEADS) and len(HEADS) == 21, "Missing required public head")
    for owner in ROOTS:
        actual = [r for r in rows.values() if r["module"] == owner]
        require(actual and origins[owner] == {"module": owner, "declarations": len(actual),
                "private": sum(r["private"] for r in actual), "required_public": len(KINDS[owner])},
                "Origin summary does not match raw declaration rows: " + owner)
    require(any(r["private"] and r["module"] == ROOTS[2] for r in rows.values()),
            "Class origin omitted its actual private cast helper")
    axioms = set().union(*(set(r["axioms"]) for r in rows.values()))
    summary = {"origins": 7, "declarations": len(rows), "private": sum(r["private"] for r in rows.values()),
               "required_public": 21, "distinct_axioms": sorted(axioms)}
    raw_summary = summaries[0]
    require({k: v for k, v in raw_summary.items() if k != "distinct_axioms"}
            == {k: v for k, v in summary.items() if k != "distinct_axioms"}
            and len(raw_summary["distinct_axioms"]) == len(axioms)
            and set(raw_summary["distinct_axioms"]) == axioms,
            "Exhaustive audit summary differs from raw rows")
    return {**summary, "origins_detail": list(origins.values()),
            "complete_public_type_sha256": {n: sha_bytes(rows[n]["required_type"].encode()) for n in HEADS},
            "all_actual_origin_private_and_generated_declarations_checked": True}


class Review:
    def __init__(self, args, db):
        self.args, self.db = args, db
        db.executescript("""PRAGMA cache_size=-8192;
          CREATE TABLE before(path TEXT PRIMARY KEY, digest TEXT NOT NULL);
          CREATE TABLE after(path TEXT PRIMARY KEY, digest TEXT NOT NULL);
          CREATE TABLE catalog(module TEXT PRIMARY KEY, data TEXT NOT NULL);
          CREATE TABLE external(module TEXT PRIMARY KEY, data TEXT NOT NULL);
          CREATE TABLE historical(path TEXT PRIMARY KEY, digest TEXT NOT NULL);
          CREATE TABLE memo(path TEXT PRIMARY KEY, size INTEGER, mtime INTEGER, ctime INTEGER, digest TEXT);
        """)
        self.config = {n: digest(args.repo / n) for n in CONFIGS}
        self.verified_receipts = set()
        self.toplevels = {"JainFirst"}

    def hashed(self, path):
        path = Path(path).resolve(strict=True)
        st = path.stat()
        key = (str(path), st.st_size, st.st_mtime_ns, st.st_ctime_ns)
        found = self.db.execute("SELECT digest FROM memo WHERE path=? AND size=? AND mtime=? AND ctime=?", key).fetchone()
        if found:
            return found[0]
        value = digest(path)
        require(path.stat() == st, "File changed during independent hashing: " + str(path))
        self.db.execute("INSERT OR REPLACE INTO memo VALUES(?,?,?,?,?)", (*key, value))
        return value

    def inventory(self, path, table, member="files_sha256"):
        count = 0
        for name, value in stream_map(path, member):
            require(isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value), "Invalid inventory digest")
            self.db.execute(f"INSERT INTO {table} VALUES(?,?)", (name, value))
            if table == "before":
                require(self.hashed(name) == value, "Actual input bytes differ: " + name)
            else:
                require(self.db.execute("SELECT digest FROM before WHERE path=?", (name,)).fetchone() == (value,),
                        "Before/after input inventory changed: " + name)
            count += 1
        self.db.commit()
        require(count > 0, "Empty input inventory")
        return count

    def anchor(self, local, entry):
        # This accepted predecessor index is a git object of the proof head;
        # the extracted metadata is accepted only at its recorded content hash.
        index_name = "blueprint/evidence/collared-class-c70e/build-certificate/index.json"
        index = json.loads(git(self.args.repo, "show", PROOF_HEAD + ":" + index_name))
        expected = index["entries"][entry]
        require(self.hashed(local) == expected["sha256"] and Path(local).stat().st_size == expected["bytes"],
                "Accepted predecessor provenance bytes differ: " + entry)
        return expected["sha256"]

    def provenance(self):
        args, state = self.args, self.args.state
        require(self.hashed(args.compiler) == COMPILER_HASH, "Compiler executable is not the official reviewed binary")
        version = subprocess.check_output([str(args.compiler), "--version"], text=True).strip()
        require(version == COMPILER_VERSION, "Compiler version changed")
        auth = args.legacy / "runtime-authentication.json"
        self.anchor(auth, "provenance/runtime-authentication.json")
        runtime = args.compiler.parent.parent
        for rel, row in stream_map(auth, "files"):
            if row["kind"] == "file":
                path = runtime / rel
                if not path.exists() and rel.endswith(".a"):
                    continue  # Unused native link archives; no proof compilation in this reviewer.
                require(self.hashed(path) == row["sha256"], "Official runtime byte mismatch: " + rel)
            elif row["kind"] == "symlink":
                path = runtime / rel
                require(path.is_symlink() and os.readlink(path) == row["target"]
                        and self.hashed(path) == row["sha256"], "Official runtime symlink mismatch: " + rel)
            else:
                raise ValueError("Unknown official runtime entry kind: " + rel)
        external = args.legacy / "area-certificate-metadata/provenance/external-artifacts.json"
        external_hash = self.anchor(external, "provenance/external-artifacts.json")
        for module, data in stream_map(external):
            self.db.execute("INSERT INTO external VALUES(?,?)", (module, json.dumps(data)))
        historical = args.legacy / "endpoint-inventory.json"
        historical_hash = self.anchor(historical, "provenance/endpoint-inventory.json")
        for path, data in stream_map(historical, "files"):
            self.db.execute("INSERT INTO historical VALUES(?,?)", (path, data["sha256"]))
        qualification = read(state / "qualified.json")
        for key, name in (("expected_inventory_sha256", "expected-inputs.json"),
                          ("selected_catalog_sha256", "selected-modules.json"),
                          ("qualification_sha256", "qualification.json")):
            require(self.hashed(state / name) == qualification[key], "Qualification inventory changed: " + name)
        count_before = self.inventory(args.run / "inputs-before.json", "before")
        count_after = self.inventory(args.run / "inputs-after.json", "after")
        require(count_before == count_after, "Before/after inventory cardinality differs")
        for name, value in stream_map(state / "expected-inputs.json"):
            require(self.db.execute("SELECT digest FROM before WHERE path=?", (name,)).fetchone() == (value,),
                    "Final input snapshot omitted or changed a qualified dependency: " + name)
        for path in (state / "selected-modules.json", state / "derived-modules.json"):
            if path.exists():
                for module, row in stream_map(path):
                    self.db.execute("INSERT OR REPLACE INTO catalog VALUES(?,?)", (module, json.dumps(row)))
                    self.toplevels.add(module.split(".", 1)[0])
        packages = read(args.repo / "lake-manifest.json")["packages"]
        for package in packages:
            head = git(args.packages / package["name"], "rev-parse", "HEAD").decode().strip()
            require(head == package["rev"], "Pinned package commit mismatch: " + package["name"])
        self.db.commit()
        return {"compiler_version": version, "compiler_sha256": COMPILER_HASH,
                "actual_snapshot_files_rehashed": count_before,
                "before_after_maps_exactly_equal": True,
                "external_predecessor_manifest_sha256": external_hash,
                "historical_predecessor_inventory_sha256": historical_hash}

    def artifact_identity(self, name):
        for part in sorted(PARTS, key=len, reverse=True):
            if name.endswith(part):
                stem = name[:-len(part)]
                for top in self.toplevels:
                    marker = "/" + top + "/"
                    if marker in stem:
                        return marker.strip("/") + "." + stem.rsplit(marker, 1)[1].replace("/", "."), part
                    if stem.endswith("/" + top):
                        return top, part
        return None

    def imported_module(self, module, active=None):
        if module in self.verified_receipts or module in OWNED:
            return
        active = set() if active is None else active
        require(module not in active, "Cyclic imported module provenance: " + module)
        active.add(module)
        result = self.db.execute("SELECT data FROM catalog WHERE module=?", (module,)).fetchone()
        require(result is not None, "Imported module has no source-qualified catalog entry: " + module)
        row = json.loads(result[0])
        require(set(row["outputs"]) == set(PARTS), "Imported module lacks six companions: " + module)
        source = self.args.repo / source_name(module) if module.startswith("JainFirst.") else Path(row["source"])
        require(self.hashed(source) == row["source_sha256"], "Inherited source mismatch: " + module)
        for part, data in row["outputs"].items():
            require(self.hashed(data["path"]) == data["sha256"], "Inherited companion mismatch: " + module + part)
        if not module.startswith("JainFirst."):
            ext = self.db.execute("SELECT data FROM external WHERE module=?", (module,)).fetchone()
            require(ext is not None, "External module lacks accepted pinned-source provenance: " + module)
            ext = json.loads(ext[0])
            require(ext["source_sha256"] == row["source_sha256"] and
                    all(ext["artifacts"][s]["sha256"] == row["outputs"][s]["sha256"] for s in PARTS),
                    "External source/output bytes differ from accepted predecessor: " + module)
        else:
            receipt = Path(row["receipt"])
            require(self.hashed(receipt) == row["receipt_sha256"], "Raw inherited receipt changed: " + module)
            data = read(receipt)
            if "records" in data:
                matches = [r for r in data["records"] if r["module"] == module]
                require(len(matches) == 1, "Inherited receipt lacks one exact module record")
                record = matches[0]
                require(record.get("status") == "passed" and record.get("exit_code") == 0
                        and record.get("inputs_stable") is True and record.get("compiler_sha256") == COMPILER_HASH
                        and record.get("source_sha256") == row["source_sha256"], "Invalid inherited compiler record: " + module)
                inputs, outputs = record["imports_sha256"], record["outputs_sha256"]
                log = receipt.parent / "logs" / (module + ".log")
                require(self.hashed(log) == record["log_sha256"], "Inherited compiler log bytes changed: " + module)
            elif "source_and_imports_before" in data:
                require(data["module"] == module and data["exit_code"] == 0 and data["stable"] is True
                        and data["source_and_imports_before"] == data["source_and_imports_after"]
                        and data["compilerDistribution"]["lean_binary_sha256"] == COMPILER_HASH,
                        "Invalid historical before/after compiler receipt: " + module)
                inputs, outputs = data["source_and_imports_before"], data["artifacts"]
                historical_root = self.args.legacy / "historical-actual-sewing"
                relative = receipt.relative_to(historical_root).as_posix()
                require(self.db.execute("SELECT digest FROM historical WHERE path=?", (relative,)).fetchone()
                        == (row["receipt_sha256"],), "Historical receipt is absent from authenticated checkpoint: " + module)
                require(any(p.endswith("/" + source_name(module)) and h == row["source_sha256"]
                            for p, h in inputs.items()), "Historical receipt does not bind source: " + module)
            else:
                require(data["exit_code"] == 0 and data["inputs_stable"] is True
                        and data["inputs_before"] == data["inputs_after"]
                        and data["compiler_sha256"] == COMPILER_HASH, "Invalid diagnostic receipt: " + module)
                inputs = data["inputs_before"]
                outputs = data.get("outputs_sha256", data.get("outputs", {}))
            for part in PARTS:
                matches = [h for p, h in outputs.items() if p.endswith("/" + module.replace(".", "/") + part)]
                require(matches == [row["outputs"][part]["sha256"]], "Receipt fails to bind companion: " + module + part)
            for name, value in inputs.items():
                identity = self.artifact_identity(name)
                if identity is not None:
                    dep, part = identity
                    self.imported_module(dep, active)
                    selected = self.db.execute("SELECT data FROM catalog WHERE module=?", (dep,)).fetchone()
                    require(selected is not None and json.loads(selected[0])["outputs"][part]["sha256"] == value,
                            "Inherited compiler used different selected dependency bytes: " + module + " -> " + dep + part)
                elif name.endswith(CONFIGS):
                    require(value == self.config[Path(name).name], "Inherited package configuration differs")
        active.remove(module)
        self.verified_receipts.add(module)

    def environment(self):
        args = self.args
        env = os.environ.copy()
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN", "LAKE_OVERRIDE_LEAN"):
            env.pop(key, None)
        runtime = args.compiler.parent.parent
        env["LEAN_PATH"] = os.pathsep.join(map(str, (args.run / "strict", args.state / "dependencies")))
        env["LEAN_SYSROOT"] = str(runtime)
        env["LEAN_SRC_PATH"] = os.pathsep.join(map(str, [args.repo, *sorted(p for p in args.packages.iterdir() if p.is_dir()), runtime / "src/lean"]))
        return env

    def strict(self, source):
        args = self.args
        plan = read(args.run / "plan.json")
        require(plan["schema"] == "jain-lean-checkpoint-v1" and plan["action"] == ACTION
                and plan["roots"] == sorted(OWNED) and plan["audits"] == [AUDIT]
                and plan["whole_project"] is False, "Final run did not use the exact common eight-root plan")
        require(plan["source_commit"] == source["checked_commit"], "Strict run source commit mismatch")
        require(plan["source_sha256"] == {m: source["source_sha256"][source_name(m)] for m in OWNED},
                "Strict source hashes differ from all eight reviewed current sources")
        method = read(args.run / "method.json")
        require(method["mode"] == "fresh" and method["function"] == "_strict_check_seeded"
                and method["checker_sha256"] == CI_HASH and method["source_commit"] == plan["source_commit"]
                and method["owned_roots"] == sorted(OWNED) and method["audits"] == [AUDIT],
                "Local run lacks the unchanged common fresh-check method")
        require(method["helper_sha256"] == PRIVATE_HELPER_HASH
                and self.hashed(args.run / "helpers/private_check.py") == PRIVATE_HELPER_HASH
                and self.hashed(args.run / "helpers/ci.py") == CI_HASH
                and self.hashed(args.run / "helpers/lean_gate.py") == GATE_HASH,
                "Final-run helper/checker/gate snapshots differ from independently reviewed sources")
        require(read(args.run / "completion.json")["exit_code"] == 0, "Final strict driver did not exit zero")
        data = read(args.run / "strict-results.json")
        require(data["audits"] == [AUDIT] and len(data["records"]) == 8
                and {r["module"] for r in data["records"]} == set(OWNED), "Missing/duplicated raw strict receipt")
        records = {r["module"]: r for r in data["records"]}
        edges, dependencies = {}, {}
        env = self.environment()
        by_source = {str((args.repo / source_name(m)).resolve()): m for m in OWNED}
        for module in sorted(OWNED):
            path = args.repo / source_name(module)
            native = subprocess.check_output([str(args.compiler), "--src-deps", str(path)], cwd=args.repo, env=env, text=True).splitlines()
            edges[module] = [by_source[str(Path(p).resolve())] for p in native if str(Path(p).resolve()) in by_source]
            names = subprocess.check_output([str(args.compiler), "--deps", str(path)], cwd=args.repo, env=env, text=True).splitlines()
            files = set()
            for name in names:
                p = Path(name)
                p = p if p.is_absolute() else args.repo / p
                require(p.is_file(), "Native --deps emitted missing input: " + str(p))
                files.add(p)
                if p.suffix == ".olean":
                    files.update(p.parent.glob(p.stem + ".*"))
            dependencies[module] = {str(p): self.hashed(p) for p in files if p.is_file()}
        ordered, active = [], set()
        def visit(module):
            require(module not in active, "Cyclic owned native import graph")
            if module in ordered:
                return
            active.add(module)
            for dep in edges[module]:
                visit(dep)
            active.remove(module)
            ordered.append(module)
        for module in plan["roots"]:
            visit(module)
        require([r["module"] for r in data["records"]] == ordered,
                "Raw strict order differs from common driver's native topological order")
        for module in ordered:
            r = records[module]
            require(r["status"] == "passed" and r["exit_code"] == 0 and r["inputs_stable"] is True,
                    "Failed/unstable strict record: " + module)
            require(r["source_sha256"] == plan["source_sha256"][module] and r["compiler_sha256"] == COMPILER_HASH,
                    "Strict compiler/source hash mismatch: " + module)
            destination = args.run / "strict" / module.replace(".", "/")
            command = r["compiler_command"]
            require(len(command) == 9 and Path(command[0]).resolve() == args.compiler.resolve()
                    and command[1:3] == ["-DwarningAsError=true", "-j1"] and re.fullmatch(r"-M[1-9][0-9]*", command[3])
                    and command[4:] == ["-o", str(destination) + ".olean", "-i", str(destination) + ".ilean", str(args.repo / source_name(module))],
                    "Unexpected strict compiler flags/outputs/source: " + module)
            require(r["command"][1:] == command[1:] and self.hashed(r["command"][0]) == GATE_HASH,
                    "Strict invocation bypassed or changed the common gate")
            require(r["imports_sha256"] == dependencies[module], "Raw imports are not the exact current native import inventory: " + module)
            for name, value in r["imports_sha256"].items():
                identity = self.artifact_identity(name)
                if identity:
                    dep, part = identity
                    if dep in OWNED:
                        require(ordered.index(dep) < ordered.index(module), "Fresh owned dependency was not checked first")
                        expected = "strict/" + dep.replace(".", "/") + part
                        require(records[dep]["outputs_sha256"].get(expected) == value,
                                "Owned module imported stale sibling bytes: " + module + " -> " + dep)
                    else:
                        self.imported_module(dep)
                        selected = self.db.execute("SELECT data FROM catalog WHERE module=?", (dep,)).fetchone()
                        require(selected is not None and json.loads(selected[0])["outputs"][part]["sha256"] == value,
                                "Fresh root imported different inherited bytes than authenticated provenance: " + module + " -> " + dep)
            log = args.run / "logs" / (module + ".log")
            require(self.hashed(log) == r["log_sha256"], "Strict compiler log differs: " + module)
            expected_outputs = {"strict/" + module.replace(".", "/") + p for p in PARTS}
            require(set(r["outputs_sha256"]) == expected_outputs, "Strict receipt lacks exactly six companions: " + module)
            for name, value in r["outputs_sha256"].items():
                require(not (args.run / name).is_symlink() and self.hashed(args.run / name) == value,
                        "Strict companion is a borrowed alias or differs from recorded bytes: " + name)
        for path, size, mtime, ctime in self.db.execute("SELECT path,size,mtime,ctime FROM memo"):
            stat = Path(path).stat()
            require((stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns) == (size, mtime, ctime),
                    "Input/output changed during independent review: " + path)
        return {"raw_strict_order": ordered, "all_eight_exit_zero_and_inputs_stable": True,
                "actual_owned_companions_rehashed": 48,
                "reachable_inherited_modules_independently_reviewed": len(self.verified_receipts),
                "audit": audit_review(args.run / "logs" / (AUDIT + ".log")),
                "strict_results_sha256": self.hashed(args.run / "strict-results.json")}


def checkpoint_review(path, expected_hash):
    """Authenticate raw common checkpoint bytes without extraction or summaries."""
    require(expected_hash is not None and digest(path) == expected_hash, "Checkpoint external transport digest missing/mismatched")
    with tempfile.TemporaryDirectory(prefix="jain-6c82-packet-") as temporary:
        db = sqlite3.connect(str(Path(temporary) / "files.sqlite"))
        db.execute("CREATE TABLE files(name TEXT PRIMARY KEY, digest TEXT, size INTEGER)")
        marker = Path(temporary) / "checkpoint.json"
        total, count = 0, 0
        with tarfile.open(path, "r|gz") as archive:
            for member in archive:
                name = PurePosixPath(member.name)
                require(member.isfile() and not name.is_absolute() and ".." not in name.parts
                        and name.as_posix() == member.name and "\\" not in member.name,
                        "Unsafe checkpoint member: " + member.name)
                total += member.size
                require(total <= 64 * 1024**3, "Checkpoint exceeds common unpacked limit")
                handle = archive.extractfile(member)
                if member.name == "checkpoint.json":
                    require(not marker.exists() and member.size <= 64 * 1024**2, "Invalid checkpoint metadata")
                    with marker.open("xb") as output:
                        for block in iter(lambda: handle.read(1024 * 1024), b""):
                            output.write(block)
                else:
                    h = hashlib.sha256()
                    for block in iter(lambda: handle.read(1024 * 1024), b""):
                        h.update(block)
                    db.execute("INSERT INTO files VALUES(?,?,?)", (member.name, h.hexdigest(), member.size))
                    count += 1
        require(marker.exists(), "Checkpoint omitted metadata")
        n = 0
        for name, value in stream_map(marker, "files_sha256"):
            require(db.execute("SELECT digest FROM files WHERE name=?", (name,)).fetchone() == (value,),
                    "Checkpoint raw file digest mismatch: " + name)
            db.execute("DELETE FROM files WHERE name=?", (name,))
            n += 1
        require(n == count and db.execute("SELECT count(*) FROM files").fetchone()[0] == 0,
                "Checkpoint file inventory is incomplete or duplicated")
        db.close()
        return {"archive_sha256": expected_hash, "all_member_bytes_verified": count,
                "uncompressed_bytes": total, "acceptance": "transport-only-not-proof-acceptance"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path("/tmp/jain-6c82d078fe7b"))
    parser.add_argument("--state", type=Path, default=Path("/tmp/jain-6c82-build"))
    parser.add_argument("--run", type=Path)
    parser.add_argument("--compiler", type=Path, default=Path("/tmp/jain-63e3-runtime/lean-4.36.0-linux/bin/lean"))
    parser.add_argument("--legacy", type=Path, default=Path("/workspace/scratch/c70ead4e90cf/lean-build"))
    parser.add_argument("--packages", type=Path, default=Path("/workspace/scratch/c70ead4e90cf/jain-paper-gap/.lake/packages"))
    parser.add_argument("--checked-commit", default=PROOF_HEAD)
    parser.add_argument("--integration-metadata", type=Path)
    parser.add_argument("--checkpoint", type=Path)
    parser.add_argument("--checkpoint-sha256")
    parser.add_argument("--preflight", action="store_true")
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    report = {"schema": "jain-autonomous-weights-independent-review-6c82/v1", "action": ACTION,
              "accepted": False, "reviewer_sha256": digest(Path(__file__)), "started_unix": time.time()}
    code = 1
    try:
        report["source"] = source_review(args.repo, args.checked_commit, args.integration_metadata)
        if args.checkpoint:
            report["checkpoint"] = checkpoint_review(args.checkpoint, args.checkpoint_sha256)
        if args.preflight:
            report["status"] = "source-preflight-passed-build-evidence-pending"
            report["remaining"] = "Actual eight-root strict receipts, outputs, import provenance and exhaustive audit acceptance"
            code = 0
        else:
            require(args.run is not None, "An explicitly designated actual final eight-root run is required")
            require((args.run / "completion.json").is_file(), "Final run is absent or incomplete; no status promotion")
            completion = read(args.run / "completion.json")
            require(completion["exit_code"] == 0 and completion["mode"] == "fresh",
                    "Candidate is not a successful final fresh run; dependency diagnostics cannot be accepted")
            records = read(args.run / "strict-results.json")["records"]
            require(len(records) == 8 and {r["module"] for r in records} == set(OWNED)
                    and all(r.get("status") == "passed" and r.get("exit_code") == 0
                            and r.get("inputs_stable") is True for r in records),
                    "Candidate lacks eight successful stable exact-root records")
            with tempfile.TemporaryDirectory(prefix="jain-6c82-independent-") as temporary:
                db = sqlite3.connect(str(Path(temporary) / "inventory.sqlite"))
                reviewer = Review(args, db)
                report["provenance"] = reviewer.provenance()
                report["strict"] = reviewer.strict(report["source"])
                db.close()
            final_source = source_review(args.repo, args.checked_commit, args.integration_metadata)
            require(final_source["source_sha256"] == report["source"]["source_sha256"],
                    "Owned source/configuration changed during independent review")
            report["accepted"] = True
            report["status"] = "independently-reviewed-original-action-evidence-passed"
            report["scope"] = "Original autonomous coefficient identity only; no moving-family, continuation-count or whole-conjecture completion"
            code = 0
    except Exception as error:
        report["status"] = "rejected-or-incomplete"
        report["error"] = type(error).__name__ + ": " + str(error)
    report["finished_unix"] = time.time()
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": report["status"], "accepted": report["accepted"], "report": str(args.report), "error": report.get("error")}))
    return code


if __name__ == "__main__":
    raise SystemExit(main())
