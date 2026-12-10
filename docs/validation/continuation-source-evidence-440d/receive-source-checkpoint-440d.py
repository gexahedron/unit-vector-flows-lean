#!/usr/bin/env python3
"""Verify complete source-only CI evidence for exactly Equation57 or Coherent12.

The result is transport/source-pin evidence, never mathematical acceptance.
An HTTPS URL is read only from --url-file, kept in memory, and never printed.
"""
from __future__ import annotations
import argparse
import contextlib
import ctypes
import gzip
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import struct
import sys
import tarfile
import tempfile
import time
import urllib.request
import zipfile

SCHEMA = "jain-lean-checkpoint-v1"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
# Closed source-only presets; exact names, never caller-supplied counts.
# Equation manifest34637f8f; coherent manifestc4a69d28 including CoreAudit440d4be1.
SCOPE_PRESETS = {
    "equation57": {
        "action": "continuation-maps--breaking-equation-continuity",
        "audit": "JainFirst.Unconditional.ContinuationEquationContinuity.Audit",
        "roots": frozenset((
            "JainFirst.Unconditional.ContinuationEquationContinuity.Audit",
            "JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass",
            "JainFirst.Unconditional.ContinuationEquationContinuity.CompactContinuity",
            "JainFirst.Unconditional.ContinuationEquationContinuity.CompactSelection",
            "JainFirst.Unconditional.ContinuationEquationContinuity.CompactSourceGauge",
            "JainFirst.Unconditional.ContinuationEquationContinuity.EquationCoefficientOffset",
            "JainFirst.Unconditional.ContinuationEquationContinuity.EquationContinuity",
            "JainFirst.Unconditional.ContinuationEquationContinuity.EquationGaugeContinuity",
            "JainFirst.Unconditional.ContinuationEquationContinuity.EquationGaugeReaders",
            "JainFirst.Unconditional.ContinuationEquationContinuity.EquationModel",
            "JainFirst.Unconditional.ContinuationEquationContinuity.EquationNativeContinuity",
            "JainFirst.Unconditional.ContinuationEquationContinuity.EquationOffset",
            "JainFirst.Unconditional.ContinuationEquationContinuity.EquationRepresentative",
            "JainFirst.Unconditional.ContinuationEquationContinuity.EquationRetainedOffset",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FrameJointSmooth",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesActual",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesBackground",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesCanonical",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsBound",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsExterior",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsFeatures",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsFixed",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsMoving",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsMovingCore",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsMovingExterior",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsMovingReadout",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsReadout",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesNaturality",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesProjection",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesProjectionProfiles",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesRawJoint",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesSections",
            "JainFirst.Unconditional.ContinuationEquationContinuity.FramesSplice",
            "JainFirst.Unconditional.ContinuationEquationContinuity.JointStripJets",
            "JainFirst.Unconditional.ContinuationEquationContinuity.MovingCanonical",
            "JainFirst.Unconditional.ContinuationEquationContinuity.MovingClass",
            "JainFirst.Unconditional.ContinuationEquationContinuity.MovingContinuity",
            "JainFirst.Unconditional.ContinuationEquationContinuity.MovingEquationContinuity",
            "JainFirst.Unconditional.ContinuationEquationContinuity.MovingJetsBound",
            "JainFirst.Unconditional.ContinuationEquationContinuity.MovingJetsFixed",
            "JainFirst.Unconditional.ContinuationEquationContinuity.MovingPaper",
            "JainFirst.Unconditional.ContinuationEquationContinuity.MovingSections",
            "JainFirst.Unconditional.ContinuationEquationContinuity.MovingSourceGauge",
            "JainFirst.Unconditional.ContinuationEquationContinuity.MovingSpliceFormula",
            "JainFirst.Unconditional.ContinuationEquationContinuity.NativeTube",
            "JainFirst.Unconditional.ContinuationEquationContinuity.OffsetSupport",
            "JainFirst.Unconditional.ContinuationEquationContinuity.Paper",
            "JainFirst.Unconditional.ContinuationEquationContinuity.PaperCompact",
            "JainFirst.Unconditional.ContinuationEquationContinuity.PaperStatement",
            "JainFirst.Unconditional.ContinuationEquationContinuity.Preglue",
            "JainFirst.Unconditional.ContinuationEquationContinuity.PreglueCompactification",
            "JainFirst.Unconditional.ContinuationEquationContinuity.PreglueJoint",
            "JainFirst.Unconditional.ContinuationEquationContinuity.PreglueJointSmooth",
            "JainFirst.Unconditional.ContinuationEquationContinuity.PreglueSmooth",
            "JainFirst.Unconditional.ContinuationEquationContinuity.Retained",
            "JainFirst.Unconditional.ContinuationEquationContinuity.StripJetTranslation",
        )),
    },
    "coherent12": {
        "action": "continuation-maps--breaking-coherent-corrections",
        "audit": "JainFirst.Unconditional.ContinuationCoherentCorrections.CoreAudit440d",
        "roots": frozenset((
            "JainFirst.Unconditional.ContinuationCoherentCorrections.Continuity",
            "JainFirst.Unconditional.ContinuationCoherentCorrections.CoreAudit440d",
            "JainFirst.Unconditional.ContinuationCoherentCorrections.Finite",
            "JainFirst.Unconditional.ContinuationCoherentCorrections.Framed",
            "JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFinite",
            "JainFirst.Unconditional.ContinuationCoherentCorrections.FramedFiniteContinuity",
            "JainFirst.Unconditional.ContinuationCoherentCorrections.GaugeContinuity",
            "JainFirst.Unconditional.ContinuationCoherentCorrections.Newton",
            "JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalContinuity",
            "JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity",
            "JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseFinite",
            "JainFirst.Unconditional.ContinuationCoherentCorrections.RegionalContinuity",
        )),
    },
}


def scope_for(pins):
    name = pins.get("scope_preset")
    require(isinstance(name, str) and name in SCOPE_PRESETS, "Unknown/missing source-only scope preset")
    return SCOPE_PRESETS[name]


FACETS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
HEX = re.compile(r"[0-9a-f]{64}")
COMMIT = re.compile(r"[0-9a-f]{40}")
MODULE = re.compile(r"JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)+")
MIB = 1024**2
GIB = 1024**3
CHUNK = MIB
MAX_OUTER = 8 * GIB
MAX_METADATA = 64 * MIB
MAX_MEMBER = 4 * GIB
MAX_UNPACKED = 64 * GIB
MAX_MEMBERS = 300_000


class Rejected(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise Rejected(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def decode(data):
    require(len(data) <= MAX_METADATA, "JSON metadata limit exceeded")
    return json.loads(data, object_pairs_hook=unique_object,
                      parse_constant=lambda _: (_ for _ in ()).throw(Rejected("Non-finite JSON number")))


def safe_name(name):
    require(isinstance(name, str) and 0 < len(name) <= 2048,
            "Invalid archive path length")
    path = PurePosixPath(name)
    require(path.parts and not path.is_absolute() and name == path.as_posix()
            and not any(p in (".", "..") for p in path.parts)
            and "\\" not in name and ":" not in name
            and not any(ord(c) < 32 or ord(c) == 127 for c in name),
            "Unsafe or noncanonical archive path")
    return path


def load_small(path):
    with Path(path).open("rb") as stream:
        data = stream.read(MAX_METADATA + 1)
    return data, decode(data)


class VerifiedRanges(io.RawIOBase):
    """Random reads bound to one complete sequential, provider-digested pass."""
    def __init__(self, size, opener, expected_sha256, block_size=4 * MIB):
        super().__init__()
        require(type(size) is int and 0 < size <= MAX_OUTER, "Invalid outer ZIP size")
        require(HEX.fullmatch(expected_sha256 or ""), "Invalid outer ZIP digest")
        require(0 < block_size <= 8 * MIB, "Invalid range block size")
        self.size, self.opener, self.expected = size, opener, expected_sha256
        self.block_size, self.position = block_size, 0
        self.blocks, self.cached = [], (-1, b"")
        self.verified = False
        self.requests = 0
        self.transferred = 0

    def verify(self):
        require(not self.verified, "Outer ZIP already verified")
        whole, block, pending = hashlib.sha256(), hashlib.sha256(), 0
        self.requests += 1
        with self.opener(0, self.size - 1) as stream:
            remaining = self.size
            while remaining:
                data = stream.read(min(CHUNK, remaining, self.block_size - pending))
                require(data, "Truncated outer ZIP verification stream")
                require(len(data) <= min(remaining, self.block_size - pending), "Oversized range read")
                whole.update(data); block.update(data)
                remaining -= len(data); pending += len(data); self.transferred += len(data)
                if pending == self.block_size or remaining == 0:
                    self.blocks.append(block.hexdigest()); block = hashlib.sha256(); pending = 0
            require(not stream.read(1), "Outer ZIP stream exceeds provider size")
        require(whole.hexdigest() == self.expected, "Complete outer ZIP digest mismatch")
        self.verified = True

    def readable(self):
        return True

    def seekable(self):
        return True

    def tell(self):
        return self.position

    def seek(self, offset, whence=io.SEEK_SET):
        require(whence in (io.SEEK_SET, io.SEEK_CUR, io.SEEK_END), "Invalid seek mode")
        point = offset + (self.position if whence == io.SEEK_CUR else self.size if whence == io.SEEK_END else 0)
        require(0 <= point <= self.size, "Seek outside verified ZIP")
        self.position = point
        return point

    def read(self, size=-1):
        require(self.verified, "Random read before whole-ZIP verification")
        size = self.size - self.position if size is None or size < 0 else min(size, self.size - self.position)
        require(size <= 16 * MIB, "Unbounded ZIP parser read refused")
        result = bytearray()
        while size:
            index = self.position // self.block_size
            if self.cached[0] != index:
                start = index * self.block_size; end = min(self.size, start + self.block_size) - 1
                self.requests += 1
                with self.opener(start, end) as stream:
                    data = bytearray()
                    while len(data) < end - start + 1:
                        part = stream.read(min(CHUNK, end - start + 1 - len(data)))
                        require(part, "Truncated random range")
                        data.extend(part)
                    require(not stream.read(1), "Random range exceeds requested length")
                require(sha(data) == self.blocks[index], "Range bytes changed after full ZIP verification")
                self.transferred += len(data); self.cached = index, bytes(data)
            offset = self.position % self.block_size
            count = min(size, len(self.cached[1]) - offset)
            require(count > 0, "Empty range cache")
            result.extend(self.cached[1][offset:offset + count]); self.position += count; size -= count
        return bytes(result)


@contextlib.contextmanager
def local_range(path, start, end):
    class Slice:
        def __init__(self, stream):
            self.stream, self.remaining = stream, end - start + 1
        def read(self, size=-1):
            size = self.remaining if size < 0 else min(size, self.remaining)
            data = self.stream.read(size); self.remaining -= len(data)
            return data
    with Path(path).open("rb") as stream:
        stream.seek(start)
        yield Slice(stream)


class HTTPRanges:
    def __init__(self, url, size, open_url=None):
        from urllib.parse import urlsplit
        try:
            parsed = urlsplit(url)
            hostname = parsed.hostname
            username, password = parsed.username, parsed.password
        except Exception:
            raise Rejected("Invalid HTTPS signed URL; URL withheld") from None
        require(parsed.scheme == "https" and hostname and not username
                and not password and not parsed.fragment
                and not any(ord(c) < 33 for c in url), "Expected an HTTPS signed URL")
        self.url, self.size, self.etag = url, size, None
        if open_url is None:
            class NoRedirect(urllib.request.HTTPRedirectHandler):
                def redirect_request(self, *args, **kwargs):
                    return None
            open_url = urllib.request.build_opener(NoRedirect).open
        self.open_url = open_url

    @contextlib.contextmanager
    def __call__(self, start, end):
        headers = {"Range": f"bytes={start}-{end}", "Accept-Encoding": "identity"}
        if self.etag is not None:
            headers["If-Match"] = self.etag
        try:
            request = urllib.request.Request(self.url, headers=headers)
            response = self.open_url(request, timeout=30)
        except Exception:
            raise Rejected("HTTPS range request failed; signed URL withheld") from None
        try:
            require(response.status == 206, "Server did not honor the exact byte range")
            require(response.headers.get("Content-Range") == f"bytes {start}-{end}/{self.size}",
                    "Content-Range mismatch")
            require(response.headers.get("Content-Length") == str(end - start + 1), "Content-Length mismatch")
            require(response.headers.get("Content-Encoding", "identity").lower() == "identity",
                    "Encoded range response refused")
            tag = response.headers.get("ETag")
            if self.etag is None and tag:
                self.etag = tag
            elif self.etag is not None:
                require(tag == self.etag, "Remote object ETag changed")
            yield response
        except Rejected:
            raise
        except Exception:
            raise Rejected("HTTPS range stream failed; signed URL withheld") from None
        finally:
            response.close()


def bound_zip_directory(stream):
    """Bound the central-directory allocation before zipfile reads it (ZIP64 too)."""
    length = min(stream.size, 65535 + 22)
    stream.seek(stream.size - length); tail = stream.read(length)
    offset = tail.rfind(b"PK\x05\x06")
    require(offset >= 0 and offset + 22 <= len(tail), "ZIP end record missing")
    signature, disk, cd_disk, count_disk, count, size, start, comment = struct.unpack("<4s4H2IH", tail[offset:offset + 22])
    require(offset + 22 + comment == len(tail) and disk == cd_disk == 0, "Invalid/multidisk ZIP end record")
    end_record = stream.size - length + offset
    directory_end = end_record
    if max(count, count_disk) == 65535 or max(size, start) == 0xffffffff:
        require(end_record >= 20, "ZIP64 locator missing")
        stream.seek(end_record - 20)
        sig, disk64, at, disks = struct.unpack("<4sIQI", stream.read(20))
        require(sig == b"PK\x06\x07" and disk64 == 0 and disks == 1, "Invalid ZIP64 locator")
        stream.seek(at)
        rec = struct.unpack("<4sQ2H2I4Q", stream.read(56))
        require(rec[0] == b"PK\x06\x06" and 44 <= rec[1] <= 65536
                and rec[4] == rec[5] == 0 and at + 12 + rec[1] == end_record - 20,
                "Invalid ZIP64 end record")
        count_disk, count, size, start = rec[6:10]; directory_end = at
    require(count == count_disk == 2 and size <= MIB and start + size == directory_end,
            "Unexpected or oversized ZIP central directory")
    stream.seek(0)


class DigestReader:
    def __init__(self, stream, limit):
        self.stream, self.limit, self.total, self.hash = stream, limit, 0, hashlib.sha256()
    def read(self, size=-1):
        require(0 <= size <= 16 * MIB, "Unbounded streaming read refused")
        data = self.stream.read(size); self.total += len(data); self.hash.update(data)
        require(self.total <= self.limit, "Stream byte limit exceeded")
        return data


class BoundedTarInfo(tarfile.TarInfo):
    def _proc_member(self, archive):
        require(self.type in (tarfile.REGTYPE, tarfile.AREGTYPE, tarfile.XHDTYPE),
                "Tar links, directories, sparse files and special entries are refused")
        require(0 <= self.size <= (MIB if self.type == tarfile.XHDTYPE else MAX_MEMBER),
                "Tar member/extended-header byte limit exceeded")
        require(not self.linkname and not self.sparse, "Tar link or sparse payload refused")
        return super()._proc_member(archive)


def validate_pins(pins, artifact_raw, artifact, run_raw, run, mode):
    scope = scope_for(pins)
    require(pins.get("schema") == "jain-440d-hosted-receiver-pins/v1", "Unsupported expected-pin schema")
    require(pins["repository"] == REPOSITORY, "Wrong expected repository")
    require(sha(artifact_raw) == pins["artifact_metadata_sha256"]
            and sha(run_raw) == pins["run_metadata_sha256"], "Provider metadata raw-byte hash mismatch")
    require(type(pins["run_id"]) is int and type(pins["run_attempt"]) is int
            and pins["run_id"] > 0 and pins["run_attempt"] > 0, "Invalid expected run identifiers")
    require(type(pins["artifact_id"]) is int and pins["artifact_id"] > 0, "Invalid expected artifact identifier")
    for key in ("head_sha", "integration_commit", "owned_source_commit", "validation_tree", "integration_tree"):
        require(COMMIT.fullmatch(pins[key] or ""), "Invalid expected Git pin")
    sources = pins["source_sha256"]
    require(isinstance(sources, dict) and set(sources) == scope["roots"],
            "Expected source names must equal the exact selected preset")
    require(all(MODULE.fullmatch(m) and HEX.fullmatch(h or "") for m, h in sources.items()), "Invalid source-binding map")
    require(run["id"] == pins["run_id"] and run["run_attempt"] == pins["run_attempt"]
            and run["head_sha"] == pins["head_sha"] and run["event"] == "pull_request"
            and run["path"] == ".github/workflows/lean-ci.yml"
            and run["head_repository"]["full_name"] == REPOSITORY
            and run["repository"]["full_name"] == REPOSITORY, "Workflow-run provenance mismatch")
    if mode == "final":
        require(run["status"] == "completed" and run["conclusion"] == "success", "Final mode requires provider-reported workflow success")
    require(artifact["id"] == pins["artifact_id"] and artifact["name"] == f"lean-checkpoint-{pins['run_attempt']}"
            and artifact["expired"] is False and artifact["workflow_run"]["id"] == pins["run_id"]
            and artifact["workflow_run"]["head_sha"] == pins["head_sha"], "Artifact provenance mismatch")
    require(artifact["digest"] == "sha256:" + pins["outer_zip_sha256"]
            and artifact["size_in_bytes"] == pins["outer_zip_bytes"], "Provider artifact digest/size mismatch")
    expected_producer = {"GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(pins["run_id"]),
        "GITHUB_RUN_ATTEMPT": str(pins["run_attempt"]), "GITHUB_EVENT_NAME": "pull_request",
        "GITHUB_SHA": pins["integration_commit"], "GITHUB_WORKFLOW_SHA": pins["workflow_sha"]}
    require(COMMIT.fullmatch(pins["workflow_sha"] or ""), "Invalid workflow commit pin")
    return expected_producer


def report_checks(stage, prefix, marker, pins, mode):
    scope = scope_for(pins)
    def read(name, required=True):
        path = stage / prefix / name
        if not path.exists():
            require(not required, "Required standard-gate metadata is missing")
            return None
        return load_small(path)[1]
    plan = read("plan.json")
    require(plan["schema"] == SCHEMA and plan["source_commit"] == pins["integration_commit"]
            and plan["action"] == scope["action"] and plan["whole_project"] is False,
            "Standard plan provenance/action mismatch")
    roots = set(pins["source_sha256"])
    require(len(plan["roots"]) == len(scope["roots"]) and set(plan["roots"]) == roots
            and plan["source_sha256"] == pins["source_sha256"]
            and plan["audits"] == [scope["audit"]], "Actual standard preset plan differs from expected pins")
    summary = read("summary.json")
    require(summary["schema"] == SCHEMA and summary["identity"] == marker["identity"]
            and summary["plan"] == plan, "Control summary identity/plan mismatch")
    results = read("strict-results.json", mode == "final")
    inherited = read("strict-inherited.json", mode == "final")
    records = results["records"] if results else []
    require(len({r["module"] for r in records}) == len(records)
            and {r["module"] for r in records} <= roots, "Duplicate/foreign compiler records")
    inventory = marker["files_sha256"]
    for record in records:
        module = record["module"]
        if record["status"] == "blocked-by-failed-owned-import":
            continue
        require(record["source_sha256"] == pins["source_sha256"][module]
                and record["compiler_sha256"] == marker["identity"]["compiler_sha256"], "Compiler/source receipt binding mismatch")
        require("-DwarningAsError=true" in record["compiler_command"]
                and "-j1" in record["compiler_command"], "Unexpected strict compiler flags")
        require(inventory.get(prefix + "/logs/" + module + ".log") == record["log_sha256"], "Compiler log receipt mismatch")
        stem = "strict/" + module.replace(".", "/")
        expected_outputs = {stem + s for s in FACETS}
        require(set(record["outputs_sha256"]) <= expected_outputs, "Unexpected compiler output facet")
        if record["status"] == "passed":
            require(record["exit_code"] == 0 and record["inputs_stable"] is True
                    and set(record["outputs_sha256"]) == expected_outputs, "Incomplete successful compiler receipt")
        for path, digest in record["outputs_sha256"].items():
            require(inventory.get(prefix + "/" + path) == digest, "Compiler output receipt mismatch")
    if results:
        require(results["audits"] == plan["audits"], "Compiler audit-list mismatch")
    if inherited:
        require(len(inherited["owned_roots"]) == len(scope["roots"]) and set(inherited["owned_roots"]) == roots,
                "Inherited-input scope differs from actual preset roots")
        for path, info in inherited["borrowed"].items():
            require("/strict/" in path and HEX.fullmatch(info["sha256"] or ""), "Invalid inherited facet record")
            relative = path.split("/strict/", 1)[1]; safe_name(relative)
            require(not any(relative.startswith(m.replace(".", "/") + ".") for m in roots),
                    "Owned cached facet recorded as inherited")
    reported_pass = (len(records) == len(scope["roots"]) and all(r["status"] == "passed" for r in records)
        and inherited is not None and inherited["inputs_stable"] is True
        and summary["status"] == "strict-roots-passed-review-required" and summary["exit_code"] == 0)
    require(mode != "final" or reported_pass, "Final mode requires the complete reported preset fresh pass")
    return {"actual_gate_roots": plan["roots"], "actual_gate_root_count": len(scope["roots"]),
        "actual_audits": plan["audits"], "reported_record_count": len(records),
        "reported_complete_fresh_pass": reported_pass, "control_status": summary["status"]}


def commit_no_replace(source, target):
    """Linux atomic directory publication, refusing even an existing empty target."""
    libc = ctypes.CDLL(None, use_errno=True)
    function = getattr(libc, "renameat2", None)
    require(function is not None, "Atomic no-replace directory publication requires Linux renameat2")
    function.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_int, ctypes.c_char_p, ctypes.c_uint]
    function.restype = ctypes.c_int
    if function(-100, os.fsencode(source), -100, os.fsencode(target), 1) != 0:
        code = ctypes.get_errno()
        raise OSError(code, "Atomic output publication failed; existing output is never replaced")


def receive(pins_path, artifact_path, run_path, output, *, local_zip=None, url_file=None,
            mode="final", max_selected_bytes=256 * MIB):
    pins_raw, pins = load_small(pins_path)
    scope = scope_for(pins)
    owned = scope["roots"]
    artifact_raw, artifact = load_small(artifact_path)
    run_raw, run = load_small(run_path)
    producer = validate_pins(pins, artifact_raw, artifact, run_raw, run, mode)
    require((local_zip is None) != (url_file is None), "Choose one ZIP input")
    output = Path(os.path.abspath(output))
    require(not os.path.lexists(output), "Output already exists")
    require(output.parent.is_dir() and not any(p.is_symlink() for p in [output.parent, *output.parent.parents]),
            "Output parent must exist without symlink ancestors")
    if local_zip is not None:
        require(Path(local_zip).stat().st_size == pins["outer_zip_bytes"], "Local ZIP size differs from provider")
        opener = lambda start, end: local_range(local_zip, start, end)
    else:
        with Path(url_file).open("rb") as stream:
            secret_bytes = stream.read(16385)
        try:
            secret = secret_bytes.decode("ascii").strip()
        except UnicodeError:
            raise Rejected("Expected an ASCII signed URL; content withheld") from None
        del secret_bytes
        require(len(secret) <= 16384 and "\n" not in secret and "\r" not in secret, "Invalid URL file")
        opener = HTTPRanges(secret, pins["outer_zip_bytes"])
        del secret
    source = VerifiedRanges(pins["outer_zip_bytes"], opener, pins["outer_zip_sha256"])
    source.verify(); bound_zip_directory(source)
    stage = Path(tempfile.mkdtemp(prefix=".hosted-checkpoint-", dir=output.parent))
    exported = {}; selected_bytes = 0
    def save(name, data):
        nonlocal selected_bytes
        relative = safe_name(name); selected_bytes += len(data)
        require(selected_bytes <= max_selected_bytes, "Selected-output byte budget exceeded")
        target = stage.joinpath(*relative.parts); target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as stream:
            stream.write(data)
        exported[name] = {"sha256": sha(data), "bytes": len(data)}
    try:
        with zipfile.ZipFile(source) as outer:
            infos = outer.infolist()
            require(len(infos) == 2 and {i.filename for i in infos} == {"checkpoint.tar.gz", "checkpoint.sha256"},
                    "Unexpected/duplicate outer ZIP entries")
            for info in infos:
                safe_name(info.filename)
                kind = stat.S_IFMT(info.external_attr >> 16)
                require(info.orig_filename == info.filename and not info.is_dir()
                        and kind in (0, stat.S_IFREG) and not info.flag_bits & 1
                        and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED), "Unsafe outer ZIP entry")
            gzip_info = outer.getinfo("checkpoint.tar.gz")
            require(0 < gzip_info.file_size <= MAX_OUTER
                    and outer.getinfo("checkpoint.sha256").file_size <= 1024, "Outer member size bound exceeded")
            checksum = outer.read("checkpoint.sha256")
            match = re.fullmatch(rb"([0-9a-f]{64})  checkpoint\.tar\.gz\n?", checksum)
            require(match is not None, "Invalid checkpoint checksum file")
            inner_digest = match.group(1).decode()
            save("checkpoint.sha256", checksum)
            seen = set(); inventory = None; selected = set(); prefix = None; member_bytes = 0
            with outer.open(gzip_info) as compressed:
                compressed_reader = DigestReader(compressed, gzip_info.file_size)
                with gzip.GzipFile(fileobj=compressed_reader, mode="rb") as inflated:
                    uncompressed_reader = DigestReader(inflated, MAX_UNPACKED)
                    with tarfile.open(fileobj=uncompressed_reader, mode="r|", tarinfo=BoundedTarInfo) as archive:
                        for entry in archive:
                            name = entry.name; safe_name(name)
                            require(entry.isfile() and not entry.sparse and not entry.linkname and name not in seen
                                    and 0 <= entry.size <= MAX_MEMBER, "Duplicate/unsafe/oversized tar member")
                            seen.add(name); member_bytes += entry.size
                            require(len(seen) <= MAX_MEMBERS and member_bytes <= MAX_UNPACKED, "Tar inventory size limit exceeded")
                            if inventory is None:
                                require(name == "checkpoint.json" and entry.size <= MAX_METADATA, "Checkpoint marker must be first and bounded")
                                with archive.extractfile(entry) as member:
                                    raw = member.read(MAX_METADATA + 1)
                                require(len(raw) == entry.size, "Truncated checkpoint marker")
                                marker = decode(raw)
                                require(marker["schema"] == SCHEMA and marker["identity"] == pins["identity"]
                                        and marker["producer"] == producer and marker["source_commit"] == pins["integration_commit"]
                                        and marker["acceptance"] == "cache-and-progress-only", "Checkpoint producer/identity/source mismatch")
                                inventory = marker["files_sha256"]
                                require(isinstance(inventory, dict) and 0 < len(inventory) < MAX_MEMBERS
                                        and "checkpoint.json" not in inventory, "Invalid checkpoint inventory")
                                abi = sha(json.dumps(marker["identity"], sort_keys=True).encode())[:32]
                                run_prefixes = set()
                                for path, digest in inventory.items():
                                    parts = safe_name(path).parts
                                    require(HEX.fullmatch(digest or ""), "Invalid checkpoint member digest")
                                    require((len(parts) >= 3 and parts[:2] == ("cache", abi))
                                        or (len(parts) >= 3 and parts[0] == "runs" and parts[1].isdigit()), "Member outside standard cache/run scope")
                                    if parts[0] == "runs":
                                        run_prefixes.add("/".join(parts[:2]))
                                require(len(run_prefixes) == 1, "Checkpoint must contain one actual latest run")
                                prefix = run_prefixes.pop()
                                metadata = {prefix + "/" + n for n in ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json")}
                                logs = {prefix + "/logs/" + m + ".log" for m in owned}
                                outputs = {prefix + "/strict/" + m.replace(".", "/") + s for m in owned for s in FACETS}
                                selected = (metadata | logs | outputs) & inventory.keys()
                                if mode == "final":
                                    require(metadata | logs | outputs <= inventory.keys(), "Final selected owned evidence is incomplete")
                                save("checkpoint.json", raw)
                                continue
                            require(name in inventory, "Uninventoried tar member")
                            target = None
                            if name in selected:
                                require(entry.size <= MAX_METADATA or "/strict/" in name, "Selected metadata/log exceeds size bound")
                                selected_bytes += entry.size
                                require(selected_bytes <= max_selected_bytes, "Selected-output byte budget exceeded")
                                target = stage.joinpath(*safe_name(name).parts); target.parent.mkdir(parents=True, exist_ok=True)
                            digest = hashlib.sha256(); count = 0
                            with archive.extractfile(entry) as member, (target.open("xb") if target else contextlib.nullcontext()) as destination:
                                while data := member.read(CHUNK):
                                    digest.update(data); count += len(data)
                                    require(count <= entry.size, "Oversized tar member stream")
                                    if destination is not None:
                                        destination.write(data)
                            require(count == entry.size and digest.hexdigest() == inventory[name], "Checkpoint member checksum/size mismatch")
                            if target:
                                exported[name] = {"sha256": digest.hexdigest(), "bytes": count}
                        # Consume and validate tar padding and the complete gzip footer/CRC.
                        padding = 0
                        while data := archive.fileobj.read(CHUNK):
                            require(not any(data), "Nonzero material after tar end marker")
                            padding += len(data)
                        require(padding >= 512 and padding % 512 == 0, "Incomplete tar end padding")
                while compressed_reader.read(CHUNK):
                    pass
                require(compressed_reader.total == gzip_info.file_size
                        and compressed_reader.hash.hexdigest() == inner_digest, "Complete gzip payload digest/size mismatch")
            require(inventory is not None and seen == set(inventory) | {"checkpoint.json"}
                    and selected <= exported.keys(), "Complete checkpoint inventory mismatch")
        reported = report_checks(stage, prefix, marker, pins, mode)
        save("provider/artifact.json", artifact_raw); save("provider/run.json", run_raw); save("expected-pins.json", pins_raw)
        actual_roots, complete_roots, log_count, facet_count = [], [], 0, 0
        for module in sorted(owned):
            has_log = prefix + "/logs/" + module + ".log" in exported
            facets = sum(prefix + "/strict/" + module.replace(".", "/") + suffix in exported for suffix in FACETS)
            log_count += int(has_log); facet_count += facets
            if has_log or facets:
                actual_roots.append(module)
            if has_log and facets == len(FACETS):
                complete_roots.append(module)
        report = {"schema": "jain-440d-hosted-filtered-checkpoint/v1", "created_unix": time.time(),
            "transport_status": "verified-complete-archive", "proof_acceptance": "not-performed-independent-review-required",
            "mode": mode, "repository": REPOSITORY, "run_id": pins["run_id"], "run_attempt": pins["run_attempt"],
            "artifact_id": pins["artifact_id"], "head_sha": pins["head_sha"], "integration_commit": pins["integration_commit"],
            "owned_source_commit": pins["owned_source_commit"], "outer_zip_sha256": pins["outer_zip_sha256"],
            "outer_zip_bytes": source.size, "inner_gzip_sha256": inner_digest,
            "verified_tar_member_count": len(seen), "verified_tar_member_bytes": member_bytes,
            "range_block_bytes": source.block_size, "range_block_count": len(source.blocks),
            "range_block_hashes_sha256": sha(json.dumps(source.blocks).encode()),
            "read_requests": source.requests, "read_bytes_including_reverification": source.transferred,
            "scope_preset": pins["scope_preset"],
            "intended_owned_roots": sorted(owned), "intended_owned_root_count": len(owned),
            "exported_owned_roots": actual_roots, "exported_owned_root_count": len(actual_roots),
            "complete_owned_roots": complete_roots, "complete_owned_root_count": len(complete_roots),
            "exported_owned_log_count": log_count, "exported_owned_facet_count": facet_count,
            "dependency_binary_bodies_exported": False, "peer_raw_archive_exported": False,
            "selected_bytes": selected_bytes, "exported_files": exported,
            "receiver_sha256": sha(Path(__file__).read_bytes()), **reported}
        report_bytes = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode()
        require(selected_bytes + len(report_bytes) <= max_selected_bytes, "Receiver report exceeds selected-output budget")
        (stage / "receiver-report.json").write_bytes(report_bytes)
        commit_no_replace(stage, output)
        return report
    finally:
        source.close()
        if stage.exists():
            shutil.rmtree(stage)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pins", required=True, type=Path)
    parser.add_argument("--artifact-json", required=True, type=Path)
    parser.add_argument("--run-json", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--zip", type=Path)
    inputs.add_argument("--url-file", type=Path)
    parser.add_argument("--mode", choices=("final", "progress"), default="final")
    parser.add_argument("--max-selected-mib", type=int, default=256)
    args = parser.parse_args()
    try:
        require(1 <= args.max_selected_mib <= 2048, "Invalid selected-output budget")
        report = receive(args.pins, args.artifact_json, args.run_json, args.output,
            local_zip=args.zip, url_file=args.url_file, mode=args.mode,
            max_selected_bytes=args.max_selected_mib * MIB)
        print(json.dumps({k: report[k] for k in ("transport_status", "proof_acceptance", "run_id",
            "actual_gate_root_count", "exported_owned_root_count", "selected_bytes")}, sort_keys=True))
    except Exception as error:
        # HTTP errors are converted at the request boundary so a signed URL is
        # never embedded in an exception, traceback, result, or durable receipt.
        print("Receiver rejected input: " + str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
