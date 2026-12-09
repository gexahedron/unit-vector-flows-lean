#!/usr/bin/env python3
"""Materialize exact compact inputs, then run the pinned compact-audit verifier.

Compression and part reassembly provide byte transport only. The frozen
reviewer remains solely responsible for all source/compiler/audit acceptance.
"""
from __future__ import annotations
import argparse
import gzip
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tempfile

MIB = 1024 * 1024
MAX_STORED = 191 * 1024
PART_BYTES = 128 * 1024
PROOF = "64249185c6924e54ab153103e1688ec4a5a0ea0d"
CONTROLLER = "744c6536cb06e1efc184e710bc6bf053339de66e"
PINNED = {'contract-review/audit-format-source-review.json': 'c9fb33e5583724db51618d1c652eccbf0716a4057068d270a3b1a669fd2ec750', 'contract-review/audit-scope-review.md': 'b0f27b121f55457931891dd531af685602e8f518e5bfdb714ef503c96d6ffa27', 'contract-review/blueprint-status-review.md': 'efa2f5a9ed801cd377997aecab0ed67bcce93dbfd98447cf0bca7a21f8f30091', 'contract-review/manuscript-review.md': '96b86d0424b00ccf68c9521b6c8de98c1a88071c7869f6f9b70503e37208ecc8', 'contract-review/original-action.json': '05e4ae73cdfff0bdf8a157b05c86d8d26aee9150635c0d7f8aa396b45e0848f2', 'contract-review/source-provenance.json': '6a7fa7c9d90a3715ba5affce988829b4e207da02b055ccd8329eae04388e60a7', 'contract-review/source-review.md': 'bd96172f19ea1fcf66d90bf8bac209e6253419fa6638ef53ff108ab9cb960c54', 'controller/.github/workflows/autonomous-weights-cached-check-6c82.yml': '161af29941accbe9998bd2dc04fe7a47e559d2f3d9a1cac1fc00ba16e1a803fa', 'controller/tools/lean/autonomous_weights_cached_check_6c82.py': 'f7856160d43309030e08bab8f8abe058acb2e671caee0acb05707052c7949877', 'diagnostics/quiet-48212077138/inner-inventory.json': '4c8962fa9a62dc31298e8e4e3ed8b5902787bbc1fd4380cc8cb765f784343c63', 'diagnostics/quiet-48212077138/measurement-report.json': '9fad4b1cc3b24d16aa7834bc75d7eddf74c0692c265998a29735a5d6880923f2', 'diagnostics/quiet-48212077138/outer-inventory.json': 'f10e8a60d54e7ff7e0cbae9331ed5a0534a69a0a38979cad72e3201d5ada2a9e', 'diagnostics/warm-48218742406/reviewer.py': 'cba2588998ec94ff723f5f0f85c692596f0936f8e898df95c3d62e256fd377b6', 'diagnostics/warm-48218742406/source-binding-review.json': 'cc4cf2f12cc48cbfcdc6f19e38b219f0b52fc3355be9814e469b24e969b28af6', 'primary/commit.json': '637299b3834d34813c3e18e55a7dcaea4734b4fb946b4d45723e3864187f3f04', 'primary/source-files.json': '182446d4502f15977a4ae89ddfa71bb4d12e98a9d520124a3a88cea81cad1e4d', 'reviewers/audit-format/audit-erase-indent-source-review.json': 'c9fb33e5583724db51618d1c652eccbf0716a4057068d270a3b1a669fd2ec750', 'reviewers/audit-format/audit-erase-indent-source-review.md': '8de38a4ecf3c70e9950f936ef15fbcbb6c9453f33b3cbc08e5307b93c740576a', 'reviewers/audit-format/audit-erase-indent.patch': 'e46208d16a664383cb19846e8cee4d14e8242db24f87ea20a5a36f80656fd91d', 'reviewers/base-review-compact.py': '3d69f4fa269ac74c51b0f31ec192c1293abcdcc363c005e84eff737b5c2e90df', 'reviewers/direct-checkpoint-review-compact.py': '59539f1213f1c23c6139484901eb45a0e0d0caecc2568c8024a816db10d67879', 'reviewers/existing-source-closure.json': 'e0e68a30b76d041d04ee58706d9181b367a1157d04de7d89d08af25736ecc1e8', 'reviewers/history/base-review.py': 'dc33b7f21dccb658f5073f3561e47bd28d743436e1c5281b2ac220be83e2f9a7', 'reviewers/history/direct-checkpoint-review-512MiB.py': '90ffb5cdba3ad803dcf2d8485ba186ec40cf83c47bdbd545e7493559980e9fb2', 'reviewers/history/direct-checkpoint-review-quiet.py': 'a34efe02f283c734e0c927dfc338397dc34416389fb49a37a725f04d1947ccca', 'reviewers/history/independent-checker-source-review.json': 'f75a7e4b41f96a44a99fbd8a6748bb65b88e670034fb9be671baa05db5736d46', 'reviewers/independent-checker-source-review.json': 'e0edb41cacbf3828752580d9e459bd5fd200b358b3550dc21d58f052094b0232', 'reviewers/new-owned-source-deps.json': 'a3a602c92c8872a76615f2c6b49817abc8f9447177f09d6e0d32f8a2b2d52623', 'reviewers/public-provenance-algorithm.yml': 'b8196f04e7474f980c361b83aa2fb4828889a84beea504baaee623befaeb5f54', 'reviewers/public-provenance-reconstruction.json': 'ae2615259e49765c4c039881e423863a3d63635fb148387a5112f8e61690e3bc', 'reviewers/resource-review/actual-642/inner-inventory.json': 'b853b1a3959c488447f9551b6c915007b0f6fa9f9e3c419b695d24ce439c4b4e', 'reviewers/resource-review/actual-642/measure_packet.py': 'eeaebbaed77268ffa10c7121815ffe9c6ba41b3f34e246a50210a53bcd5a1aaf', 'reviewers/resource-review/actual-642/measurement-report.json': '722488993f8b7052bf8607e580983f5372ad9153327599fda3cda5671a002a29', 'reviewers/resource-review/actual-642/outer-inventory.json': '7820ef1ec0ef0556d6abcc77810f577b7ac3ef80adeab74e386da1b2be5be03b', 'reviewers/resource-review/independent-resource-review.json': '86250a72fb64305c256b5fc7ecb6a3f39aea19585e4d7006573b2169d45cd897', 'reviewers/resource-review/resource-change-review.json': '03e51f2f41191e69a1f8a1a54c230897f22c40b692e70b7db65bacb2bbf064e2', 'reviewers/resource-review/resource-only.patch': '3b7bdbfd11ddfac981745ae121941a703568508e9f45d6232c6dc4120f97dce1', 'reviewers/source-preservation.json': 'b43e96192a1dcb4bb8a40786e11bb6d5949a314de9986a98d6d7c8a17125a81d', 'reviewers/source-review/REVIEW.md': 'abc09d0a0c54aa6b406847f4f9a7f0fa5e737156858942ffd106481abacefa04', 'reviewers/source-review/base-review-compact.patch': 'e996c2e8bb363ac498778c690ac5317ae383ba7dcefc43a95d64c88376af1183', 'reviewers/source-review/direct-checkpoint-review-compact.bound.patch': 'fb7460a3f9e56fbba9cc4ac25bf5d3984c6fc902c3bb2b05ba3f725cf87e324e', 'reviewers/source-review/header-transfer-primary-sources.json': '9ff719dfe501ee9f2b065350b493ca92decb35c5ae6570dc7bc1b4c5b7314bb0', 'reviewers/source-review/release-binding-review.json': '17d583692d82cf3bb493705366089c4b2b7c5854ee5b01b665c308d886721a88', 'reviewers/source-review/source-review.json': '08172c05554623dea1e702ebd3622ac5a4ce223c822f0f9d467066881e456ef8'}
DYNAMIC = {"primary/run.json", "primary/jobs.json", "primary/artifact.json", "primary/job.log", "raw/provider-compact.zip"}
OTHER = {"verification.json", "source-sparse-patterns.txt", "REPLAY.md", "replay.py", "package_inputs.py"}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(path):
    with Path(path).open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()

def pairs(items):
    value = {}
    for key, item in items:
        require(key not in value, "Duplicate JSON key: " + key)
        value[key] = item
    return value

def local_file(root, name):
    path = PurePosixPath(name)
    require(name and len(name) <= 1024 and not path.is_absolute() and path.as_posix() == name
            and all(x not in {"", ".", ".."} for x in path.parts) and "\\" not in name
            and not any(ord(x) < 32 for x in name), "Noncanonical stored path")
    value = root
    for part in path.parts:
        value /= part
        require(not value.is_symlink(), "Symlink in stored input path")
    require(value.is_file(), "Missing stored input: " + name)
    return value

def decoded_limit(name):
    return 513 * MIB if name == "raw/provider-compact.zip" else 96 * MIB if name == "primary/job.log" else 32 * MIB

def materialize_one(root, destination, name, entry):
    require(name in set(PINNED) | DYNAMIC | OTHER, "Unexpected logical input")
    require(entry["state"] == "ready", "Input is still pending: " + name)
    expected, parts = entry["decoded"], entry["storage"]
    size, sha = expected["bytes"], expected["sha256"]
    require(type(size) is int and 0 <= size <= decoded_limit(name)
            and isinstance(sha, str) and re.fullmatch("[0-9a-f]{64}", sha), "Invalid decoded size/hash")
    if name in PINNED:
        require(sha == PINNED[name], "Frozen logical input hash changed: " + name)
    codec = entry["encoding"]
    require(codec in {"identity", "gzip"} and isinstance(parts, list) and 1 <= len(parts) <= 4104,
            "Unsupported encoding or part count")
    split = codec == "identity" and name == "raw/provider-compact.zip" and size > MAX_STORED
    require((not split and len(parts) == 1) or (split and len(parts) == (size + PART_BYTES - 1) // PART_BYTES),
            "Unexpected number of storage parts")
    sources = []
    for i, part in enumerate(parts):
        wanted = name + (f".part-{i:05d}" if split else ".gz" if codec == "gzip" else "")
        require(part["path"] == wanted and type(part["bytes"]) is int
                and 0 <= part["bytes"] <= MAX_STORED
                and isinstance(part["sha256"], str) and re.fullmatch("[0-9a-f]{64}", part["sha256"]),
                "Storage path/order/size/hash differs")
        if split:
            require(part["bytes"] == min(PART_BYTES, size - i * PART_BYTES), "Incorrect part boundary")
        source = local_file(root, part["path"])
        require(source.stat().st_size == part["bytes"] and digest(source) == part["sha256"],
                "Stored part bytes differ: " + part["path"])
        sources.append(source)
    target = destination / name
    target.parent.mkdir(parents=True, exist_ok=True)
    total, actual = 0, hashlib.sha256()
    with target.open("xb") as output:
        for source in sources:
            opener = gzip.open if codec == "gzip" else open
            with opener(source, "rb") as decoded:
                while block := decoded.read(min(MIB, size - total + 1)):
                    total += len(block)
                    require(total <= size, "Decoded bytes exceed the declared bound")
                    actual.update(block)
                    output.write(block)
    require(total == size and actual.hexdigest() == sha, "Decoded original bytes differ: " + name)
    return target

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--work-dir", type=Path, help="External temporary materialization parent; defaults to report parent")
    parser.add_argument("--preflight", action="store_true")
    parser.add_argument("--show-command", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    try:
        require(sys.version_info >= (3, 11), "Python 3.11 or newer is required")
        repo, report = args.repo.resolve(strict=True), args.report.resolve()
        output = args.output.resolve() if args.output is not None else None
        require(args.preflight or output is not None, "Full replay requires --output")
        work = (args.work_dir or report.parent).resolve()
        for path in [report, work] + ([output] if output is not None else []):
            require(not path.is_relative_to(root) and not path.is_relative_to(repo),
                    "Materialization, output and report must be external to bundle and source")
        require(not report.exists() and (output is None or not output.exists()), "Output/report already exists")
        require(output is None or not work.is_relative_to(output), "Temporary parent must not lie inside the future output")
        manifest_path = local_file(root, "packet-inventory.json")
        require(manifest_path.stat().st_size <= MAX_STORED, "Manifest exceeds the bounded publication size")
        manifest = json.loads(manifest_path.read_text(), object_pairs_hook=pairs)
        require(manifest["schema"] == "jain-6c82-compact-publication/v3" and manifest["proof_commit"] == PROOF
                and manifest["producer"]["commit"] == CONTROLLER, "Manifest release identity differs")
        entries = manifest["files"]
        require(set(entries) <= set(PINNED) | DYNAMIC | OTHER, "Unexpected logical manifest input")
        needed = set(PINNED) | (set() if args.preflight else DYNAMIC)
        require(needed <= set(entries), "Required original input missing from manifest")
        work.mkdir(parents=True, exist_ok=True)
        total = 0
        for name in needed:
            entry = entries[name]
            require(entry["state"] == "ready" and type(entry["decoded"]["bytes"]) is int
                    and 0 <= entry["decoded"]["bytes"] <= decoded_limit(name), "Pending/oversize decoded input")
            total += entry["decoded"]["bytes"]
        require(shutil.disk_usage(work).free >= total + 64 * MIB, "Insufficient external materialization space")
        with tempfile.TemporaryDirectory(prefix="jain-6c82-decoded-", dir=work) as temporary:
            decoded = Path(temporary)
            for name in sorted(needed):
                materialize_one(root, decoded, name, entries[name])
            command = [sys.executable, str(decoded / "reviewers/direct-checkpoint-review-compact.py"),
                "--repo", str(repo), "--primary", str(decoded / "primary"),
                "--controller-source", str(decoded / "controller"), "--zip", str(decoded / "raw/provider-compact.zip"),
                "--base-reviewer", str(decoded / "reviewers/base-review-compact.py"),
                "--source-preservation", str(decoded / "reviewers/source-preservation.json"),
                "--closure", str(decoded / "reviewers/existing-source-closure.json"),
                "--new-source-deps", str(decoded / "reviewers/new-owned-source-deps.json"), "--report", str(report)]
            if output is not None:
                command += ["--output", str(output)]
            if args.preflight:
                command += ["--preflight"]
            if args.show_command:
                print(json.dumps({"mode": "argument-preview-only", "accepted": False, "argv": command}, indent=2))
                return 0
            return subprocess.run(command, check=False).returncode
    except Exception as error:
        print(json.dumps({"accepted": False, "status": "transport-materialization-failed",
                          "error": type(error).__name__ + ": " + str(error)}), file=sys.stderr)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
