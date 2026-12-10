#!/usr/bin/env python3
"""Read one pinned checkpoint; export explicit cache candidates without admission."""
from __future__ import annotations

import argparse
import base64
import gzip
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import urllib.error
import urllib.request
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/composition-native-cache-9bf8"
DONOR_BRANCH = "codex/continuation-level-class-b88d"
SOURCE = "c476fde6f145a6391cf7a0c48a2c9ebbf11cb671"
RUN, ATTEMPT, JOB, ARTIFACT = 48548085484, 1, 149157530811, 16406754858
ZIP_BYTES, INNER_BYTES, MEMBERS = 3815951604, 3815951246, 106115
ZIP_SHA = "7d1f280b28bdb7e7e0c5f1e79f895c074e99da1a87e38f7b396e446a7b4333c8"
INNER_SHA = "6202547140dc1989e8c2e29ec0187b9631ea6e52833067b70516ff13b2de49b8"
ABI = "46bc52e7df9951794fac271d46a5013a"
PREFIX = "cache/" + ABI + "/"
CHUNK = 1024 * 1024
HEX = re.compile(r"[0-9a-f]{64}")
FACETS = (".olean", ".olean.server", ".olean.private", ".ilean", ".ir", ".ir.sig")
ACCEPTANCE = "transport-only-unadmitted-historical-inputs-no-proof-acceptance"
ROOT = Path(__file__).resolve().parent.parent.parent.parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def safe_name(name):
    p = PurePosixPath(name)
    require(p.parts and not p.is_absolute() and ".." not in p.parts and
            p.as_posix() == name and "\\" not in name, "Unsafe archive member")
    return p


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args):
        return None


class HTTPSRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, new_url):
        require(new_url.startswith("https://"), "Non-HTTPS storage redirect")
        return super().redirect_request(request, response, code, message, headers, new_url)


class GitHub:
    def __init__(self):
        self.token = os.environ["GITHUB_TOKEN"]
        self.opener = urllib.request.build_opener(NoRedirect())

    def request(self, relative):
        require(relative.startswith("repos/" + REPO + "/") and
                "://" not in relative and ".." not in relative, "Unapproved GitHub path")
        return urllib.request.Request("https://api.github.com/" + relative, headers={
            "Authorization": "Bearer " + self.token,
            "Accept": "application/vnd.github+json", "Accept-Encoding": "identity",
            "X-GitHub-Api-Version": "2022-11-28"}, method="GET")

    def json(self, relative):
        with self.opener.open(self.request(relative), timeout=45) as response:
            data = response.read(32 * CHUNK + 1)
        require(len(data) <= 32 * CHUNK, "Oversized API response")
        return json.loads(data)

    def signed_location(self, relative):
        try:
            response = self.opener.open(self.request(relative), timeout=45)
        except urllib.error.HTTPError as error:
            require(error.code in (301, 302, 303, 307, 308), "Expected storage redirect")
            location = error.headers.get("Location", "")
            error.close()
        else:
            response.close()
            raise ValueError("Expected explicit storage redirect")
        require(location.startswith("https://"), "Storage redirect must use HTTPS")
        return location


def download(url, path, maximum, expected_size=None, expected_sha=None):
    # This opener never has the GitHub Authorization header.
    require(url.startswith("https://"), "Download must use HTTPS")
    opener = urllib.request.build_opener(HTTPSRedirect())
    h, count = hashlib.sha256(), 0
    with opener.open(urllib.request.Request(url, headers={"Accept-Encoding": "identity"}),
                     timeout=60) as response, path.open("xb") as output:
        while data := response.read(CHUNK):
            count += len(data)
            require(count <= maximum, "Download exceeds explicit byte budget")
            h.update(data)
            output.write(data)
    require(expected_size is None or count == expected_size, "Downloaded size differs")
    require(expected_sha is None or h.hexdigest() == expected_sha, "Downloaded hash differs")


def validate_allowlist(value):
    rows = value["project_missing_modules"] + value["package_missing_modules"]
    require(len(value["project_missing_modules"]) == 260 and
            len(value["package_missing_modules"]) == 105, "Allowlist scope changed")
    result = {}
    for row in rows:
        module = row["module"]
        require(re.fullmatch(r"(?:JainFirst|TauCeti|Mathlib)(?:\.[A-Za-z_][A-Za-z_0-9']*)+",
                             module) and module not in result, "Invalid or repeated module")
        source = row["source_git_blob"]
        require(re.fullmatch(r"[0-9a-f]{40}", source), "Missing exact source blob")
        package = row.get("package")
        service = "jain_first" if module.startswith("JainFirst.") else package
        require(service in ("jain_first", "TauCeti", "mathlib"), "Unapproved package")
        require(row["requested_facets"] == list(FACETS), "Facet allowlist changed")
        stem = (".lake/build/lib/lean/" if service == "jain_first" else
                f".lake/packages/{service}/.lake/build/lib/lean/") + module.replace(".", "/")
        require(row["native_stem"] == stem, "Native module path differs")
        result[module] = {**row, "service": service}
    return result


def verify_self(configuration, path):
    require(os.environ.get("GITHUB_ACTIONS") == "true" and
            os.environ.get("GITHUB_REPOSITORY") == REPO and
            os.environ.get("GITHUB_EVENT_NAME") == "push" and
            os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH,
            "Wrong collector repository/event/branch")
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    require(commit == os.environ.get("GITHUB_SHA") == os.environ.get("GITHUB_WORKFLOW_SHA"),
            "Collector checkout differs from executed workflow")
    for name, expected in {**configuration["pinned_files"], **configuration["controls"]}.items():
        safe_name(name)
        source = ROOT / name
        require(source.is_file() and not source.is_symlink() and digest(source) == expected,
                "Reviewed collector/control bytes changed")
        committed = subprocess.check_output(["git", "show", commit + ":" + name], cwd=ROOT)
        require(hashlib.sha256(committed).hexdigest() == expected, "Uncommitted helper/control")
    relative = path.relative_to(ROOT).as_posix()
    require(subprocess.check_output(["git", "show", commit + ":" + relative], cwd=ROOT)
            == path.read_bytes(), "Uncommitted collector configuration")
    return commit


def verify_provider(run, jobs, artifact, transcript):
    require(run["id"] == RUN and run["run_attempt"] == ATTEMPT and
            run["head_sha"] == SOURCE and run["head_branch"] == DONOR_BRANCH and
            run["repository"]["full_name"] == REPO and run["head_repository"]["full_name"] == REPO and
            run["event"] == "workflow_dispatch" and run["path"] == ".github/workflows/lean-ci.yml" and
            run["status"] == "completed", "Wrong or incomplete donor run")
    require(jobs["total_count"] == len(jobs["jobs"]) == 1, "Unexpected donor job list")
    job = jobs["jobs"][0]
    require(job["id"] == JOB and job["name"] == "lean" and job["run_id"] == RUN and
            job["status"] == "completed", "Wrong or incomplete donor job")
    require(artifact["id"] == ARTIFACT and not artifact["expired"] and
            artifact["name"] == "lean-checkpoint-1" and artifact["size_in_bytes"] == ZIP_BYTES and
            artifact["digest"] == "sha256:" + ZIP_SHA and
            artifact["workflow_run"]["id"] == RUN and
            artifact["workflow_run"]["head_sha"] == SOURCE, "Wrong donor artifact")
    lines = [re.sub(r"^\d{4}-\d\d-\d\dT[^ ]+ ", "", s) for s in transcript.splitlines()]
    sources = [lines[i + 1].strip() for i, line in enumerate(lines[:-1])
               if "git log -1 --format=%H" in line]
    require(sources == [SOURCE], "Donor transcript checkout differs")
    packs, zips = [], []
    for line in lines:
        match = re.search(r"SHA256 digest of uploaded artifact zip is ([0-9a-f]{64})", line)
        if match:
            zips.append(match.group(1))
        if line.startswith("{"):
            try:
                value = json.loads(line)
            except json.JSONDecodeError:
                continue
            if str(value.get("archive", "")).endswith("/.lean-ci/checkpoint.tar.gz"):
                packs.append(value)
    require(len(packs) == 1 and packs[0]["sha256"] == INNER_SHA and
            packs[0]["bytes"] == INNER_BYTES and packs[0]["files"] == MEMBERS and zips == [ZIP_SHA],
            "Donor transcript checkpoint/upload differs")


class HashReader:
    def __init__(self, stream):
        self.stream, self.hash, self.count = stream, hashlib.sha256(), 0

    def read(self, size=-1):
        data = self.stream.read(CHUNK if size < 0 else size)
        self.hash.update(data)
        self.count += len(data)
        return data


def pass_archive(outer, identity, visitor):
    with zipfile.ZipFile(outer) as archive:
        entries = archive.infolist()
        require(len(entries) == 2 and {e.filename for e in entries} ==
                {"checkpoint.tar.gz", "checkpoint.sha256"}, "Unexpected outer ZIP inventory")
        require(all(not e.is_dir() and not stat.S_ISLNK(e.external_attr >> 16) and
                    not e.flag_bits & 1 for e in entries), "Invalid ZIP member type")
        require(archive.getinfo("checkpoint.sha256").file_size < 1024 and
                archive.read("checkpoint.sha256").decode("ascii").split() ==
                [INNER_SHA, "checkpoint.tar.gz"], "Wrong inner checksum file")
        require(archive.getinfo("checkpoint.tar.gz").file_size == INNER_BYTES, "Wrong inner size")
        with archive.open("checkpoint.tar.gz") as stream:
            hashed = HashReader(stream)
            with tarfile.open(fileobj=hashed, mode="r|gz") as tar:
                iterator = iter(tar)
                first = next(iterator)
                require(first.name == "checkpoint.json" and first.isfile() and first.size < 32 * CHUNK,
                        "Expected bounded first checkpoint marker")
                marker_bytes = tar.extractfile(first).read()
                marker = json.loads(marker_bytes)
                expected = marker["files_sha256"]
                require(marker["schema"] == "jain-lean-checkpoint-v1" and
                        marker["identity"] == identity and marker["source_commit"] == SOURCE and
                        marker["acceptance"] == "cache-and-progress-only", "Checkpoint identity differs")
                require(marker["producer"] == {
                    "GITHUB_REPOSITORY": REPO, "GITHUB_RUN_ID": str(RUN),
                    "GITHUB_RUN_ATTEMPT": str(ATTEMPT), "GITHUB_WORKFLOW_SHA": SOURCE,
                    "GITHUB_EVENT_NAME": "workflow_dispatch", "GITHUB_SHA": SOURCE},
                    "Checkpoint producer differs")
                require(isinstance(expected, dict) and len(expected) == MEMBERS and
                        "checkpoint.json" not in expected and
                        all(HEX.fullmatch(v) for v in expected.values()), "Wrong marker inventory")
                seen, total = set(), 0
                for member in iterator:
                    path = safe_name(member.name)
                    require(member.isfile() and member.name not in seen and member.name in expected and
                            (member.name.startswith(PREFIX) or path.parts[0] == "runs"),
                            "Invalid, duplicate or unlisted checkpoint member")
                    seen.add(member.name)
                    total += member.size
                    require(0 <= member.size <= 2 * 1024**3 and total <= 64 * 1024**3,
                            "Member/unpacked checkpoint exceeds budget")
                    visitor(member.name, member.size, tar.extractfile(member), expected[member.name])
            while hashed.read(CHUNK):
                pass
            require(hashed.count == INNER_BYTES and hashed.hash.hexdigest() == INNER_SHA,
                    "Whole inner checkpoint digest differs")
            require(seen == set(expected), "Incomplete checkpoint inventory")
    return marker_bytes


def read_bounded(stream, size, maximum, expected):
    require(size <= maximum, "Selected metadata exceeds budget")
    data = stream.read(maximum + 1)
    require(len(data) == size and hashlib.sha256(data).hexdigest() == expected,
            "Selected metadata size/hash differs")
    return data


def recipe_artifacts(value):
    require(value["schemaVersion"] == "2026-02-25", "Unexpected Lake recipe schema")
    data = value["data"]
    require(isinstance(data["o"], list) and len(data["o"]) == 3 and data.get("m") is True,
            "Incomplete module recipe")
    names = [*data["o"], data["i"], data["r"], data["rs"], data["c"]]
    for name, suffix in zip(names, (*FACETS[:3], FACETS[3], FACETS[4], FACETS[5], ".c")):
        require(re.fullmatch(r"[0-9a-f]{16}" + re.escape(suffix), name), "Invalid recipe artifact")
    return names


def select_candidates(outer, identity, allow, output):
    recipes, ileans = {}, {}

    def inspect(name, size, stream, expected):
        if name.startswith(PREFIX + "artifacts/") and name.endswith(".ilean"):
            value = json.loads(read_bounded(stream, size, 32 * CHUNK, expected))
            module = value.get("module")
            if module in allow:
                ileans[PurePosixPath(name).name] = module
        elif any(name.startswith(PREFIX + "outputs/" + service + "/")
                 for service in ("jain_first", "mathlib", "TauCeti")) and name.endswith(".json"):
            recipes[name] = read_bounded(stream, size, 64 * 1024, expected)
            require(sum(map(len, recipes.values())) <= 64 * CHUNK, "Recipe index exceeds budget")

    marker = pass_archive(outer, identity, inspect)
    save(output / "checkpoint.json", marker)
    chosen, wanted, modules = {}, set(), set()
    for name, data in recipes.items():
        value = json.loads(data)
        module = ileans.get(value.get("data", {}).get("i"))
        if module not in allow:
            continue
        require(name.startswith(PREFIX + "outputs/" + allow[module]["service"] + "/"),
                "ILean module and recipe service differ")
        artifacts = recipe_artifacts(value)
        chosen[name] = {"module": module, "artifacts": [PREFIX + "artifacts/" + x for x in artifacts],
                        "source_git_blob": allow[module]["source_git_blob"]}
        wanted.add(name)
        wanted.update(chosen[name]["artifacts"])
        modules.add(module)
    require(chosen and len(chosen) <= 4 * len(allow), "Empty or excessive candidate selection")
    expected = json.loads(marker)["files_sha256"]
    require(wanted <= set(expected), "Candidate descriptor references absent artifacts")
    print(json.dumps({"pass_one_verified": True, "candidate_modules": len(modules),
                      "missing_modules": len(set(allow) - modules), "selected_members": len(wanted)}), flush=True)
    saved, total = {}, 0

    def retain(name, size, stream, sha):
        nonlocal total
        if name not in wanted:
            return
        total += size
        require(total <= 2 * 1024**3, "Selected files exceed 2 GiB budget")
        path = output.joinpath(*safe_name(name).parts)
        path.parent.mkdir(parents=True, exist_ok=True)
        h, received = hashlib.sha256(), 0
        with path.open("xb") as target:
            while data := stream.read(CHUNK):
                received += len(data)
                require(received <= size, "Selected member overflow")
                h.update(data)
                target.write(data)
        require(received == size and h.hexdigest() == sha, "Selected member digest differs")
        saved[name] = {"bytes": size, "sha256": sha}

    second_marker = pass_archive(outer, identity, retain)
    require(marker == second_marker and set(saved) == wanted, "Two-pass selection differs")
    result = {"acceptance": ACCEPTANCE, "checkpoint_sha256": INNER_SHA,
              "checkpoint_files": MEMBERS, "archive_verified_passes": 2,
              "allowlisted_modules": sorted(allow), "selected_modules": sorted(modules),
              "missing_modules": sorted(set(allow) - modules), "recipes": chosen,
              "members": saved, "selected_uncompressed_bytes": total,
              "discarded_member_hashes_individually_recomputed": False}
    save(output / "selection.json", encode(result))
    return result


def package(output, upload):
    upload.mkdir()
    archive_path = upload / "selected-cache.tar.gz"
    with tarfile.open(archive_path, "w:gz", compresslevel=6) as archive:
        for path in sorted(output.rglob("*")):
            require(not path.is_symlink(), "No links in selected packet")
            if path.is_file():
                archive.add(path, arcname=path.relative_to(output).as_posix(), recursive=False)
    require(archive_path.stat().st_size <= 1024 * CHUNK, "Packet exceeds 1 GiB transfer budget")
    manifest = {"acceptance": ACCEPTANCE, "archive_sha256": digest(archive_path),
                "archive_bytes": archive_path.stat().st_size, "parts": []}
    with archive_path.open("rb") as stream:
        for number in range(32):
            data = stream.read(32 * CHUNK)
            if not data:
                break
            name = f"part-{number:03d}"
            save(upload / name, data)
            manifest["parts"].append({"name": name, "bytes": len(data),
                                      "sha256": hashlib.sha256(data).hexdigest()})
        require(not stream.read(1), "Too many transfer parts")
    save(upload / "manifest.json", encode(manifest))
    archive_path.unlink()
    return manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", required=True, type=Path)
    parser.add_argument("--state", required=True, type=Path)
    args = parser.parse_args()
    config_path = args.config.resolve()
    config = json.loads(config_path.read_text())
    own_commit = verify_self(config, config_path)
    allow = validate_allowlist(json.loads((ROOT / config["allowlist_path"]).read_text()))
    identity = json.loads((ROOT / config["identity_path"]).read_text())
    require(hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()[:32] == ABI,
            "Expected identity has different compatibility key")
    state = args.state.resolve()
    require(not state.exists(), "Use a fresh collector state")
    require(shutil.disk_usage(state.parent).free > ZIP_BYTES + 4 * 1024**3,
            "Insufficient hosted disk capacity")
    state.mkdir()
    output = state / "selected"
    output.mkdir()
    provenance = output / "provenance"
    provenance.mkdir()
    save(output / "INCOMPLETE", b"Transport not yet verified.\n")
    github, api = GitHub(), "repos/" + REPO
    run = github.json(api + f"/actions/runs/{RUN}")
    jobs = github.json(api + f"/actions/runs/{RUN}/attempts/{ATTEMPT}/jobs?per_page=100")
    artifact = github.json(api + f"/actions/artifacts/{ARTIFACT}")
    download(github.signed_location(api + f"/actions/jobs/{JOB}/logs"),
             provenance / "job.log", 32 * CHUNK)
    verify_provider(run, jobs, artifact, (provenance / "job.log").read_text())
    for name, value in (("run.json", run), ("jobs.json", jobs), ("artifact.json", artifact)):
        save(provenance / name, encode(value))
    for relative, expected in config["controls"].items():
        value = github.json(api + "/contents/" + relative + "?ref=" + SOURCE)
        require(value["encoding"] == "base64", "Unexpected original control encoding")
        data = base64.b64decode(value["content"])
        require(hashlib.sha256(data).hexdigest() == expected, "Donor standard controls changed")
        save(provenance / "original-controls" / relative, data)
    for relative in config["pinned_files"]:
        save(provenance / "collector-controls" / relative, (ROOT / relative).read_bytes())
    save(provenance / "configuration.json", config_path.read_bytes())
    save(provenance / "collector-producer.json", encode({"source_commit": own_commit,
        "producer": {key: os.environ.get(key) for key in (
            "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_WORKFLOW_SHA",
            "GITHUB_SHA", "GITHUB_REF", "GITHUB_EVENT_NAME")}, "acceptance": ACCEPTANCE}))
    outer = state / "checkpoint.zip"
    download(github.signed_location(api + f"/actions/artifacts/{ARTIFACT}/zip"),
             outer, ZIP_BYTES, ZIP_BYTES, ZIP_SHA)
    print(json.dumps({"outer_zip_verified": ZIP_SHA, "bytes": ZIP_BYTES}), flush=True)
    result = select_candidates(outer, identity, allow, output)
    outer.unlink()
    (output / "INCOMPLETE").unlink()
    manifest = package(output, state / "upload")
    print(json.dumps({"archive_sha256": manifest["archive_sha256"],
                      "archive_bytes": manifest["archive_bytes"], "parts": len(manifest["parts"]),
                      "selected_modules": len(result["selected_modules"]), "acceptance": ACCEPTANCE}),
          flush=True)


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        message = re.sub(r"https?://\S+", "[redacted URL]", str(error))
        print(json.dumps({"status": "collector-failed", "error": type(error).__name__,
                          "message": message}), file=sys.stderr)
        raise SystemExit(1)
