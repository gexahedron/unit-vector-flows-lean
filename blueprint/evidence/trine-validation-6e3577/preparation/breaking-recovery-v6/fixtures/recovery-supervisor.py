#!/usr/bin/env python3
"""Owned bounded transport/supervision for unchanged original breaking proofs.

Cache and checkpoint success never constitute mathematical acceptance.
The original source/controller/strict roots remain byte-pinned and unchanged.
"""
from __future__ import annotations

import argparse
import contextlib
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import signal
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
import uuid
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/trine-breaking-recovery-20261208-6e3577"
WORKFLOW = ".github/workflows/trine-breaking-recovery-6e3577.yml"
SOURCE = "46f2574f762ab1a9e8383428955e9bc66b640f3f"
BASE = "49007d9d917813ecb02bab076f95806765472c1f"
ABI = "46bc52e7df9951794fac271d46a5013a"
CONTROLLER = "ci/lean/validate_trine_breaking_6e3577.py"
MANIFEST = "ci/lean/contributions/trine-index-two-breaking-20261207-6e3577.json"
PREFIX = "JainFirst.Unconditional.NativeTrineIndexTwoBreaking."
ROOTS = [PREFIX + x for x in ("Isolation", "Profiles", "Breaking", "Audit", "Check")]
PINS = {
    "tools/lean/ci.py": "058834b6314028acea11e6f29a29b2f91796624c0554d73260ab5860d90f5b41",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    CONTROLLER: "b3c828d27c1401b67c8c53d1a9e51ed7df9dbb553d011d1005d8cac5d3555a31",
    MANIFEST: "57d24fcf0d63c3f8da7633f59de19b302252725281a025324a01a43cb002627f",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
}
BOOTSTRAP = {
    "run": 48001912261,
    "attempt": 1,
    "job": 147272579150,
    "workflow": ".github/workflows/lean-ci.yml",
    "event": "pull_request",
    "head": "866934f2d22117f2f5c0f52965ba0965cc8ab443",
    "source": "f6b17063ff645c9112cb111a302ff540bdd42430",
    "artifact": 16142574952,
    "artifact_name": "lean-checkpoint-1",
    "artifact_bytes": 2773478243,
    "artifact_sha256": "eebbb9c840cd7a2173a44ba734e18195e1ccc21a9ba859e4404ce39e0d2bfa0e",
    "checkpoint_bytes": 2773477885,
    "checkpoint_sha256": "c4f16cca01adaf4632107077f772b47813eaf0a7c570402cedd3334c371b3fa4",
    "checkpoint_files": 83011,
}
REPO = Path.cwd().resolve()
STATE = REPO / ".lean-ci"
RECORDS = STATE / "recovery-6e3577"
EVIDENCE = STATE / "evidence-6e3577"
TAG_VARIABLE = "JAIN_TRINE_RECOVERY_PROCESS_TAG"
TAG_PATTERN = re.compile(r"6e3577:[0-9]+:[0-9]+:(?:incremental|fresh|selftest):[0-9a-f]{32}")
COMPILE_SECONDS = 255 * 60
DEPENDENCY_SECONDS = 225 * 60


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    pending = path.with_name(path.name + ".tmp")
    pending.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    pending.replace(path)


def read(path):
    return json.loads(Path(path).read_text())


def output(args):
    return subprocess.check_output(args, cwd=REPO, text=True).strip()


def api(path):
    return json.loads(output(["gh", "api", f"repos/{REPOSITORY}/{path}"]))


def common():
    spec = importlib.util.spec_from_file_location("trine_recovery_common", REPO / "tools/lean/ci.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def source_guard():
    if output(["git", "rev-parse", "HEAD"]) != SOURCE:
        raise ValueError("Proof checkout differs from immutable original source")
    for name, expected in PINS.items():
        if digest(REPO / name) != expected:
            raise ValueError(f"Immutable source/control/config pin mismatch: {name}")
    contribution = read(REPO / MANIFEST)
    if set(contribution["roots"] + contribution["audits"]) != set(ROOTS):
        raise ValueError("Original five implementation/audit/Check roots changed")
    subprocess.run(["git", "diff", "HEAD", "--exit-code"], cwd=REPO, check=True)


def env_identity():
    run = os.environ["GITHUB_RUN_ID"]
    attempt = os.environ["GITHUB_RUN_ATTEMPT"]
    if not run.isdigit() or not attempt.isdigit():
        raise ValueError("Invalid run identity")
    return run, attempt


def termination(signum, _frame):
    raise SystemExit(128 + signum)


def process_identity(pid):
    p = Path("/proc") / str(pid)
    try:
        # Nondumpable tasks may have root-owned proc directories. The status UID
        # fields, not directory ownership, determine whether a task is ours.
        status = (p / "status").read_text()
        uid_line = next(line for line in status.splitlines() if line.startswith("Uid:"))
        uids = [int(value) for value in uid_line.split()[1:]]
        if len(uids) != 4:
            raise ValueError(f"Invalid process UID metadata for PID {pid}")
        if os.getuid() not in uids:
            return None
        value = (p / "stat").read_text()
        fields = value[value.rfind(")") + 2:].split()
        return {"pid": pid, "start_ticks": int(fields[19]), "state": fields[0],
                "uids": uids}
    except (FileNotFoundError, ProcessLookupError):
        return None


def process_baseline():
    """Snapshot identities before the new random tag can reach any child."""
    identities = {}
    for directory in Path("/proc").iterdir():
        if directory.name.isdigit():
            identity = process_identity(int(directory.name))
            if identity is not None:
                identities[str(identity["pid"])] = identity["start_ticks"]
    return {"schema": "trine-process-baseline/v1", "uid": os.getuid(),
            "captured_monotonic": time.monotonic(), "identities": identities}


def validate_baseline(baseline):
    if (baseline.get("schema") != "trine-process-baseline/v1"
            or baseline.get("uid") != os.getuid()
            or not isinstance(baseline.get("captured_monotonic"), (int, float))
            or baseline["captured_monotonic"] < 0
            or not isinstance(baseline.get("identities"), dict)):
        raise ValueError("Invalid pre-tag process baseline")
    for pid, start in baseline["identities"].items():
        if (not isinstance(pid, str) or not pid.isdigit() or int(pid) <= 0
                or type(start) is not int or start < 0):
            raise ValueError("Invalid baseline PID/start-time identity")
    return baseline


def phase_baseline(record):
    baseline = validate_baseline(record["process_baseline"])
    if (record["schema"] != "trine-bounded-process/v2"
            or baseline["captured_monotonic"] > record["started_monotonic"]):
        raise ValueError("Baseline was not recorded before the phase tag")
    return baseline


def unreadable_process_reason(before, after, baseline):
    """Classify a denied environ read without trusting PID alone."""
    validate_baseline(baseline)
    if after is None:
        return "gone-or-no-longer-same-user"
    if (before["pid"], before["start_ticks"]) != (after["pid"], after["start_ticks"]):
        return "identity-changed-during-read"
    if after["state"] in {"Z", "X", "x"}:
        return "non-writing-dead-task"
    if baseline["identities"].get(str(after["pid"])) == after["start_ticks"]:
        return "exact-pre-tag-baseline-identity"
    raise RuntimeError(
        "Cannot inspect new live same-user process "
        f"pid={after['pid']} start_ticks={after['start_ticks']} state={after['state']}"
    )


def tagged_processes(tag, baseline, observations=None):
    if not TAG_PATTERN.fullmatch(tag):
        raise ValueError("Invalid exact process tag")
    validate_baseline(baseline)
    target = (TAG_VARIABLE + "=" + tag).encode()
    result = []
    for directory in Path("/proc").iterdir():
        if not directory.name.isdigit():
            continue
        pid = int(directory.name)
        before = process_identity(pid)
        if before is None:
            continue
        try:
            environment = (directory / "environ").read_bytes()
        except (FileNotFoundError, ProcessLookupError):
            continue
        except PermissionError:
            after = process_identity(pid)
            diagnostic = {"before": before, "after": after}
            try:
                diagnostic["reason"] = unreadable_process_reason(before, after, baseline)
            except RuntimeError:
                diagnostic["reason"] = "new-live-unreadable-refused"
                raise
            finally:
                if observations is not None:
                    key = f"{pid}:{before['start_ticks']}:{diagnostic['reason']}"
                    observations[key] = diagnostic
            continue
        after = process_identity(pid)
        if (after and before["start_ticks"] == after["start_ticks"]
                and target in environment.split(b"\0")):
            result.append(after)
    return result


def signal_identity(identity, signum):
    # A pidfd binds the actual kernel task. PID reuse between the final /proc
    # check and signal delivery therefore cannot target an unrelated process.
    try:
        descriptor = os.pidfd_open(identity["pid"], 0)
    except ProcessLookupError:
        return
    try:
        now = process_identity(identity["pid"])
        if now and now["start_ticks"] == identity["start_ticks"]:
            with contextlib.suppress(ProcessLookupError):
                signal.pidfd_send_signal(descriptor, signum)
    finally:
        os.close(descriptor)


def stop_tag(tag, baseline, grace=30.0, kill_grace=10.0, observations=None):
    """Only exact-tag processes; verify PID creation time again before a signal."""
    events = []
    deadline = time.monotonic() + grace
    signaled = set()
    while True:
        current = tagged_processes(tag, baseline, observations)
        if not current:
            break
        for identity in current:
            key = (identity["pid"], identity["start_ticks"])
            if key not in signaled:
                signal_identity(identity, signal.SIGTERM)
                events.append({"signal": "SIGTERM", **identity})
                signaled.add(key)
        if time.monotonic() >= deadline:
            break
        time.sleep(0.2)
    deadline = time.monotonic() + kill_grace
    while True:
        current = tagged_processes(tag, baseline, observations)
        if not current:
            break
        for identity in current:
            signal_identity(identity, signal.SIGKILL)
            events.append({"signal": "SIGKILL", **identity})
        if time.monotonic() >= deadline:
            raise RuntimeError("Tagged build descendants did not terminate")
        time.sleep(0.2)
    # A second empty observation prevents treating a single racy scan as a gate.
    time.sleep(0.2)
    if tagged_processes(tag, baseline, observations):
        raise RuntimeError("Tagged descendants appeared after cleanup")
    return events


def supervise(argv, phase, budget, registry, grace=30.0, kill_grace=10.0):
    run, attempt = env_identity()
    baseline = process_baseline()  # Must precede UUID generation and Popen.
    tag = f"6e3577:{run}:{attempt}:{phase}:{uuid.uuid4().hex}"
    env = os.environ.copy()
    env.pop("GH_TOKEN", None)
    env.pop("GITHUB_TOKEN", None)
    env[TAG_VARIABLE] = tag
    record = {
        "schema": "trine-bounded-process/v2", "source_commit": SOURCE,
        "run_id": run, "run_attempt": attempt, "phase": phase, "tag": tag,
        "argv": [str(x) for x in argv], "budget_seconds": max(0.0, budget),
        "started_unix": time.time(), "started_monotonic": time.monotonic(),
        "status": "starting", "acceptance": "none", "quiescent": False,
        "process_baseline": baseline, "process_scan_observations": {},
    }
    # Persist the tag before starting a process, so a later always-step can clean
    # up even if this supervisor itself receives a hard kill.
    write(registry, record)
    proc = None
    interrupted = None
    timed_out = False
    orphaned = False
    code = None
    try:
        if budget <= 0:
            timed_out = True
        else:
            proc = subprocess.Popen(argv, cwd=REPO, env=env, start_new_session=True)
            record.update(status="running", leader=process_identity(proc.pid))
            write(registry, record)
            try:
                code = proc.wait(timeout=budget)
            except subprocess.TimeoutExpired:
                timed_out = True
            # A zero-exit parent with surviving writers is not a complete build.
            orphaned = code == 0 and bool(tagged_processes(
                tag, baseline, record["process_scan_observations"]))
    except BaseException as error:
        interrupted = error
        record["interruption"] = type(error).__name__
    finally:
        try:
            # Signal each exact-tag identity once. The Python build leader is
            # included directly; the child entry equips fresh with its handler.
            record["cleanup_signals"] = stop_tag(
                tag, baseline, grace, kill_grace, record["process_scan_observations"])
            if proc is not None:
                code = proc.wait(timeout=5)
            record["quiescent"] = True
        except BaseException as error:
            record["cleanup_error"] = f"{type(error).__name__}: {error}"
            interrupted = interrupted or error
        record.update(exit_code=code, budget_exhausted=timed_out,
                      orphaned_after_zero_exit=orphaned, finished_unix=time.time())
        record["status"] = (
            "completed" if code == 0 and not timed_out and not orphaned
            and interrupted is None and record["quiescent"]
            else "budget-exhausted" if timed_out else "interrupted-or-failed"
        )
        write(registry, record)
    if interrupted is not None:
        raise interrupted
    return 0 if record["status"] == "completed" else 124 if timed_out else 1


def initialization():
    import base64
    source_guard()
    if os.environ["GITHUB_REPOSITORY"] != REPOSITORY or os.environ["GITHUB_HEAD_REF"] != BRANCH:
        raise ValueError("Unexpected recovery repository/branch")
    control = os.environ["CONTROL_SHA"]
    if not re.fullmatch(r"[0-9a-f]{40}", control):
        raise ValueError("Invalid actual workflow commit")
    response = api(f"contents/{WORKFLOW}?ref={control}")
    if response["path"] != WORKFLOW or response["encoding"] != "base64":
        raise ValueError("Workflow path/encoding changed")
    content = base64.b64decode(response["content"].replace("\n", ""), validate=True)
    blob = hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()
    if blob != response["sha"]:
        raise ValueError("Actual workflow Git object mismatch")
    RECORDS.mkdir(parents=True, exist_ok=True)
    (RECORDS / "executed-workflow.yml").write_bytes(content)
    run, attempt = env_identity()
    now = time.monotonic()
    write(RECORDS / "identity.json", {
        "schema": "trine-breaking-recovery-identity/v1",
        "repository": REPOSITORY, "run_id": run, "run_attempt": attempt,
        "source_commit": SOURCE, "comparison_base": BASE, "source_pins": PINS,
        "helper_sha256": digest(__file__), "control_commit": control,
        "control_path": WORKFLOW, "control_blob": blob,
        "control_sha256": hashlib.sha256(content).hexdigest(),
        "event_commit": os.environ["GITHUB_SHA"],
        "workflow_ref": os.environ["GITHUB_WORKFLOW_REF"],
        "boot_id": Path("/proc/sys/kernel/random/boot_id").read_text().strip(),
        "started_unix": time.time(), "started_monotonic": now,
        "compile_deadline_monotonic": now + COMPILE_SECONDS,
        "compile_budget_seconds": COMPILE_SECONDS,
        "acceptance": "identity-only-no-proof-acceptance",
    })
    print(json.dumps(read(RECORDS / "identity.json"), sort_keys=True))


def same_job():
    identity = read(RECORDS / "identity.json")
    run, attempt = env_identity()
    if (identity["source_commit"] != SOURCE or identity["run_id"] != run
            or identity["run_attempt"] != attempt
            or identity["helper_sha256"] != digest(__file__)
            or identity["boot_id"] != Path("/proc/sys/kernel/random/boot_id").read_text().strip()):
        raise ValueError("Supervisor identity changed")
    return identity


def child(phase):
    # The tag is persisted before Popen. A fast child may legitimately see the
    # registry's initial starting status, so only immutable identity fields gate it.
    same_job()
    run, attempt = env_identity()
    record = read(RECORDS / (phase + ".json"))
    tag = os.environ.get(TAG_VARIABLE, "")
    if (not TAG_PATTERN.fullmatch(tag) or record["tag"] != tag
            or record["source_commit"] != SOURCE or record["run_id"] != run
            or record["run_attempt"] != attempt or record["phase"] != phase):
        raise ValueError("Child process tag differs from its same-job phase registry")
    phase_baseline(record)
    # runpy leaves original bytes, __file__, CLI, module ordering and proof options
    # intact. This handler adds graceful unwinding to the original fresh driver.
    source_guard()
    signal.signal(signal.SIGTERM, termination)
    signal.signal(signal.SIGINT, termination)
    if phase == "incremental":
        path = REPO / "tools/lean/ci.py"
        args = ["build", "--plan", str(STATE / "plan.json"), "--jobs", "1", "--memory-mib", "8192"]
    else:
        return run_original_fresh()
    sys.argv = [str(path), *args]
    runpy.run_path(str(path), run_name="__main__")


def phase(phase_name):
    source_guard()
    identity = same_job()
    budget = identity["compile_deadline_monotonic"] - time.monotonic()
    if phase_name == "incremental":
        budget = min(budget, DEPENDENCY_SECONDS)
        argv = [sys.executable, str(Path(__file__).resolve()), "child", "incremental"]
    else:
        dependency = read(RECORDS / "incremental.json")
        if dependency["status"] != "completed" or not dependency["quiescent"]:
            raise ValueError("Incomplete dependency build cannot enter fresh validation")
        argv = ["lake", "env", sys.executable, str(Path(__file__).resolve()), "child", "fresh"]
    return supervise(argv, phase_name, budget, RECORDS / (phase_name + ".json"))


def bootstrap():
    source_guard()
    same_job()
    matched = os.environ.get("MATCHED_CACHE_KEY", "")
    if matched:
        owned_prefix = "lean-v1-" + ABI + "-trine-breaking-recovery-6e3577-" + SOURCE + "-"
        if not matched.startswith(owned_prefix):
            raise ValueError("Unexpected restored owned recovery cache prefix")
        write(RECORDS / "bootstrap.json", {
            "source_commit": SOURCE, "kind": "actions-cache", "matched_key": matched,
            "acceptance": "dependency-progress-only", "producer_not_inferred": True,
        })
        return
    p = BOOTSTRAP
    run = api(f"actions/runs/{p['run']}/attempts/{p['attempt']}")
    if (run["id"] != p["run"] or run["run_attempt"] != p["attempt"]
            or run["head_sha"] != p["head"] or run["path"] != p["workflow"]
            or run["event"] != p["event"] or run["status"] != "completed"
            or run["conclusion"] != "success"
            or run["head_repository"]["full_name"] != REPOSITORY):
        raise ValueError("Reviewed bootstrap producer identity changed")
    job = api(f"actions/jobs/{p['job']}")
    if (job["run_id"] != p["run"] or job["head_sha"] != p["head"]
            or job["run_attempt"] != p["attempt"]
            or job["name"] != "lean" or job["conclusion"] != "success"):
        raise ValueError("Reviewed bootstrap job identity changed")
    artifacts = api(f"actions/runs/{p['run']}/artifacts")
    matches = [a for a in artifacts["artifacts"] if a["id"] == p["artifact"]]
    if len(matches) != 1:
        raise ValueError("Pinned bootstrap artifact absent")
    artifact = matches[0]
    if (artifact["name"] != p["artifact_name"] or artifact["expired"]
            or artifact["size_in_bytes"] != p["artifact_bytes"]
            or artifact["digest"] != "sha256:" + p["artifact_sha256"]
            or artifact["workflow_run"]["id"] != p["run"]
            or artifact["workflow_run"]["head_sha"] != p["head"]):
        raise ValueError("Pinned bootstrap artifact identity changed")
    with tempfile.TemporaryDirectory(dir=STATE) as directory:
        directory = Path(directory)
        outer = directory / "checkpoint.zip"
        with outer.open("wb") as stream:
            subprocess.run(["gh", "api",
                            f"repos/{REPOSITORY}/actions/artifacts/{p['artifact']}/zip"],
                           cwd=REPO, stdout=stream, check=True)
        if outer.stat().st_size != p["artifact_bytes"] or digest(outer) != p["artifact_sha256"]:
            raise ValueError("Downloaded bootstrap outer bytes differ")
        archive = directory / "checkpoint.tar.gz"
        with zipfile.ZipFile(outer) as zipped:
            members = zipped.infolist()
            if (len(members) != 2
                    or set(m.filename for m in members) != {"checkpoint.tar.gz", "checkpoint.sha256"}
                    or any(m.is_dir() or stat.S_ISLNK(m.external_attr >> 16) for m in members)):
                raise ValueError("Unexpected bootstrap ZIP member inventory")
            info = zipped.getinfo("checkpoint.tar.gz")
            check = zipped.getinfo("checkpoint.sha256")
            if info.file_size != p["checkpoint_bytes"] or check.file_size > 4096:
                raise ValueError("Unexpected bootstrap inner sizes")
            checksum = zipped.read(check).decode().strip().split()
            if checksum != [p["checkpoint_sha256"], "checkpoint.tar.gz"]:
                raise ValueError("Bootstrap checksum sidecar differs")
            with zipped.open(info) as source, archive.open("xb") as destination:
                shutil.copyfileobj(source, destination)
        if archive.stat().st_size != p["checkpoint_bytes"] or digest(archive) != p["checkpoint_sha256"]:
            raise ValueError("Bootstrap inner bytes differ")
        with tarfile.open(archive, "r:gz") as tar:
            marker = tar.getmember("checkpoint.json")
            if not marker.isfile() or marker.size > 64 * 1024**2:
                raise ValueError("Invalid bootstrap checkpoint marker")
            metadata = json.load(tar.extractfile(marker))
            unpacked = sum(m.size for m in tar.getmembers())
        producer = metadata["producer"]
        if (metadata["source_commit"] != p["source"]
                or len(metadata["files_sha256"]) != p["checkpoint_files"]
                or producer["GITHUB_REPOSITORY"] != REPOSITORY
                or producer["GITHUB_RUN_ID"] != str(p["run"])
                or producer["GITHUB_RUN_ATTEMPT"] != str(p["attempt"])
                or producer["GITHUB_SHA"] != p["source"]):
            raise ValueError("Authenticated checkpoint source/producer differs")
        if shutil.disk_usage(STATE).free < unpacked + 3 * 1024**3:
            raise ValueError("Insufficient staging space for authenticated checkpoint")
        # Reuse the unchanged common complete-inventory, ABI, path and hash verifier.
        common().restore(REPO, STATE, archive, p["checkpoint_sha256"])
        write(RECORDS / "bootstrap.json", {
            "source_commit": SOURCE, "kind": "reviewed-portable-checkpoint",
            "pins": p, "identity": metadata["identity"], "producer": producer,
            "acceptance": "dependency-progress-only",
            "original_controller_checkpoint_pin": "unchanged fallback configuration; not used here",
        })


def current_run():
    latest_path = STATE / "latest.json"
    if not latest_path.is_file():
        return None
    latest = read(latest_path)
    run = Path(latest["run"]).resolve()
    if run.parent != (STATE / "runs").resolve():
        raise ValueError("Latest run is outside this checkout's run directory")
    plan = read(run / "plan.json")
    if plan["source_commit"] != SOURCE or set(plan["roots"]) != set(ROOTS):
        raise ValueError("Latest run does not describe the original breaking plan")
    return run


def run_original_fresh():
    same_job()
    controller_path = REPO / CONTROLLER
    spec = importlib.util.spec_from_file_location("trine_original_breaking", controller_path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    original_seed = module.seed_namespace

    def seed_with_inventory(built, fresh, roots):
        if set(roots) != set(ROOTS):
            raise ValueError("Borrowed namespace requested for unexpected roots")
        previous = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGTERM, signal.SIGINT})
        try:
            # Exact unchanged original construction supplies the entire deletion list.
            paths = original_seed(built, fresh, roots)
            entries = []
            for target in paths:
                rel = target.relative_to(fresh)
                source = (built / rel).resolve()
                target_stat = target.stat()
                if target.is_symlink() or not target.samefile(source):
                    raise ValueError("Original borrowed link identity mismatch")
                entries.append({
                    "relative": rel.as_posix(), "source": str(source),
                    "device": target_stat.st_dev, "inode": target_stat.st_ino,
                })
            write(RECORDS / "borrowed-links.json", {
                "schema": "trine-original-borrowed-links/v1", "source_commit": SOURCE,
                "helper_sha256": digest(__file__), "tag": os.environ[TAG_VARIABLE],
                "fresh": str(fresh.resolve()), "built": str(built.resolve()),
                "entries": entries, "entries_count": len(entries),
                "origin": "exact paths returned by unchanged original seed_namespace",
            })
            return paths
        finally:
            signal.pthread_sigmask(signal.SIG_SETMASK, previous)

    module.seed_namespace = seed_with_inventory
    sys.argv = [str(controller_path), "fresh", "--memory-mib", "8192"]
    return module.main()


def cleanup_recorded_links():
    run = current_run()
    if run is None or not (run / "strict").exists():
        return {"removed": 0, "inventory": "not-needed"}
    if (run / "strict").is_symlink():
        raise ValueError("Private fresh directory became a symlink")
    fresh = (run / "strict").resolve()
    inventory_path = RECORDS / "borrowed-links.json"
    removed = 0
    if inventory_path.exists():
        inventory = read(inventory_path)
        record = read(RECORDS / "fresh.json")
        built = (REPO / ".lake/build/lib/lean").resolve()
        if (inventory["source_commit"] != SOURCE
                or inventory["helper_sha256"] != digest(__file__)
                or inventory["tag"] != record["tag"]
                or inventory["fresh"] != str(fresh)
                or inventory["built"] != str(built)
                or inventory["entries_count"] != len(inventory["entries"])):
            raise ValueError("Borrowed-link inventory identity mismatch")
        seen = set()
        for item in inventory["entries"]:
            rel = Path(item["relative"])
            if (rel.is_absolute() or ".." in rel.parts or rel.as_posix() != item["relative"]
                    or item["relative"] in seen):
                raise ValueError("Invalid borrowed-link path")
            seen.add(item["relative"])
            target = fresh / rel
            source = built / rel
            parents = [fresh.joinpath(*rel.parts[:i]) for i in range(1, len(rel.parts))]
            if any(p.is_symlink() for p in parents):
                raise ValueError("Borrowed-link parent became a symlink")
            if str(source.resolve()) != item["source"]:
                raise ValueError("Borrowed-link source path changed")
            if target.is_symlink():
                raise ValueError("Borrowed link became a symlink")
            if not target.exists():
                continue  # The unchanged controller's finally already removed it.
            current = target.stat()
            if (not target.is_file() or current.st_dev != item["device"]
                    or current.st_ino != item["inode"] or not target.samefile(source)):
                raise ValueError("Refusing deletion of an unverified borrowed file")
            target.unlink()
            removed += 1
    # This scan verifies residue only. It never guesses files to delete.
    owned = [Path(*m.split(".")) for m in ROOTS]
    for path in fresh.rglob("*"):
        if path.is_symlink():
            raise ValueError("Unexpected symlink in private fresh namespace")
        if path.is_file():
            rel = path.relative_to(fresh)
            if not any(rel.parent == stem.parent and rel.name.startswith(stem.name + ".")
                       for stem in owned):
                raise ValueError("Unrecorded inherited private file; checkpoint forbidden")
    return {"removed": removed, "inventory_sha256": digest(inventory_path) if inventory_path.exists() else None}


def require_quiescence(value):
    if value.get("quiescent") is not True or value.get("source_commit") != SOURCE:
        raise ValueError("Cache/checkpoint admission requires a positive quiescence receipt")


def quiesce():
    source_guard()
    same_job()
    result = {"schema": "trine-quiescence/v2", "source_commit": SOURCE,
              "quiescent": False, "acceptance": "none", "phases": {}}
    try:
        run, attempt = env_identity()
        for phase_name in ("incremental", "fresh"):
            path = RECORDS / (phase_name + ".json")
            if not path.exists():
                continue
            record = read(path)
            if (record["source_commit"] != SOURCE or record["run_id"] != run
                    or record["run_attempt"] != attempt or record["phase"] != phase_name):
                raise ValueError("Unexpected cleanup registry identity")
            baseline = phase_baseline(record)
            receipt = {"tag": record["tag"], "process_baseline": baseline,
                       "process_scan_observations": {}}
            result["phases"][phase_name] = receipt
            receipt["signals"] = stop_tag(
                record["tag"], baseline, observations=receipt["process_scan_observations"])
        result["borrowed_links"] = cleanup_recorded_links()
        for record in result["phases"].values():
            if tagged_processes(record["tag"], record["process_baseline"],
                                record["process_scan_observations"]):
                raise RuntimeError("A tagged process remained after cleanup")
        result["quiescent"] = True
    finally:
        result["observed_unix"] = time.time()
        write(RECORDS / "quiescence.json", result)
    require_quiescence(result)
    print(json.dumps(result, sort_keys=True))


def checkpoint_gate():
    same_job()
    source_guard()
    value = read(RECORDS / "quiescence.json")
    require_quiescence(value)
    if value["schema"] != "trine-quiescence/v2":
        raise ValueError("Checkpoint requires baseline-bound quiescence")
    run, attempt = env_identity()
    for phase_name, phase_record in value["phases"].items():
        if phase_name not in {"incremental", "fresh"}:
            raise ValueError("Unknown cleanup phase")
        original = read(RECORDS / (phase_name + ".json"))
        baseline = phase_baseline(original)
        if (original["source_commit"] != SOURCE or original["run_id"] != run
                or original["run_attempt"] != attempt or original["phase"] != phase_name
                or phase_record["tag"] != original["tag"]
                or phase_record["process_baseline"] != baseline):
            raise ValueError("Checkpoint baseline differs from original phase registry")
        if tagged_processes(phase_record["tag"], baseline):
            raise ValueError("Cache/checkpoint admission revoked: new tagged process")


def export():
    checkpoint_gate()
    run = current_run()
    if run:
        target = run / "recovery-6e3577"
        shutil.copytree(RECORDS, target, dirs_exist_ok=True)
    target = EVIDENCE / "recovery-6e3577"
    shutil.copytree(RECORDS, target, dirs_exist_ok=True)
    shutil.copyfile(__file__, target / "supervisor.py")
    # Original export rebuilds its inventory including all owned recovery receipts.
    subprocess.run([sys.executable, CONTROLLER, "export"], cwd=REPO, check=True)


def pack():
    checkpoint_gate()
    archive = STATE / "checkpoint.tar.gz"
    subprocess.run([sys.executable, "tools/lean/ci.py", "pack", str(archive)], cwd=REPO, check=True)
    checksum = digest(archive)
    (STATE / "checkpoint.sha256").write_text(checksum + "  checkpoint.tar.gz\n")
    print(json.dumps({"checkpoint_sha256": checksum, "bytes": archive.stat().st_size,
                      "source_commit": SOURCE, "acceptance": "cache-and-progress-only"}))


def final():
    source_guard()
    same_job()
    checkpoint_gate()
    reasons = []
    for name in ("incremental", "fresh"):
        path = RECORDS / (name + ".json")
        if not path.exists():
            reasons.append(name + " was not run")
            continue
        value = read(path)
        if value["status"] != "completed" or value["exit_code"] != 0 or not value["quiescent"]:
            reasons.append(name + " did not complete successfully")
    summary = EVIDENCE / "fresh-summary.json"
    if not summary.exists():
        reasons.append("original fresh summary absent")
    else:
        value = read(summary)
        if (value["source_commit"] != SOURCE or value["exit_code"] != 0
                or value["status"] != "fresh-compiler-pass-review-required"
                or value.get("all_source_and_compiled_inputs_stable") is not True
                or set(value["required_roots"]) != set(ROOTS)):
            reasons.append("original fresh summary did not pass its unchanged gates")
    records_path = EVIDENCE / "run-strict-results.json"
    if not records_path.exists():
        reasons.append("original strict-root receipts absent")
    else:
        records = read(records_path)["records"]
        if (len(records) != 5 or {x["module"] for x in records} != set(ROOTS)
                or any(x["status"] != "passed" or x["exit_code"] != 0 or not x["inputs_stable"]
                       for x in records)
                or records[-1]["module"] != PREFIX + "Check"):
            reasons.append("all five original fresh roots and Check-last gate not satisfied")
    for name in ("PACK_OUTCOME", "EVIDENCE_UPLOAD_OUTCOME", "CHECKPOINT_UPLOAD_OUTCOME"):
        if os.environ.get(name) != "success":
            reasons.append(name + " was not successful")
    result = {
        "schema": "trine-breaking-recovery-result/v1", "source_commit": SOURCE,
        "status": "fresh-compiler-pass-independent-review-required" if not reasons else "incomplete-or-failed",
        "reasons": reasons, "checkpoint_artifact_id": os.environ.get("CHECKPOINT_ARTIFACT_ID"),
        "checkpoint_artifact_digest": os.environ.get("CHECKPOINT_ARTIFACT_DIGEST"),
        "evidence_artifact_id": os.environ.get("EVIDENCE_ARTIFACT_ID"),
        "evidence_artifact_digest": os.environ.get("EVIDENCE_ARTIFACT_DIGEST"),
        "acceptance": "none",
        "requirement": "Independent actual-origin audit and original-contract review still required; no blueprint status change.",
    }
    write(RECORDS / "final.json", result)
    print(json.dumps(result, sort_keys=True))
    return 1 if reasons else 0


def self_test():
    """Short hosted process tests, before any expensive proof build."""
    if os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN"):
        raise ValueError("Self-tests must run without GitHub tokens")
    os.environ.setdefault("GITHUB_RUN_ID", "0")
    os.environ.setdefault("GITHUB_RUN_ATTEMPT", "1")
    checks = []
    # Deterministic negative fixtures exercise the actual denied-read classifier.
    # A real denied process is host-dependent, so no permission failure is faked
    # into a positive result: both unsafe cases below must raise.
    sample = {"pid": 123456, "start_ticks": 100, "state": "S",
              "uids": [os.getuid()] * 4}
    fixture_baseline = {"schema": "trine-process-baseline/v1", "uid": os.getuid(),
                        "captured_monotonic": 0.0, "identities": {"123456": 100}}
    if unreadable_process_reason(sample, sample, fixture_baseline) != "exact-pre-tag-baseline-identity":
        raise AssertionError("Exact pre-existing identity was not recognized")
    checks.append("exact pre-tag unreadable identity is excluded")
    new_identity = dict(sample, pid=123457)
    reused_identity = dict(sample, start_ticks=101)
    for identity in (new_identity, reused_identity):
        try:
            unreadable_process_reason(identity, identity, fixture_baseline)
        except RuntimeError:
            pass
        else:
            raise AssertionError("New or PID-reused live unreadable task was admitted")
    checks.append("new live unreadable and baseline PID reuse both fail closed")
    expected = [
        (None, "gone-or-no-longer-same-user"),
        (dict(sample, start_ticks=101), "identity-changed-during-read"),
        (dict(sample, state="Z"), "non-writing-dead-task"),
        (dict(sample, state="X"), "non-writing-dead-task"),
    ]
    for after, reason in expected:
        if unreadable_process_reason(sample, after, fixture_baseline) != reason:
            raise AssertionError("Denied-read identity recheck classification failed")
    checks.append("gone reused zombie and dead denied-read rechecks classified")
    with tempfile.TemporaryDirectory() as directory:
        directory = Path(directory)
        sentinel_env = os.environ.copy()
        sentinel_env.pop(TAG_VARIABLE, None)
        sentinel = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(60)"],
                                    env=sentinel_env, start_new_session=True)
        try:
            actual = process_identity(sentinel.pid)
            if actual is None:
                raise AssertionError("Sentinel did not start")
            fake = dict(actual, start_ticks=actual["start_ticks"] + 1)
            signal_identity(fake, signal.SIGKILL)
            if sentinel.poll() is not None:
                raise AssertionError("Mismatched PID/start-time identity was signalled")
            checks.append("PID/start-time mismatch refuses signal")

            normal = directory / "normal.json"
            code = supervise([sys.executable, "-c", "print('tiny normal child')"],
                             "selftest", 5, normal, 0.5, 3)
            record = read(normal)
            if code != 0 or record["status"] != "completed" or not record["quiescent"]:
                raise AssertionError("Tiny normal child failed")
            if tagged_processes(record["tag"], phase_baseline(record)):
                raise AssertionError("Normal child left tagged processes")
            checks.append("normal child completes with zero-tagged-process receipt")

            stopped = directory / "soft-stopped.txt"
            soft_code = (
                "import pathlib,signal,time,sys\n"
                f"target=pathlib.Path({str(stopped)!r})\n"
                "def stop(signum, frame):\n"
                " target.write_text('graceful-stop')\n"
                " raise SystemExit(128+signum)\n"
                "signal.signal(signal.SIGTERM, stop)\n"
                "while True: time.sleep(0.1)\n"
            )
            soft = directory / "soft.json"
            code = supervise([sys.executable, "-c", soft_code], "selftest", 1.0, soft, 2.0, 3)
            record = read(soft)
            if code != 124 or not record["quiescent"] or stopped.read_text() != "graceful-stop":
                raise AssertionError("Soft stop did not unwind gracefully")
            checks.append("soft-stop handler runs before checkpoint admission")

            grand_started = directory / "grandchild.txt"
            grand_code = (
                "import pathlib,signal,time,os\n"
                "signal.signal(signal.SIGTERM, signal.SIG_IGN)\n"
                f"pathlib.Path({str(grand_started)!r}).write_text(str(os.getpid()))\n"
                "while True: time.sleep(0.1)\n"
            )
            detached_code = (
                "import subprocess,sys,time\n"
                f"subprocess.Popen([sys.executable,'-c',{grand_code!r}],start_new_session=True)\n"
                "while True: time.sleep(0.1)\n"
            )
            detached = directory / "detached.json"
            code = supervise([sys.executable, "-c", detached_code],
                             "selftest", 1.0, detached, 0.5, 3)
            record = read(detached)
            if (code != 124 or not grand_started.is_file() or not record["quiescent"]
                    or tagged_processes(record["tag"], phase_baseline(record))
                    or not any(e["signal"] == "SIGKILL" for e in record["cleanup_signals"])):
                raise AssertionError("Detached TERM-ignoring tagged grandchild survived")
            if sentinel.poll() is not None:
                raise AssertionError("Untagged sentinel was affected")
            checks.append("detached tagged grandchild killed; untagged sentinel untouched")

            original_stop = globals()["stop_tag"]

            def fail_cleanup(*_args, **_kwargs):
                raise RuntimeError("intentional cleanup failure for self-test")

            failed = directory / "failed-cleanup.json"
            try:
                globals()["stop_tag"] = fail_cleanup
                try:
                    supervise([sys.executable, "-c", "pass"], "selftest", 5, failed, 0.5, 3)
                except RuntimeError:
                    pass
                else:
                    raise AssertionError("Simulated cleanup failure was swallowed")
            finally:
                globals()["stop_tag"] = original_stop
            record = read(failed)
            if record["quiescent"] or record["status"] == "completed":
                raise AssertionError("Failed cleanup produced a positive receipt")
            try:
                require_quiescence(record)
            except ValueError:
                pass
            else:
                raise AssertionError("Failed cleanup admitted a cache/checkpoint")
            checks.append("failed cleanup forbids cache and portable checkpoint")
        finally:
            if sentinel.poll() is None:
                sentinel.terminate()
            sentinel.wait(timeout=5)
    result = {"schema": "trine-recovery-self-tests/v2", "checks": checks,
              "status": "passed", "scope": "process supervisor only; no Lean proof acceptance"}
    write(RECORDS / "self-tests.json", result)
    print(json.dumps(result, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=[
        "init", "bootstrap", "phase", "child", "quiesce", "export", "pack", "final", "self-test"])
    parser.add_argument("phase_name", nargs="?", choices=["incremental", "fresh"])
    args = parser.parse_args()
    STATE.mkdir(parents=True, exist_ok=True)
    RECORDS.mkdir(parents=True, exist_ok=True)
    if args.command in {"phase", "child"} and args.phase_name is None:
        parser.error("phase/child requires a phase")
    if args.command == "init":
        initialization()
    elif args.command == "bootstrap":
        bootstrap()
    elif args.command == "phase":
        return phase(args.phase_name)
    elif args.command == "child":
        return child(args.phase_name)
    elif args.command == "quiesce":
        quiesce()
    elif args.command == "export":
        export()
    elif args.command == "pack":
        pack()
    elif args.command == "final":
        return final()
    elif args.command == "self-test":
        self_test()
    return 0


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, termination)
    signal.signal(signal.SIGINT, termination)
    try:
        sys.exit(main())
    except (ValueError, KeyError, OSError, RuntimeError, tarfile.TarError,
            zipfile.BadZipFile, subprocess.CalledProcessError) as error:
        print(f"trine-recovery: {type(error).__name__}: {error}", file=sys.stderr)
        sys.exit(1)
