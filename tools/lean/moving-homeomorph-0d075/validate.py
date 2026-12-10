#!/usr/bin/env python3
"""One fresh Homeomorph diagnostic through the unchanged common strict checker."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tarfile
import time
import zipfile

import transport

require = transport.require
digest = transport.digest_file
SOURCE = "696d111d8d872a9f7840d74b9c3d9a9328a39c32"
OWNED = "JainFirst.Pairwise.NativeRelativeContinuationSectionMovingHomeomorph"
OWNED_SHA = "e285e84b38f58643b401cfdfe430faedf35135a7ebe75562ea42f499fed8b53e"
DEPS = ("JainFirst.Analysis.FredholmValueEstimate",
        "JainFirst.Pairwise.NativeSelectedContinuationZeroChartsRelativeTopology")
PARTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")
# Each duplicate receipt is authenticated by its explicit original producer archive.
RECEIPT_ORIGINS = {
    "JainFirst.Analysis.FredholmValueEstimate": "PR77",
    "JainFirst.Pairwise.NativeSelectedContinuationZeroChartsRelativeTopology": "endpoint",
}
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
COMPILER = transport.COMPILER
COMMON = transport.COMMON
GATE = "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e"
DONOR = "c1b8641816b0fbe6e82bb58251dda3ef99c1f643bf8458abb2960f712d738aef"
TRANSPORT_GIT = "090d6505b89b7b9921cf0ca4e7130a260c7ce1ea"
HEADERS_GIT = "a20c008414aa7fd4429d9e2bba4bf0f56b90c8c3"
CHECKPOINT_TAR = "eab7d7cfbd5ee00167f12ae1adc256fec72d45fade52610d93d97c5467399fef"
CHECKPOINT_TAR_BYTES = 1011783439
INVENTORY_SHA = "5ffa099b0ec8fcd1d49b7b8261f3cd7668c6a1ace2670dfb6b89f4378b4ff216"
PINS = {
 "checkpoint": {"artifact":16065025729,"run":47827148250,"bytes":1041862870,
  "zip_sha256":"190c9110ada76e7eb65814b6071170aa9acea31cfe1240bcca93e360d14fc0e8",
  "helper":"bf30ba2383dc7f624148f861c7e22d18ffd1a4ff"},
 "endpoint": {"artifact":16063079146,"run":47827148250,"bytes":28759326,
  "zip_sha256":"f8a80062f13b929021a910f91897cf85af5b16954428e514ee984695500e6492",
  "helper":"bf30ba2383dc7f624148f861c7e22d18ffd1a4ff",
  "proof":"3f8e92f3e27edf3357334fc02b6495330cfaf463"},
 "PR77": {"artifact":16085747221,"run":47873926158,"bytes":25640681,
  "zip_sha256":"e8a4a7f7cb8ac0063b1e3b29dfdc3fe8a58b0ac8ccde5569711cda640d72dd6e",
  "helper":"097a8bb60d9a9bbac5539fe3250fb289a2119e9b",
  "proof":"2ad2a777af0aaeeb1fd7e1e43c51de2a3f9faa6a"},
}
def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(transport.canonical(value))

def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as output:
        output.write(data)

def output(command, repo, env=None):
    return subprocess.check_output(command, cwd=repo, env=env, text=True).strip()

def import_file(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def zip_inventory(archive):
    names = archive.namelist()
    require(len(names) == len(set(names)), "Duplicate ZIP members")
    for name in names:
        transport.safe_name(name.rstrip("/"))
    return set(names)

class EvidenceZip:
    def __init__(self, label, path, evidence):
        self.archive = zipfile.ZipFile(path)
        self.names = zip_inventory(self.archive)
        raw = self.archive.read("manifest.json")
        self.manifest = json.loads(raw)
        pin = PINS[label]
        require(self.manifest["source_commit"] == pin["proof"] and
                self.manifest["compiler_sha256"] == COMPILER and
                str(self.manifest["run_id"]) == str(pin["run"]), "Original evidence identity differs")
        self.destination = evidence / "original" / label
        save(self.destination / "manifest.json", raw)

    def read(self, name, required=True):
        transport.safe_name(name)
        if name not in self.manifest["files"]:
            require(not required, "Required original evidence member missing")
            return None
        row = self.manifest["files"][name]
        data = self.archive.read(name)
        require(len(data) == row["bytes"] and transport.sha256(data) == row["sha256"],
                "Original evidence member differs")
        destination = self.destination / name
        if not destination.exists():
            save(destination, data)
        return data

def checkpoint_subset(path, evidence):
    with zipfile.ZipFile(path) as archive:
        require(zip_inventory(archive) == {"inventory.json","archive.json","project-checkpoint.tar.gz"},
                "Checkpoint ZIP inventory differs")
        inventory_raw = archive.read("inventory.json")
        require(transport.sha256(inventory_raw) == INVENTORY_SHA, "Checkpoint inventory differs")
        inventory = json.loads(inventory_raw)
        envelope_raw = archive.read("archive.json")
        envelope = json.loads(envelope_raw)
        require(envelope["archive_sha256"] == CHECKPOINT_TAR and
                envelope["archive_bytes"] == CHECKPOINT_TAR_BYTES and
                envelope["inventory_sha256"] == INVENTORY_SHA and
                envelope["export_run_id"] == "47827148250", "Checkpoint envelope differs")
        require(inventory["schema"] == "jain-transferable-project-checkpoint/v1" and
                inventory["producer_marker"]["compiler_sha256"] == COMPILER and
                inventory["producer_marker"]["source_commit"] == PINS["endpoint"]["proof"],
                "Checkpoint producer differs")
        require(archive.getinfo("project-checkpoint.tar.gz").file_size == CHECKPOINT_TAR_BYTES,
                "Checkpoint TAR size differs")
        h = hashlib.sha256()
        with archive.open("project-checkpoint.tar.gz") as stream:
            for block in iter(lambda: stream.read(1024*1024), b""):
                h.update(block)
        require(h.hexdigest() == CHECKPOINT_TAR, "Checkpoint TAR checksum differs")
        selected = {}
        wanted = set()
        for module in DEPS:
            require(module in inventory["accepted_modules"], "Prerequisite absent from checkpoint")
            wanted.add(inventory["accepted_modules"][module]["receipt"])
            wanted.add("build/logs/" + module + ".log")
            stem = "unit-vector-flows-lean/.lake/build/lib/lean/" + module.replace(".", "/")
            wanted.update(stem + suffix for suffix in PARTS)
        require(wanted <= set(inventory["files"]), "Prerequisite family absent from inventory")
        seen = set()
        with archive.open("project-checkpoint.tar.gz") as compressed:
            with tarfile.open(fileobj=compressed, mode="r|gz") as tar:
                for member in tar:
                    name = member.name
                    transport.safe_name(name)
                    require(name not in seen and member.isfile(), "Invalid checkpoint member")
                    seen.add(name)
                    require(name == "inventory.json" or name in inventory["files"],
                            "Unlisted checkpoint member")
                    if name not in wanted and name != "inventory.json":
                        continue
                    raw = tar.extractfile(member).read()
                    if name == "inventory.json":
                        require(raw == inventory_raw, "Embedded checkpoint inventory differs")
                    else:
                        row = inventory["files"][name]
                        require(len(raw) == row["bytes"] and transport.sha256(raw) == row["sha256"],
                                "Selected checkpoint body differs")
                        selected[name] = raw
        require(seen == set(inventory["files"]) | {"inventory.json"} and set(selected) == wanted,
                "Checkpoint TAR member inventory incomplete")
        save(evidence/"original/checkpoint/inventory.json", inventory_raw)
        save(evidence/"original/checkpoint/archive.json", envelope_raw)
        for name, raw in selected.items():
            save(evidence/"original/checkpoint/subset"/name, raw)
        return inventory, selected

def graph(repo, prefix, packages, header, evidence):
    roots = [repo] + [repo/".lake/packages"/p["name"] for p in packages]
    parser_log = (evidence/"header-parser.log").open("w")
    process = subprocess.Popen([str(prefix/"bin/lean"),"--run",str(header)],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=parser_log,
        text=True, cwd=repo)
    nodes = {}
    pending = [OWNED]
    try:
        while pending:
            module = pending.pop()
            if module in nodes:
                continue
            relative = Path(*module.split(".")).with_suffix(".lean")
            matches = [root for root in roots if (root/relative).is_file()]
            if not matches:
                require((prefix/"lib/lean"/relative.with_suffix(".olean")).is_file(),
                        "Source import unresolved")
                continue
            require(len(matches) == 1, "Ambiguous source import")
            root = matches[0]
            source = root/relative
            process.stdin.write(str(source) + "\n")
            process.stdin.flush()
            response = process.stdout.readline()
            require(bool(response), "Original header parser stopped")
            row = json.loads(response)
            require(row["ok"] is True, "Source header parse failed")
            imports = [record[0] for record in row["imports"]]
            nodes[module] = {"source":str(source),"root":str(root),"imports":imports,
                             "source_sha256":digest(source)}
            pending.extend(imports)
        process.stdin.close()
        require(process.wait(timeout=30) == 0, "Header parser failed")
    finally:
        if process.poll() is None:
            process.terminate()
            process.wait(timeout=10)
        parser_log.close()
    require({m for m,n in nodes.items() if n["root"] == str(repo)} == {OWNED,*DEPS},
            "Project prerequisite cone differs")
    external = {m for m,n in nodes.items() if n["root"] != str(repo)}
    require(len(external) == 2438, "Expected minimal external closure differs")
    write(evidence/"source-closure.json", nodes)
    return nodes, external

def receipt(row, module):
    require(row["module"] == module and row["exit_code"] == 0 and row["stable"] is True and
            row["all_six_artifacts"] is True and
            row["source_and_imports_before"] == row["source_and_imports_after"] and
            row["compilerDistribution"]["lean_binary_sha256"] == COMPILER,
            "Original prerequisite receipt is not stable and successful")
    require(type(row["warningAsError"]) is bool and row["packageOptions"] == [] and
            row["packageConfiguration"] == {}, "Original project recipe differs")
    require(row.get("verificationKind") != "exact-input-shared-project-reuse" and
            "memoryRetry" not in row, "Indirect or special prerequisite receipt needs further review")
    command = row["command"]
    index = command.index("-o")
    stem = command[index+1].removesuffix(".olean")
    require(command[index+1].endswith("/"+module.replace(".","/")+".olean") and
            set(row["artifacts"]) == {stem+s for s in PARTS}, "Original output path set differs")
    return {suffix:row["artifacts"][stem+suffix] for suffix in PARTS}

def qualify(repo, prefix, nodes, external, originals, inventory, subset, evidence):
    # Original external source/artifact identities remain distinct from current presence.
    candidates = {}
    for label, original in originals.items():
        raw = original.read("ci-bootstrap/external-artifacts.json", required=False)
        if raw is not None:
            candidates[label] = json.loads(raw)
    require(candidates, "Original external cache inventory missing")
    physical, sources, external_origins = {}, {}, {}
    for module in sorted(external):
        source = Path(nodes[module]["source"])
        matches = [(label, table[module]) for label,table in candidates.items() if module in table]
        require(matches, "External prerequisite absent from original inventories")
        expected_sources = {row["source_sha256"] for _,row in matches}
        expected_parts = [{s:row["artifacts"][s]["sha256"] for s in PARTS} for _,row in matches]
        require(len(expected_sources) == 1 and all(p == expected_parts[0] for p in expected_parts),
                "Conflicting original external cache variants")
        require(digest(source) in expected_sources, "External source differs from original")
        sources[str(source)] = digest(source)
        stem = Path(nodes[module]["root"])/".lake/build/lib/lean"/Path(*module.split("."))
        for suffix, checksum in expected_parts[0].items():
            path = Path(str(stem)+suffix)
            require(path.is_file() and not path.is_symlink() and digest(path) == checksum,
                    "Actual external cache bytes differ")
            physical[str(path)] = checksum
        external_origins[module] = [label for label,_ in matches]
    project_root = repo/".lake/build/lib/lean"
    require(not any(project_root.rglob("JainFirst*.olean")) and
            not (project_root/"JainFirst").exists(), "Unexpected project namespace before admission")
    checked_receipts = {}
    for module in DEPS:
        receipt_name = inventory["accepted_modules"][module]["receipt"]
        historical = json.loads(subset[receipt_name])
        outputs = receipt(historical,module)
        origin = RECEIPT_ORIGINS[module]
        original_raw = originals[origin].read("receipts/"+module+".json")
        original = json.loads(original_raw)
        require(receipt(original,module) == outputs, "Original evidence and historical output families differ")
        require(historical["source_and_imports_before"] == original["source_and_imports_before"] and
                historical["command"] == original["command"], "Original prerequisite recipes differ")
        for label,row in (("checkpoint",historical),(origin,original)):
            log = subset["build/logs/"+module+".log"] if label == "checkpoint" else \
                  originals[origin].read("logs/"+module+".log")
            require(transport.sha256(log) == row["log_sha256"], "Original prerequisite log differs")
        for suffix, checksum in outputs.items():
            relative = "unit-vector-flows-lean/.lake/build/lib/lean/"+module.replace(".","/")+suffix
            raw = subset[relative]
            require(transport.sha256(raw) == checksum, "Original project output differs from receipt")
            destination = project_root/Path(*module.split("."))
            destination = Path(str(destination)+suffix)
            save(destination,raw)
            physical[str(destination)] = checksum
        checked_receipts[module] = historical

    def current(original):
        # Preserve each original key in the evidence; these are path relocations only.
        if "/.lake/packages/" in original:
            return repo/".lake/packages"/original.split("/.lake/packages/",1)[1]
        if "/src/lean/" in original:
            return prefix/"src/lean"/original.split("/src/lean/",1)[1]
        if "/lib/lean/" in original:
            relative = original.split("/lib/lean/",1)[1]
            candidates = [repo/".lake/build/lib/lean"/relative, prefix/"lib/lean"/relative]
            candidates += [Path(n["root"])/".lake/build/lib/lean"/relative for n in nodes.values()
                           if n["root"] != str(repo)]
            present = {p for p in candidates if p.is_file()}
            require(len(present) == 1, "Original imported artifact has ambiguous active path")
            return next(iter(present))
        if "/JainFirst/" in original and original.endswith(".lean"):
            return repo/"JainFirst"/original.split("/JainFirst/",1)[1]
        if Path(original).name in CONFIGS:
            return repo/Path(original).name
        raise transport.Rejected("Unrecognized original prerequisite input")
    original_inputs = {}
    for module,row in checked_receipts.items():
        expected_paths = {Path(nodes[module]["source"]), *(repo/p for p in CONFIGS)}
        for imported in nodes[module]["imports"]:
            if imported not in nodes:
                continue
            node = nodes[imported]
            expected_paths.add(Path(node["source"]))
            stem = Path(node["root"])/".lake/build/lib/lean"/Path(*imported.split("."))
            expected_paths.update(Path(str(stem)+s) for s in PARTS)
        observed = set()
        for original, checksum in row["source_and_imports_before"].items():
            path = current(original)
            require(path in expected_paths and digest(path) == checksum,
                    "Current prerequisite source/config/import differs")
            observed.add(path)
            original_inputs[original] = {"current_path":str(path),"sha256":checksum}
            sources[str(path)] = checksum
        require(observed == expected_paths, "Original receipt omits a current direct input")
    require({p.relative_to(project_root).as_posix() for p in project_root.rglob("*") if p.is_file()} ==
            {m.replace(".","/")+s for m in DEPS for s in PARTS}, "Unrelated project output staged")
    all_inputs = {**sources, **physical}
    for p in [repo/CONFIGS[0],repo/CONFIGS[1],repo/CONFIGS[2],
              repo/"tools/lean/ci.py",repo/"tools/lean/lean_gate.py",
              repo/Path(*OWNED.split(".")).with_suffix(".lean")]:
        all_inputs[str(p)] = digest(p)
    write(evidence/"inherited-qualification.json", {
        "status":"exact-two-family-admission","external_modules":len(external),
        "external_origins":external_origins,"project_modules":list(DEPS),
        "physical_artifacts":physical,"original_input_mapping":original_inputs,
        "before":all_inputs,"acceptance":"Dependency acceleration only; diagnostic has no audit."})
    return all_inputs

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    args = parser.parse_args()
    repo = args.repo.resolve()
    helper = Path(__file__).resolve().parent
    state = repo/".lean-ci/homeomorph-0d075"
    evidence = state/"evidence"
    evidence.mkdir(parents=True,exist_ok=True)
    summary = {"status":"admission-started","owned_compiler_invoked":False,
               "source_commit":SOURCE,"owned_root":OWNED,"audit_executed":False,
               "acceptance":"Research diagnostic only; no action or exhaustive audit acceptance."}
    write(evidence/"summary.json",summary)
    try:
        require(output(["git","rev-parse","HEAD"],repo) == SOURCE, "Proof source pin differs")
        require(digest(repo/Path(*OWNED.split(".")).with_suffix(".lean")) == OWNED_SHA,
                "Reviewed Homeomorph source differs")
        require(digest(repo/"tools/lean/ci.py") == COMMON and
                digest(repo/"tools/lean/lean_gate.py") == GATE, "Common controller or gate changed")
        require(digest(helper/"donor_validate.py") == DONOR and
                transport.blob_ids((helper/"transport.py").read_bytes())["git_blob_sha1"] == TRANSPORT_GIT and
                transport.blob_ids((helper/"ImportHeaders.lean").read_bytes())["git_blob_sha1"] == HEADERS_GIT,
                "Pinned reusable helper source differs")
        prefix = Path(output(["lean","--print-prefix"],repo))
        require(digest(prefix/"bin/lean") == COMPILER, "Official compiler binary differs")
        lock = json.loads((repo/"lake-manifest.json").read_bytes())
        for package in lock["packages"]:
            root = repo/".lake/packages"/package["name"]
            require(package["type"] == "git" and output(["git","rev-parse","HEAD"],root) == package["rev"],
                    "Locked package checkout differs")
            subprocess.run(["git","diff","--exit-code","HEAD","--"],cwd=root,check=True)
        write(evidence/"context.json", {"proof_source_commit":SOURCE,
            "compiler_sha256":COMPILER,"owned_source_sha256":OWNED_SHA,
            "common_helper_sha256":COMMON,"gate_sha256":GATE,"donor_validator_sha256":DONOR,
            "producer":{k:os.environ.get(k) for k in
                ("GITHUB_REPOSITORY","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_SHA")}})
        for relative in [*(m.replace(".","/")+".lean" for m in (OWNED,*DEPS)),
                         *CONFIGS,"tools/lean/ci.py","tools/lean/lean_gate.py"]:
            save(evidence/"proof-source"/relative,(repo/relative).read_bytes())
        for name in ("validate.py","transport.py","donor_validate.py","ImportHeaders.lean"):
            save(evidence/"executed-helper"/name,(helper/name).read_bytes())
        downloads = state/"downloads"
        downloads.mkdir()
        github = transport.Github(os.environ.pop("GH_TOKEN",""))
        archives = {}
        for label,pin in PINS.items():
            print("Authenticate original "+label+" provider",flush=True)
            path = downloads/(label+".zip")
            metadata = github.download(pin,path)
            write(evidence/"providers"/(label+".json"),metadata)
            archives[label] = path
        os.environ.pop("GITHUB_TOKEN",None)
        originals = {label:EvidenceZip(label,archives[label],evidence) for label in ("endpoint","PR77")}
        inventory, subset = checkpoint_subset(archives["checkpoint"],evidence)
        nodes, external = graph(repo,prefix,lock["packages"],helper/"ImportHeaders.lean",evidence)
        non_tau = {m for m in external if Path(nodes[m]["root"]).name != "TauCeti"}
        imported = {d for m in non_tau for d in nodes[m]["imports"] if d in non_tau}
        frontier = sorted(non_tau-imported)
        require(frontier, "Mathlib cache frontier is empty")
        env = os.environ.copy()
        for name in ("LEAN_PATH","LEAN_SRC_PATH","GH_TOKEN","GITHUB_TOKEN"):
            env.pop(name,None)
        env.update(MATHLIB_CACHE_DIR=str(state/"mathlib-cache"),MATHLIB_CACHE_PARALLEL_MAX="8")
        command = [str(prefix/"bin/lake"),"--no-cache","exe","cache","get",
                   "--repo=leanprover-community/mathlib4","--cache-from=master",*frontier]
        write(evidence/"mathlib-frontier.json",{"closure":sorted(non_tau),"frontier":frontier,"command":command})
        with (evidence/"mathlib-cache.log").open("wb") as log:
            completed = subprocess.run(command,cwd=repo,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=2400)
        require(completed.returncode == 0, "Official Mathlib cache failed; no proof-build fallback")
        donor = import_file("pinned_donor",helper/"donor_validate.py")
        donor.restore_tauceti({"expected_artifacts":{m:{} for m in external if
                              Path(nodes[m]["root"]).name == "TauCeti"}},repo,state,evidence,prefix)
        for package in lock["packages"]:
            root = repo/".lake/packages"/package["name"]
            require(output(["git","rev-parse","HEAD"],root) == package["rev"],
                    "Package revision changed during cache restoration")
            subprocess.run(["git","diff","--exit-code","HEAD","--"],cwd=root,check=True)
        fixed_pins = {
            repo/Path(*OWNED.split(".")).with_suffix(".lean"):OWNED_SHA,
            repo/"tools/lean/ci.py":COMMON,
            repo/"tools/lean/lean_gate.py":GATE,
            prefix/"bin/lean":COMPILER,
            helper/"donor_validate.py":DONOR,
        }
        require(all(digest(path) == expected for path,expected in fixed_pins.items()),
                "Owned source/controller/gate/compiler changed during cache restoration")
        require(transport.blob_ids((helper/"transport.py").read_bytes())["git_blob_sha1"] == TRANSPORT_GIT and
                transport.blob_ids((helper/"ImportHeaders.lean").read_bytes())["git_blob_sha1"] == HEADERS_GIT,
                "Reusable helper source changed during cache restoration")
        before = qualify(repo,prefix,nodes,external,originals,inventory,subset,evidence)
        before.update({str(path):expected for path,expected in fixed_pins.items()})
        before[str(helper/"transport.py")] = digest(helper/"transport.py")
        before[str(helper/"ImportHeaders.lean")] = digest(helper/"ImportHeaders.lean")
        for package in lock["packages"]:
            root = repo/".lake/packages"/package["name"]
            for name in ("lakefile.lean","lakefile.toml","lean-toolchain","lake-manifest.json"):
                path = root/name
                if path.is_file():
                    before[str(path)] = digest(path)
        write(evidence/"input-before.json",before)
        run = evidence/"common-strict-run"
        run.mkdir()
        plan_cmd = [sys.executable,str(repo/"tools/lean/ci.py"),"--repo",str(repo),
                    "--state",str(state),"plan","--module",OWNED,"--output",str(run/"plan.json")]
        subprocess.run(plan_cmd,cwd=repo,check=True)
        plan = json.loads((run/"plan.json").read_bytes())
        require(plan["roots"] == [OWNED] and plan["audits"] == [] and
                not plan["whole_project"] and plan["source_commit"] == SOURCE and
                plan["source_sha256"] == {OWNED:OWNED_SHA}, "Diagnostic plan scope/source differs")
        gate = state/"lean_gate.py"
        shutil.copyfile(repo/"tools/lean/lean_gate.py",gate)
        gate.chmod(0o755)
        env = os.environ.copy()
        env.update(LEAN=str(gate),JAIN_REAL_LEAN=str(prefix/"bin/lean"),
                   JAIN_LEAN_SLOTS=str(state/"slots"),JAIN_LEAN_JOBS="1",JAIN_LEAN_MEMORY_MIB="6000")
        command = [sys.executable,str(repo/"tools/lean/ci.py"),"--repo",str(repo),
                   "--state",str(state),"_strict","--plan",str(run/"plan.json"),
                   "--run",str(run),"--memory-mib","6000"]
        write(evidence/"owned-invocation.json",{"command":command,"plan_command":plan_cmd,
             "gate_path":str(gate),"gate_sha256":digest(gate),"memory_mib":6000,"workers":1,
             "timeout_seconds":900,"environment_keys":{k:env[k] for k in
              ("LEAN","JAIN_REAL_LEAN","JAIN_LEAN_SLOTS","JAIN_LEAN_JOBS","JAIN_LEAN_MEMORY_MIB")}})
        summary.update(status="diagnostic-running",owned_compiler_invoked=True)
        write(evidence/"summary.json",summary)
        start = time.time()
        with (evidence/"strict-driver.log").open("wb") as log:
            process = subprocess.Popen(command,cwd=repo,env=env,stdout=log,stderr=subprocess.STDOUT,
                                       start_new_session=True)
            try:
                code = process.wait(timeout=900)
            except subprocess.TimeoutExpired:
                # The unchanged ci.py SIGTERM handler cleans up its owned compiler group.
                process.terminate()
                try:
                    process.wait(timeout=25)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid,signal.SIGKILL)
                    process.wait()
                code = 124
        after = {name:digest(Path(name)) for name in before}
        write(evidence/"input-after.json",after)
        stable = before == after and digest(gate) == GATE
        summary.update(status="diagnostic-passed-review-required" if code == 0 and stable else "diagnostic-failed",
                       exit_code=code,inputs_stable=stable,elapsed_seconds=time.time()-start)
        write(evidence/"summary.json",summary)
        for log in sorted((run/"logs").glob("*.log")):
            print(log.read_text(errors="replace"),flush=True)
        print(json.dumps(summary),flush=True)
        return 0 if code == 0 and stable else 1
    except Exception as error:
        summary.update(status="admission-or-diagnostic-error",
                       error_class=type(error).__name__,
                       reason=str(error) if isinstance(error,transport.Rejected) else "See retained bounded stage logs")
        write(evidence/"summary.json",summary)
        print(json.dumps(summary),flush=True)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
