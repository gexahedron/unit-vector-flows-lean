#!/usr/bin/env python3
"""Qualify the separate current StageClass dependency context, without installing it.

Every selected source, physical companion, imported byte, and original source
or hydration record is checked. This does not invoke Lean, combine the older
ChartIndex context, or accept any mathematical action. Historical source/cache
qualification is kept distinct from fresh compiler receipts.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import resource
import sqlite3
import tarfile
import time
import zipfile

HERE = Path(__file__).resolve().parent
PLANNER = HERE / "native_interior_current_cohort_review_d032.py"
PLANNER_SHA = "5ed9075bf9fce5f6b9910c50f82a611dc6f50a679c8a4290325bc97be9421687"
BASE = Path("/workspace/library-files/jain-39a2-intermediate-cache/hosted-packets/hosted-0ac9")
EVIDENCE = BASE / "evidence"
MAIN_EXPORT = Path("/workspace/library-files/jain-ba51-checkpoint-recovery")
CURRENT_EXPORT = Path("/workspace/library-files/jain-ba51-current-cache-recovery")
PACKAGES = Path("/workspace/scratch/c70ead4e90cf/jain-paper-gap/.lake/packages")
RUNTIME = Path("/workspace/library-files/jain-0b33-runtime-wwot0pf9/toolchain")
RECOVERED = Path("/workspace/library-files/jain-39a2-intermediate-cache/recovery/bodies/.lake/build/lib/lean")
ORIGINAL_TRANSPORT = Path("/workspace/library-files/jain-d032-local/current-cohort-review/original-external-metadata-16251340021")
ORIGINAL_EXPORT_SHA = "a34a4a2a6b2df381fb55a86897bc3af6b4c03ab2434659271535375c23cef1c4"
ORIGINAL_EXPORT_BYTES = 35295259
COMPILER_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
SQUARE_RECEIPT_SHA = "e7a792a4cb4d5949bdb36614a5604eb044487ffbf1782ea16993a54a52786657"
GRAPH_SHA = "a9c43416fa036ba8f5d2f8f51ddeeb7f100375cada3c2f74f860aebd8eca1b86"
EXPORT_PINS = {
    MAIN_EXPORT: ("179c4fd8b635761a93122e084706494f544bbdb2bd26252ad69e40bd29c8ec13", 48252778903),
    CURRENT_EXPORT: ("a302e4bbf395baf257d95c47f59b68823eab14aa71a686f88fbcf77cb3d86883", 48259768148),
}
PROVIDER_PINS = {
    48231031788: ("c3040201d0ef356a5fbe4822540f8fc8c00ead0f", "success"),
    48236704589: ("3ff45b9f05951aacf3dc135c699414582e655c1d", "failure"),
    48252778903: ("8da50d4a1b09a117f13b6cebc3ea5eec0c219463", "success"),
    48259768148: ("4d68b81ec6feb71b79b34b0ded9ced46053d66a1", "success"),
}


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def digest_stream(stream):
    digest, size = hashlib.sha256(), 0
    while block := stream.read(1024 * 1024):
        digest.update(block)
        size += len(block)
    return digest.hexdigest(), size


def top_entries(path, key):
    """Stream entries of a pinned, two-space-indented JSON object field."""
    active, entry, found = False, [], False
    with Path(path).open() as stream:
        for line in stream:
            if not active:
                if line == f'  "{key}": {{\n':
                    active, found = True, True
                continue
            if line in ("  },\n", "  }\n"):
                if entry:
                    yield next(iter(json.loads("{" + "".join(entry).rstrip().removesuffix(",") + "}").items()))
                return
            if line.startswith('    "'):
                if entry:
                    yield next(iter(json.loads("{" + "".join(entry).rstrip().removesuffix(",") + "}").items()))
                entry = [line]
            elif entry:
                entry.append(line)
            if sum(map(len, entry)) > 2 * 1024**2:
                raise ValueError("An individual streamed metadata record exceeds 2 MiB")
    if not found:
        raise ValueError("Missing original object field: " + key)


def top_small(path, key):
    lines, active = [], False
    with Path(path).open() as stream:
        for line in stream:
            if not active:
                if line.startswith('  "' + key + '":'):
                    active, lines = True, [line]
                else:
                    continue
            elif line.startswith('  "') or line == "}\n":
                break
            else:
                lines.append(line)
            if sum(map(len, lines)) > 1024**2:
                raise ValueError("Requested scalar metadata field exceeds 1 MiB")
    if not active:
        raise ValueError("Missing metadata field: " + key)
    return json.loads("{" + "".join(lines).rstrip().removesuffix(",") + "}")[key]


def canonical_path(path, source=False):
    if "/.lake/packages/" in path:
        tail = path.split("/.lake/packages/", 1)[1]
        package, relative = tail.split("/", 1)
        if not source:
            marker = ".lake/build/lib/lean/"
            if not relative.startswith(marker):
                raise ValueError("Unknown package artifact path: " + path)
            relative = relative.removeprefix(marker)
        return "package:" + package + ":" + relative
    marker = "/src/lean/" if source else "/lib/lean/"
    if "/JainFirst/" in path:
        return "project:JainFirst/" + path.split("/JainFirst/", 1)[1]
    if path.startswith("JainFirst/"):
        return "project:" + path
    if marker in path:
        return "runtime:" + path.rsplit(marker, 1)[1]
    raise ValueError("Unrecognized original path: " + path)


def normalized(mapping, source=False):
    result = {}
    for path, digest in mapping.items():
        key = canonical_path(path, source)
        if key in result and result[key] != digest:
            raise ValueError("Two original bytes for one logical input: " + key)
        result[key] = digest
    return result


def source_path(repo, key):
    if key.startswith("project:"):
        return repo / key.removeprefix("project:")
    if key.startswith("runtime:"):
        return RUNTIME / "src/lean" / key.removeprefix("runtime:")
    _, package, relative = key.split(":", 2)
    return PACKAGES / package / relative


def project_file(recorded):
    original_prefix = "/tmp/jain-39a2-dependency-recovery/namespace/"
    if recorded.startswith(original_prefix):
        return RECOVERED / recorded.removeprefix(original_prefix)
    return Path(recorded)


def checked_zip(path, record):
    if path.stat().st_size != record["size_in_bytes"] or "sha256:" + sha(path) != record["digest"]:
        raise ValueError("Actual provider ZIP differs: " + str(path))
    with zipfile.ZipFile(path) as archive:
        names = [entry.filename for entry in archive.infolist()]
        if len(names) != len(set(names)):
            raise ValueError("Duplicate provider ZIP member")
        for name in names:
            p = Path(name)
            if p.is_absolute() or ".." in p.parts:
                raise ValueError("Unsafe provider member")
    return {"artifact": record["id"], "bytes": record["size_in_bytes"],
            "sha256": record["digest"].removeprefix("sha256:")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path("/home/agent/jain-d032/repo"))
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_AS, (192 * 1024**2, 192 * 1024**2))
    if sha(PLANNER) != PLANNER_SHA:
        raise ValueError("Reviewed discovery helper changed")
    spec = importlib.util.spec_from_file_location("current_cohort_discovery", PLANNER)
    discovery = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(discovery)
    if sha(discovery.NATIVE_DB) != discovery.NATIVE_DB_SHA:
        raise ValueError("Sealed native candidate database changed")
    if sha(RUNTIME / "bin/lean") != COMPILER_SHA:
        raise ValueError("Pinned compiler bytes differ")
    args.output.mkdir(parents=True, exist_ok=True)
    args.work.parent.mkdir(parents=True, exist_ok=True)
    if args.work.exists():
        raise ValueError("Refusing to overwrite an existing review workspace")
    work = sqlite3.connect(args.work)
    work.execute("PRAGMA journal_mode=OFF")
    work.execute("PRAGMA synchronous=OFF")
    work.execute("PRAGMA cache_size=-2048")
    work.executescript("""
        CREATE TABLE observed(path TEXT PRIMARY KEY,resolved TEXT,stamp TEXT,sha TEXT,bytes INTEGER);
        CREATE TABLE authority(kind TEXT,module TEXT,payload TEXT,PRIMARY KEY(kind,module));
        CREATE TABLE inherited(relative TEXT PRIMARY KEY,sha TEXT);
        CREATE TABLE external(logical TEXT PRIMARY KEY,sha TEXT,path TEXT);
    """)
    native = discovery.open_db(discovery.NATIVE_DB)
    sources = discovery.source_closure(args.repo, [discovery.STAGE])
    if len(sources) != 2176 or hashlib.sha256(discovery.canonical(sources)).hexdigest() != discovery.SOURCE_DIGESTS[discovery.STAGE]:
        raise ValueError("StageClass source closure changed")
    providers = args.repo / "docs/validation/native-interior-charts-d032/current-cohort-provider"
    artifacts, provider_files = {}, {}
    for run, (head, conclusion) in PROVIDER_PINS.items():
        run_path, art_path = providers / f"{run}-run.json", providers / f"{run}-artifacts.json"
        producer, catalog = json.loads(run_path.read_bytes()), json.loads(art_path.read_bytes())
        if (producer["id"] != run or producer["head_sha"] != head or producer["run_attempt"] != 1
                or producer["status"] != "completed" or producer["conclusion"] != conclusion
                or producer["event"] != "push" or producer["repository"]["full_name"] != "gexahedron/unit-vector-flows-lean"):
            raise ValueError("Wrong authenticated provider identity")
        if len(catalog["artifacts"]) != catalog["total_count"]:
            raise ValueError("Incomplete provider catalogue")
        for item in catalog["artifacts"]:
            if item["expired"] or item["workflow_run"]["id"] != run or item["workflow_run"]["head_sha"] != head:
                raise ValueError("Wrong artifact provider identity")
            artifacts[item["id"]] = item
        provider_files[str(run_path)] = sha(run_path)
        provider_files[str(art_path)] = sha(art_path)

    original_export = ORIGINAL_TRANSPORT / "dependency-export.json"
    zip_receipts = [checked_zip(ORIGINAL_TRANSPORT / "artifact.zip", artifacts[16251340021]),
                    checked_zip(BASE.with_suffix(".zip"), artifacts[16252209941])]
    with zipfile.ZipFile(ORIGINAL_TRANSPORT / "artifact.zip") as archive:
        digest, size = digest_stream(archive.open("dependency-export.json"))
        if (digest, size) != (ORIGINAL_EXPORT_SHA, ORIGINAL_EXPORT_BYTES):
            raise ValueError("Original dependency transport metadata member differs")
    if original_export.stat().st_size != ORIGINAL_EXPORT_BYTES or sha(original_export) != ORIGINAL_EXPORT_SHA:
        raise ValueError("Saved original dependency transport metadata differs")
    original_expected = {
        "schema": "jain-39a2-native-dependency-cache-export-v1",
        "acceptance": "dependency-progress-only-no-owned-roots",
        "compiler_sha256": COMPILER_SHA,
        "donor_commit": "8dff0128950400292d98f16e584be93e058ac31e",
        "proof_commit": "97e6f22afdf2912aba9f2cba4dfe3098a1c77c26",
        "source_count": 3084, "qualified_count": 3084,
        "missing_body_modules": [], "excluded_transitive_modules": [],
    }
    for key, wanted in original_expected.items():
        if top_small(original_export, key) != wanted:
            raise ValueError("Original dependency transport identity differs: " + key)
    original_modules = set()
    for module, row in top_entries(original_export, "modules"):
        if module in original_modules:
            raise ValueError("Duplicate original dependency transport module")
        original_modules.add(module)
        if module in sources:
            work.execute("INSERT INTO authority VALUES(?,?,?)",
                         ("original-dependency-transport", module, json.dumps(row)))
    if len(original_modules) != 3084:
        raise ValueError("Incomplete original dependency transport module inventory")
    with zipfile.ZipFile(BASE.with_suffix(".zip")) as archive:
        if archive.read("packet/manifest.json") != (EVIDENCE / "manifest.json").read_bytes():
            raise ValueError("Hosted manifest is not the actual provider member")
        manifest = json.loads(archive.read("packet/manifest.json"))
        inner = archive.open("packet/evidence.tar.gz")
        expected = manifest["files"]
        observed = set()
        with tarfile.open(fileobj=inner, mode="r|gz") as tar:
            for entry in tar:
                if not entry.isfile() or entry.name.startswith("/") or ".." in Path(entry.name).parts:
                    raise ValueError("Unsafe scoped original metadata member")
                if entry.name == "manifest.json":
                    continue
                if entry.name not in expected or entry.name in observed:
                    raise ValueError("Unexpected or duplicated original metadata member")
                digest, size = digest_stream(tar.extractfile(entry))
                if (digest, size) != (expected[entry.name]["sha256"], expected[entry.name]["bytes"]):
                    raise ValueError("Original metadata tar member differs")
                observed.add(entry.name)
        if observed != set(expected):
            raise ValueError("Incomplete original metadata tar")
    for relative in ["control/source-graph.json", "run/strict-inherited.json", "control/native-hydration.json",
                     "control/runner-provenance.json", "control/provenance.json"]:
        if sha(EVIDENCE / relative) != manifest["files"][relative]["sha256"]:
            raise ValueError("Actual saved original metadata differs: " + relative)
    if sha(EVIDENCE / "control/source-graph.json") != GRAPH_SHA:
        raise ValueError("Original hosted source graph differs")
    provenance = json.loads((EVIDENCE / "control/provenance.json").read_bytes())
    runner = json.loads((EVIDENCE / "control/runner-provenance.json").read_bytes())
    if (provenance["identity"]["compiler_sha256"] != COMPILER_SHA
            or provenance["donor_run"] != 48169698680
            or provenance["donor_commit"] != "8dff0128950400292d98f16e584be93e058ac31e"
            or runner["workflow"]["GITHUB_RUN_ID"] != "48236704589"
            or runner["workflow"]["GITHUB_RUN_ATTEMPT"] != "1"
            or runner["controller_commit"] != PROVIDER_PINS[48236704589][0]
            or runner["proof_commit"] != "0ac9ed514b9c7d2f98629ae96fb9babfed430372"
            or manifest["proof_commit"] != runner["proof_commit"]
            or top_small(EVIDENCE / "control/source-graph.json", "proof_commit") != runner["proof_commit"]):
        raise ValueError("Original hosted compiler/proof/provider identities disagree")
    for config, wanted in provenance["identity"]["configuration"].items():
        if sha(args.repo / config) != wanted:
            raise ValueError("Original hosted/current compiler configuration differs")
    inherited = EVIDENCE / "run/strict-inherited.json"
    if top_small(inherited, "inputs_stable") is not True:
        raise ValueError("Original inherited inputs were not stable")
    hydration = json.loads((EVIDENCE / "control/native-hydration.json").read_bytes())
    if hydration["exit_code"] != 0 or hydration["project_compilation_permitted"] is not False:
        raise ValueError("Original cache-only hydration did not pass")
    if not {"--no-build", "--rehash", "--wfail"} <= set(hydration["command"]):
        raise ValueError("Original hydration omitted a qualification gate")
    for module, row in top_entries(EVIDENCE / "control/source-graph.json", "modules"):
        if module in sources:
            work.execute("INSERT INTO authority VALUES(?,?,?)", ("hosted-source-graph", module, json.dumps(row)))
    for _, row in top_entries(inherited, "borrowed"):
        key = canonical_path(row["source"])
        if key.startswith("project:"):
            work.execute("INSERT INTO inherited VALUES(?,?)", (key.removeprefix("project:"), row["sha256"]))

    for base, (index_hash, run) in EXPORT_PINS.items():
        index = base / "index/index.json"
        if sha(index) != index_hash or top_small(index, "inputs_stable") is not True:
            raise ValueError("Changed or unstable original export index")
        if (top_small(index, "compiler_sha256") != COMPILER_SHA or top_small(index, "validate_exit_code") != 0
                or int(top_small(index, "producer_run")) != run):
            raise ValueError("Original export qualification failed")
        if not {"--rehash", "--no-build", "--wfail"} <= set(top_small(index, "validate_command")):
            raise ValueError("Original exported target validation was weakened")
        for config, wanted in top_small(index, "pinned_inputs_sha256").items():
            if sha(args.repo / config) != wanted:
                raise ValueError("Original/current build configuration differs")
        index_bound = False
        for path in sorted((base / "zips").glob("*.zip")):
            record = artifacts[int(path.stem)]
            zip_receipts.append(checked_zip(path, record))
            with zipfile.ZipFile(path) as archive:
                names = archive.namelist()
                if "index.json" in names:
                    digest, _ = digest_stream(archive.open("index.json"))
                    if digest != index_hash:
                        raise ValueError("Export index is not the actual provider member")
                    index_bound = True
        if not index_bound:
            raise ValueError("No authenticated provider member bound the export index")
        for module, row in top_entries(index, "records"):
            if module in sources:
                work.execute("INSERT INTO authority VALUES(?,?,?)", (str(base), module, json.dumps(row)))
    work.commit()

    def observe(path, wanted):
        path = Path(path)
        resolved = str(path.resolve(strict=True))
        stat = path.stat()
        stamp = json.dumps([stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns])
        saved = work.execute("SELECT resolved,stamp,sha,bytes FROM observed WHERE path=?", (str(path),)).fetchone()
        if saved:
            if saved[:3] != (resolved, stamp, wanted):
                raise ValueError("A physical input changed or has incompatible expected bytes: " + str(path))
            return saved[3]
        actual = sha(path)
        after = path.stat()
        if actual != wanted or (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns) != tuple(json.loads(stamp)):
            raise ValueError("Physical input hash/stability failure: " + str(path))
        work.execute("INSERT INTO observed VALUES(?,?,?,?,?)", (str(path), resolved, stamp, actual, stat.st_size))
        return stat.st_size

    def external_file(key, wanted):
        previous = work.execute("SELECT sha,path FROM external WHERE logical=?", (key,)).fetchone()
        if previous:
            if previous[0] != wanted:
                raise ValueError("Conflicting external byte variants: " + key)
            return Path(previous[1])
        candidates = []
        if key.startswith("runtime:"):
            candidates.append(RUNTIME / "lib/lean" / key.removeprefix("runtime:"))
        else:
            _, package, relative = key.split(":", 2)
            for suffix in discovery.SUFFIXES:
                if relative.endswith(suffix):
                    module = relative[:-len(suffix)].replace("/", ".")
                    record = discovery.candidate(native, module)
                    if record:
                        item = record["artifacts"].get(relative)
                        if item and item["sha256"] == wanted:
                            candidates.append(Path(item["path"]))
                    break
            candidates.append(PACKAGES / package / ".lake/build/lib/lean" / relative)
        for candidate in dict.fromkeys(candidates):
            if candidate.is_file() and sha(candidate) == wanted:
                observe(candidate, wanted)
                work.execute("INSERT INTO external VALUES(?,?,?)", (key, wanted, str(candidate)))
                return candidate
        raise ValueError("No physical file supplies the exact external bytes: " + key)

    if sha(discovery.SQUARE_RUN / "strict-results.json") != SQUARE_RECEIPT_SHA:
        raise ValueError("The retained successful SquareHomotopy receipt changed")
    square = next(row for row in json.loads((discovery.SQUARE_RUN / "strict-results.json").read_bytes())["records"]
                  if row.get("module") == discovery.SQUARE)
    if not (square["status"] == "passed" and square["exit_code"] == 0 and square["inputs_stable"]
            and square["compiler_sha256"] == COMPILER_SHA and square["source_sha256"] == sources[discovery.SQUARE]
            and "-DwarningAsError=true" in square["compiler_command"]):
        raise ValueError("Current SquareHomotopy receipt is not a stable strict success")
    if sha(discovery.SQUARE_RUN / "logs" / (discovery.SQUARE + ".log")) != square["log_sha256"]:
        raise ValueError("Current SquareHomotopy log differs")
    selected, selected_files = {}, {}
    for module, source_hash in sources.items():
        if module in discovery.FRESH:
            continue
        if module == discovery.SQUARE:
            selected[module] = discovery.project_tuples(square["outputs_sha256"])[module]
            selected_files[module] = {suffix: discovery.SQUARE_RUN / ("strict/" + module.replace(".", "/") + suffix)
                                      for suffix in discovery.SUFFIXES}
        else:
            row = discovery.candidate(native, module)
            if row is None or row["source_sha256"] != source_hash:
                raise ValueError("Missing current-source candidate: " + module)
            selected[module] = discovery.outputs(row, module)
            selected_files[module] = {suffix: project_file(row["artifacts"][module.replace(".", "/") + suffix]["path"])
                                      for suffix in discovery.SUFFIXES}
    if len(selected) != 2173:
        raise ValueError("Changed standalone dependency frontier")

    raw_path = args.output / "current-cohort-qualified-records-d032.jsonl.gz"
    if raw_path.exists():
        raise ValueError("Refusing to replace previous qualification evidence")
    counts = {"modules": 0, "project_import_six_tuples": 0, "output_companions": 0,
              "source_inputs": 0, "imported_files": 0, "hosted_source_hydration": 0,
              "main_export": 0, "current_export": 0, "fresh_local_square": 0}
    original_map_counts = {"modules": 0, "source_inputs": 0, "imported_files": 0, "output_companions": 0}
    original_external = {}
    started = time.time()
    with raw_path.open("xb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", mtime=0) as writer:
        for module in sorted(selected):
            if module == discovery.SQUARE:
                imported, source_inputs, origin = square["imports_sha256"], {}, "fresh_local_square"
                original = {"strict_results": str(discovery.SQUARE_RUN / "strict-results.json"),
                            "sha256": sha(discovery.SQUARE_RUN / "strict-results.json")}
            else:
                row = discovery.candidate(native, module)
                imported, source_inputs = row["import_artifacts_sha256"], row["source_inputs"]
                provenance = row["provenance"]
                if provenance["kind"] == "previous-qualified-receipt":
                    if str(provenance.get("producer")) != "48231031788":
                        raise ValueError("Wrong original dependency transport producer")
                    transport_authority = work.execute("SELECT payload FROM authority WHERE kind=? AND module=?",
                                                       ("original-dependency-transport", module)).fetchone()
                    if transport_authority is None:
                        raise ValueError("No original dependency transport record: " + module)
                    transport = json.loads(transport_authority[0])
                    transport_imports = normalized(transport["import_artifacts_sha256"])
                    if (transport["source_sha256"] != sources[module]
                            or canonical_path(transport["source"], True) != canonical_path(row["source"], True)
                            or canonical_path(transport["source"], True) != "project:" + module.replace(".", "/") + ".lean"
                            or normalized(transport["source_inputs"], True) != normalized(source_inputs, True)
                            or transport_imports != normalized(imported)
                            or len(transport_imports) != len(transport["import_artifacts_sha256"])
                            or len(transport_imports) != len(imported)
                            or normalized(transport["artifacts"]) != normalized({k: v["sha256"] for k, v in row["artifacts"].items()})
                            or set(transport["project_imports"]) != set(discovery.project_tuples(imported))):
                        raise ValueError("Complete original source/import/output maps differ: " + module)
                    original_map_counts["modules"] += 1
                    original_map_counts["source_inputs"] += len(transport["source_inputs"])
                    original_map_counts["imported_files"] += len(transport_imports)
                    original_map_counts["output_companions"] += len(transport["artifacts"])
                    for logical, digest in transport_imports.items():
                        if not logical.startswith("project:"):
                            previous = original_external.setdefault(logical, digest)
                            if previous != digest:
                                raise ValueError("Original external transport variants conflict: " + logical)
                    authority = work.execute("SELECT payload FROM authority WHERE kind=? AND module=?",
                                             ("hosted-source-graph", module)).fetchone()
                    if authority is None:
                        raise ValueError("No original hosted source record: " + module)
                    original = json.loads(authority[0])
                    if original["source_sha256"] != sources[module] or normalized(original["source_inputs"], True) != normalized(source_inputs, True):
                        raise ValueError("Original hosted source/input record differs: " + module)
                    if set(original["project_imports"]) != set(discovery.project_tuples(imported)):
                        raise ValueError("Original project import names differ: " + module)
                    for target, wanted in {**{module: selected[module]}, **discovery.project_tuples(imported)}.items():
                        for suffix, digest in wanted.items():
                            reference = work.execute("SELECT sha FROM inherited WHERE relative=?", (target.replace(".", "/") + suffix,)).fetchone()
                            if reference is None or reference[0] != digest:
                                raise ValueError("Original inherited compiled bytes differ: " + target + suffix)
                    original = {"source_hydration": original, "dependency_transport": transport}
                    origin = "hosted_source_hydration"
                else:
                    base = MAIN_EXPORT if provenance["kind"] == "bounded-main-export" else CURRENT_EXPORT
                    authority = work.execute("SELECT payload FROM authority WHERE kind=? AND module=?", (str(base), module)).fetchone()
                    if authority is None:
                        raise ValueError("No original qualified export record: " + module)
                    original = json.loads(authority[0])
                    expected_outputs = {k.removeprefix("namespace/"): v for k, v in original["artifacts_sha256"].items()}
                    if (original["source_sha256"] != sources[module]
                            or normalized(original["imports_sha256"]) != normalized(imported)
                            or expected_outputs != {k: v["sha256"] for k, v in row["artifacts"].items()}):
                        raise ValueError("Original export source/import/output record differs: " + module)
                    origin = "main_export" if base == MAIN_EXPORT else "current_export"
            counts[origin] += 1
            physical_outputs = {}
            for suffix, digest in selected[module].items():
                path = selected_files[module][suffix]
                size = observe(path, digest)
                physical_outputs[suffix] = {"path": str(path), "sha256": digest, "bytes": size}
                counts["output_companions"] += 1
            for key, wanted in normalized(source_inputs, True).items():
                observe(source_path(args.repo, key), wanted)
                counts["source_inputs"] += 1
            for dependency, wanted in discovery.project_tuples(imported).items():
                if set(wanted) != set(discovery.SUFFIXES) or selected.get(dependency) != wanted:
                    raise ValueError("Standalone imported project variant is inconsistent: " + dependency)
                counts["project_import_six_tuples"] += 1
            physical_inputs = {}
            for path, digest in imported.items():
                key = canonical_path(path)
                split = discovery.split_project(path)
                target = selected_files[split[0]][split[1]] if split else external_file(key, digest)
                observe(target, digest)
                physical_inputs[key] = {"path": str(target), "sha256": digest}
                counts["imported_files"] += 1
            record = {"module": module, "source_sha256": sources[module], "qualification_kind": origin,
                      "original_record": original, "original_candidate_provenance": None if module == discovery.SQUARE else row["provenance"],
                      "outputs": physical_outputs, "imports": physical_inputs,
                      "acceptance": "separate coherent dependency context only; not a fresh owned-root proof"}
            writer.write(discovery.canonical(record) + b"\n")
            counts["modules"] += 1
            if counts["modules"] % 200 == 0:
                work.commit()
                print(json.dumps({"checked_modules": counts["modules"], "elapsed_seconds": time.time() - started}), flush=True)
    for path, resolved, stamp in work.execute("SELECT path,resolved,stamp FROM observed"):
        current = Path(path)
        stat = current.stat()
        if (str(current.resolve(strict=True)) != resolved
                or [stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns] != json.loads(stamp)):
            raise ValueError("A physical observation changed before qualification ended: " + path)
    if discovery.source_closure(args.repo, [discovery.STAGE]) != sources or sha(discovery.NATIVE_DB) != discovery.NATIVE_DB_SHA:
        raise ValueError("Current source/candidate inputs changed")
    if original_map_counts != {"modules": 1801, "source_inputs": 10441, "imported_files": 62646, "output_companions": 10806}:
        raise ValueError("Original inherited map coverage changed")
    if len(original_external) != 6072 or sum(key.startswith("runtime:") for key in original_external) != 6:
        raise ValueError("Original external/runtime input coverage changed")
    report = {
        "schema": "native-interior-current-cohort-qualification-d032/v1",
        "status": "separate-current-stageclass-dependency-candidates-qualified",
        "acceptance": "candidate records only; no installed namespace, owned proof, or combined 18-plus-audit namespace acceptance",
        "namespace_installed": False, "lean_invoked": False,
        "remaining_prelaunch_gate": "Prepare complete private package views and verify actual first-root Lean resolutions before compiling in this separate context.",
        "source_modules": len(sources), "source_closure_sha256": discovery.SOURCE_DIGESTS[discovery.STAGE],
        "fresh_frontier": discovery.FRESH, "counts": counts,
        "unique_physical_files": work.execute("SELECT count(*) FROM observed").fetchone()[0],
        "unique_external_inputs": work.execute("SELECT count(*) FROM external").fetchone()[0],
        "physical_inputs_stable": True, "compiler_sha256": COMPILER_SHA,
        "explicit_path_relocation": {"original": "/tmp/jain-39a2-dependency-recovery/namespace/",
                                     "retained": str(RECOVERED), "all_expected_hashes_preserved": True},
        "recipe_sha256": sha(Path(__file__)), "planning_recipe_sha256": PLANNER_SHA,
        "native_database_sha256": discovery.NATIVE_DB_SHA, "provider_files": provider_files,
        "current_square_receipt_sha256": SQUARE_RECEIPT_SHA,
        "provider_zips": zip_receipts, "original_hosted_source_graph_sha256": GRAPH_SHA,
        "original_inherited_maps": {"provider_run": 48231031788, "artifact_id": 16251340021,
                                    "metadata_bytes": ORIGINAL_EXPORT_BYTES, "metadata_sha256": ORIGINAL_EXPORT_SHA,
                                    "proof_commit": original_expected["proof_commit"], "counts": original_map_counts,
                                    "unique_external_inputs": len(original_external), "unique_runtime_inputs": 6,
                                    "complete_normalized_maps_equal": True},
        "full_records": {"file": raw_path.name, "bytes": raw_path.stat().st_size, "sha256": sha(raw_path)},
        "provenance_limits": [
            "48231031788 is the earlier dependency transport; 48236704589 is the later hosted source/hydration packet.",
            "The later hosted run failed its own proof work. Its stable inherited inventory and successful no-build hydration certify dependency progress only.",
            "1,801 inherited rows use exact original per-module source/import/output maps plus source-graph and hydration qualification, not invented fresh compiler receipts.",
            "This context differs from all 408 shared ChartIndex dependency tuples and is not installed or composed with that old context.",
        ],
        "max_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        "elapsed_seconds": time.time() - started,
    }
    discovery.write(args.output / "current-cohort-qualification-d032.json", report)
    work.commit()
    print(json.dumps({"status": report["status"], "counts": counts, "max_rss_kib": report["max_rss_kib"],
                      "external_files": report["unique_external_inputs"], "elapsed_seconds": report["elapsed_seconds"]}))


if __name__ == "__main__":
    main()
