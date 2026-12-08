#!/usr/bin/env python3
"""Read-only CI cache export for the disc-scale-frames contribution.

No Lean build is run. Native Lake output recipes and the artifacts they name
are transported with the existing ci.py checkpoint format. Consumers must
restore every part before asking Lake to recheck the current source inputs.
"""
from __future__ import annotations

import argparse
import contextlib
import importlib.util
import json
import os
from pathlib import Path
import re
import tarfile
import tempfile
import urllib.error
import urllib.request


HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("jain_common_ci", HERE / "ci.py")
ci = importlib.util.module_from_spec(spec)
assert spec.loader is not None
spec.loader.exec_module(ci)

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/disc-scale-frames-20261208-2b0b"
PR_NUMBER = 119
FORMAT = "disc-scale-frames-native-cache-2b0b/v1"
MIB = 1024**2
ARTIFACT = re.compile(r"[0-9a-f]{16}\.(?:olean(?:\.(?:server|private))?|ilean|c|ir(?:\.sig)?)")
RECIPE = re.compile(r"[0-9a-f]{16}\.json")


def github_output(name: str, value: str) -> None:
    output = os.environ.get("GITHUB_OUTPUT")
    if output:
        if "\n" in value or "\r" in value:
            raise ValueError("Invalid multiline workflow output")
        with Path(output).open("a") as f:
            f.write(f"{name}={value}\n")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def github_get(path: str, *, log: bool = False) -> bytes:
    """Send credentials only to api.github.com, never to its log redirect."""
    token = os.environ.get("GH_TOKEN")
    if not token:
        raise ValueError("The read-only workflow token is required")
    request = urllib.request.Request(
        f"https://api.github.com/repos/{REPOSITORY}/{path}",
        headers={"Authorization": f"Bearer {token}",
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28"},
    )
    try:
        with urllib.request.build_opener(NoRedirect).open(request, timeout=60) as response:
            return response.read()
    except urllib.error.HTTPError as error:
        if not log or error.code not in (301, 302, 303, 307, 308):
            raise
        location = error.headers.get("Location", "")
        if not location.startswith("https://"):
            raise ValueError("Unexpected non-HTTPS GitHub log redirect") from error
        with urllib.request.urlopen(location, timeout=60) as response:
            return response.read()


def producer(args) -> None:
    """Authenticate the exact cache key against one completed, reviewed CI run."""
    run = json.loads(github_get(f"actions/runs/{args.run_id}"))
    if (run["id"] != args.run_id or run["head_sha"] != args.head_sha
            or run["head_branch"] != BRANCH or run["event"] != "pull_request"
            or run["head_repository"]["full_name"] != REPOSITORY
            or run["path"] != ".github/workflows/lean-ci.yml"
            or run["status"] != "completed"
            or not any(p["number"] == PR_NUMBER for p in run["pull_requests"])):
        raise ValueError("Producer is not the completed, expected same-PR Lean CI run")
    attempt = run["run_attempt"]
    jobs = json.loads(github_get(f"actions/runs/{args.run_id}/attempts/{attempt}/jobs?per_page=100"))
    if jobs["total_count"] != len(jobs["jobs"]):
        raise ValueError("Unexpected paginated producer job list")
    verified = []
    args.output.mkdir(parents=True, exist_ok=True)
    for job in jobs["jobs"]:
        saved = [s for s in job["steps"] if s["name"] ==
                 "Preserve incremental progress, including failed builds"]
        if not saved or saved[0]["conclusion"] != "success":
            continue
        log = github_get(f"actions/jobs/{job['id']}/logs", log=True)
        text = log.decode("utf-8-sig")
        keys = re.findall(r"Cache saved with key: (lean-v1-[0-9a-f]{32}-[0-9a-f]{40}-[0-9]+)", text)
        if len(set(keys)) != 1:
            raise ValueError("Producer log must identify exactly one successfully saved cache")
        path = args.output / f"producer-job-{job['id']}.log"
        path.write_bytes(log)
        verified.append({"job_id": job["id"], "cache_key": keys[0],
                         "log_file": path.name, "log_sha256": ci.digest(path)})
    if len(verified) != 1:
        raise ValueError("Exactly one successful Lean CI cache producer is required")
    current = ci.identity(args.repo)
    if not verified[0]["cache_key"].startswith(f"lean-v1-{ci.abi_key(current)}-"):
        raise ValueError("Producer cache has a different compiler/configuration identity")
    provenance = {
        "schema": FORMAT, "repository": REPOSITORY, "pull_request": PR_NUMBER,
        "producer_run_id": args.run_id, "producer_run_attempt": attempt,
        "producer_run_url": run["html_url"], "producer_source_commit": args.head_sha,
        "producer_workflow": run["path"], "producer_conclusion": run["conclusion"],
        "identity": current, **verified[0],
        "acceptance": "cache-progress-only-no-mathematical-acceptance",
    }
    ci.write_json(args.output / "producer.json", provenance)
    github_output("cache_key", provenance["cache_key"])
    print(json.dumps({"producer_run_id": args.run_id, "cache_key": provenance["cache_key"]}))


def regular(path: Path) -> None:
    if not path.is_file() or path.is_symlink():
        raise ValueError(f"Expected a regular immutable cache file: {path}")


def project_imports(source: str) -> list[str]:
    """Read only Lean's import header, respecting nested block and line comments."""
    depth = 0
    result = []
    for line in source.splitlines():
        plain, position = [], 0
        while position < len(line):
            markers = [(line.find(token, position), token) for token in ("/-", "-/", "--")]
            markers = [(p, token) for p, token in markers if p >= 0]
            if not markers:
                if depth == 0:
                    plain.append(line[position:])
                break
            offset, token = min(markers)
            if depth == 0:
                plain.append(line[position:offset])
            if token == "/-":
                if depth == 0:
                    plain.append(" ")
                depth += 1
            elif token == "-/" and depth:
                depth -= 1
                if depth == 0:
                    plain.append(" ")
            elif token == "--" and depth == 0:
                break
            position = offset + len(token)
        text = "".join(plain).strip()
        if not text or text in ("module", "prelude"):
            continue
        match = re.fullmatch(r"(?:public\s+|private\s+)?import\s+(?:all\s+)?(.+)", text)
        if not match:
            break
        for module in match.group(1).split():
            if module == "JainFirst" or module.startswith("JainFirst."):
                if not ci.MODULE.fullmatch(module):
                    raise ValueError(f"Unsupported project import syntax: {text}")
                result.append(module)
    return result


def project_closure(repo: Path, contribution: Path) -> tuple[list[str], dict[str, str]]:
    specification = json.loads(contribution.read_text())
    roots = sorted(set(specification["roots"] + specification["audits"]))
    remaining = list(roots)
    hashes = {}
    while remaining:
        module = remaining.pop()
        if module in hashes:
            continue
        path = ci.module_source(repo, module)
        hashes[module] = ci.digest(path)
        remaining.extend(project_imports(path.read_text()))
    return roots, dict(sorted(hashes.items()))


def selected_files(cache: Path, required_modules: set[str] | None = None) -> list[Path]:
    """Select complete native jain_first output recipes without interpreting Lean proofs."""
    recipes = cache / "outputs" / "jain_first"
    if not recipes.is_dir() or recipes.is_symlink():
        raise ValueError("Missing native jain_first output recipes")
    selected = set()
    for recipe in sorted(recipes.iterdir()):
        regular(recipe)
        if not RECIPE.fullmatch(recipe.name):
            raise ValueError(f"Unexpected recipe filename: {recipe.name}")
        value = json.loads(recipe.read_text())
        if value.get("schemaVersion") != "2026-02-25" or value.get("service") is not None:
            raise ValueError(f"Unsupported native local-output recipe: {recipe.name}")
        data = value.get("data")
        if not isinstance(data, dict) or set(data) - {"o", "i", "r", "rs", "c", "m"}:
            raise ValueError(f"Unexpected native output recipe fields: {recipe.name}")
        if not isinstance(data.get("o"), list) or not data["o"]:
            raise ValueError(f"Native recipe lacks Lean outputs: {recipe.name}")
        if "m" in data and not isinstance(data["m"], bool):
            raise ValueError(f"Invalid module flag in recipe: {recipe.name}")
        if required_modules is not None:
            name = data.get("i")
            if not isinstance(name, str) or not ARTIFACT.fullmatch(name) or not name.endswith(".ilean"):
                raise ValueError(f"Native recipe lacks its module-identifying ilean: {recipe.name}")
            ilean = cache / "artifacts" / name
            regular(ilean)
            module = json.loads(ilean.read_text()).get("module")
            if not isinstance(module, str) or not ci.MODULE.fullmatch(module):
                raise ValueError(f"Invalid project module in native ilean: {name}")
            if module not in required_modules:
                continue
        names = list(data["o"]) + [data[k] for k in ("i", "r", "rs", "c") if k in data]
        for name in names:
            if not isinstance(name, str) or not ARTIFACT.fullmatch(name):
                raise ValueError(f"Invalid native artifact name in {recipe.name}")
            path = cache / "artifacts" / name
            regular(path)
            selected.add(path)
        selected.add(recipe)
    if not selected:
        raise ValueError("Empty project cache export")
    return sorted(selected)


@contextlib.contextmanager
def cache_override(path: Path):
    previous = os.environ.get("JAIN_LEAN_CACHE")
    os.environ["JAIN_LEAN_CACHE"] = str(path)
    try:
        yield
    finally:
        if previous is None:
            os.environ.pop("JAIN_LEAN_CACHE", None)
        else:
            os.environ["JAIN_LEAN_CACHE"] = previous


def pack(args) -> None:
    provenance = json.loads(args.provenance.read_text())
    identity = ci.identity(args.repo)
    abi = ci.abi_key(identity)
    if (provenance["schema"] != FORMAT or provenance["identity"] != identity
            or provenance["cache_key"] != args.matched_cache_key):
        raise ValueError("Restored cache does not match the reviewed producer or current ABI")
    source = args.cache_root.resolve() / abi
    roots, source_hashes = project_closure(args.repo, args.contribution)
    files = selected_files(source, set(source_hashes))
    limit = args.part_limit_mib * MIB
    # Reserve space for tar headers and ci.py's authenticated JSON inventory.
    budget = limit - 10 * MIB
    if budget <= 0:
        raise ValueError("Part size must exceed 10 MiB")
    parts, group, size = [], [], 0
    for path in files:
        file_size = path.stat().st_size
        if file_size > budget:
            raise ValueError(f"One native artifact exceeds the part budget: {path.name}")
        if group and size + file_size > budget:
            parts.append(group)
            group, size = [], 0
        group.append(path)
        size += file_size
    if group:
        parts.append(group)
    if len(parts) > args.part_count_limit:
        raise ValueError(f"Need {len(parts)} parts; workflow only uploads {args.part_count_limit}")
    args.output.mkdir(parents=True, exist_ok=True)
    manifest = {
        "schema": FORMAT, "identity": identity, "abi_key": abi,
        "producer": provenance, "exporter_source_commit": ci.output(["git", "rev-parse", "HEAD"], args.repo),
        "exporter_run_id": os.environ.get("GITHUB_RUN_ID"),
        "exporter_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "exporter_workflow_sha": os.environ.get("GITHUB_WORKFLOW_SHA"),
        "contribution": args.contribution.relative_to(args.repo).as_posix(),
        "contribution_sha256": ci.digest(args.contribution),
        "requested_roots": roots, "project_source_closure_sha256": source_hashes,
        "selected_namespace": "jain_first", "selected_recipe_count": sum(p.suffix == ".json" for p in files),
        "selected_file_count": len(files), "selected_uncompressed_bytes": sum(p.stat().st_size for p in files),
        "part_limit_bytes": limit, "parts": [],
        "consumer_requirement": "Verify producer and every part SHA256; restore all parts with tools/lean/ci.py restore; then let native Lake recheck current inputs. Fresh owned-root and axiom checks remain required.",
        "acceptance": "cache-progress-only-no-mathematical-acceptance",
    }
    for index, paths in enumerate(parts):
        filename = f"part-{index:03d}.tar.gz"
        archive = args.output / filename
        if archive.exists():
            raise ValueError(f"Refusing to overwrite an existing export: {archive}")
        with tempfile.TemporaryDirectory(prefix="native-subset-", dir=args.output) as directory:
            state = Path(directory)
            for path in paths:
                destination = state / "cache" / abi / path.relative_to(source)
                destination.parent.mkdir(parents=True, exist_ok=True)
                os.link(path, destination)
            with cache_override(state / "cache"):
                ci.pack(args.repo, state, archive)
        with tarfile.open(archive, "r:gz") as tar:
            members = tar.getmembers()
            unpacked = sum(m.size for m in members)
            metadata = json.load(tar.extractfile("checkpoint.json"))
        if unpacked > limit or archive.stat().st_size > limit:
            raise ValueError(f"Native checkpoint exceeded the transfer limit: {filename}")
        manifest["parts"].append({"index": index, "file": filename,
                                  "bytes": archive.stat().st_size, "sha256": ci.digest(archive),
                                  "uncompressed_bytes": unpacked,
                                  "files_sha256": metadata["files_sha256"]})
    ci.write_json(args.output / "manifest.json", manifest)
    (args.output / "manifest.sha256").write_text(f"{ci.digest(args.output / 'manifest.json')}  manifest.json\n")
    github_output("part_count", str(len(parts)))
    print(json.dumps({"parts": len(parts), "recipes": manifest["selected_recipe_count"],
                      "uncompressed_bytes": manifest["selected_uncompressed_bytes"]}))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("producer")
    p.add_argument("--repo", type=Path, default=Path.cwd())
    p.add_argument("--run-id", type=int, required=True)
    p.add_argument("--head-sha", required=True)
    p.add_argument("--output", type=Path, required=True)
    p = sub.add_parser("pack")
    p.add_argument("--repo", type=Path, default=Path.cwd())
    p.add_argument("--cache-root", type=Path, required=True)
    p.add_argument("--contribution", type=Path, required=True)
    p.add_argument("--provenance", type=Path, required=True)
    p.add_argument("--matched-cache-key", required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--part-limit-mib", type=int, default=200)
    p.add_argument("--part-count-limit", type=int, default=32)
    args = parser.parse_args()
    args.repo = args.repo.resolve()
    if args.command == "producer":
        producer(args)
    else:
        args.contribution = args.contribution.resolve()
        pack(args)


if __name__ == "__main__":
    main()
