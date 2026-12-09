#!/usr/bin/env node
// Publish only five independently reproduced, unreferenced metadata blobs.
import {readFileSync, writeFileSync, mkdirSync, lstatSync, realpathSync} from "node:fs";
import {resolve, join} from "node:path";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import vm from "node:vm";

const REPOSITORY = "gexahedron/unit-vector-flows-lean";
const BRANCH = "codex/continuation-class-local-constancy-20261209-577a";
const EVIDENCE = "blueprint/evidence/continuation-class-constancy-577a/";
const HELPER = EVIDENCE + "publish_metadata.mjs";
const WORKFLOW = ".github/workflows/continuation-metadata-publisher-577a.yml";
const PREPARER = EVIDENCE + "prepare_metadata.js";
const FROZEN = "5513b5df46ff17197eba5e112dcd8e95338b6f2c";
const ACCEPTED = "ecd8589d516c59c381d30b0270713e1d4a1cc41c";
const PREPARER_GIT = "f0a61fcbc9668e59090d8a5ca9d7a65ba2a3c5ee";
const PREPARER_SHA = "9352a2e1ec663b5b8f14d6d34be12d20ffea4486652aae166bf2b17a4280a3f5";
const ACCEPTANCE = EVIDENCE + "accepted/independent-acceptance.json";
const MANIFEST = EVIDENCE + "accepted/producer-manifest.json";
const REVIEW = EVIDENCE + "mathematical-review.md";
const PINS = {
  [ACCEPTANCE]: {git: "0150b92a8c43ca278404ef79e9987be833051217", sha256: "90cd158e1547092b68fc000a1ea87e3bf6eb56f76cf07bd37d6445609283826a"},
  [MANIFEST]: {git: "84a7678a77f1e1f070b5f11a3ac6d29b9261a2ab", sha256: "d716e43e2451f50d32f6b0d50c19214bc81de1e661e1711887ca67e708269e5b"},
  [REVIEW]: {git: "0896f951926692fe7f457fa4a3867701b95b85ee", sha256: "c8cc2bbd7c9e8d93b3ba50507b96d12778a7ea46b69d5acee01e223de0ca9964"}
};
const EXPECTED = {
  "blueprint/milestones.json": "97a1f8469d745ad0c057977e4556ec0f2a5f40d2cd569d8dc01cd21a7d54cc4b",
  "blueprint/frozen.json": "b6bad774f065386994ce2b5cefc4a86b24284cecfcbce7f4aff33ea67f053a13",
  "blueprint/frozen_layout.json": "73e6127b2acb8c6d62c1acbd4e76156e695f7317323fd3ec042b250e09ad7ff6",
  "blueprint/frozen.lock.json": "90ac88daf4eb48fd55c73d185883f7fd982ee5f10c12216cb9d719993aede31d",
  "blueprint/evidence/complete-source-audit.json": "63fd90c1ae80cac4857568398e97e4d07f20e9aed3836b75281f98a6bf10687f"
};
const BP = ["milestones.json", "frozen.json", "frozen_layout.json", "frozen.lock.json",
  "layout_areas.json", "evidence/complete-source-audit.json", "build.py"].map(x => "blueprint/" + x);
const OWNED = ["Radial", "Class", "RegularWitnessRegion", "RegularWitnessClass",
  "RegularWitnessReadback", "RegularWitnessMoving"].map(x =>
    "JainFirst/Unconditional/ContinuationNativeClassLocalConstancy/" + x + ".lean")
  .concat(["Topology", "Main", "Consumer", "Audit"].map(x =>
    "JainFirst/Unconditional/ContinuationClassLocalConstancy/" + x + ".lean"));
const FROZEN_PATHS = [...BP, ...OWNED, PREPARER, REVIEW,
  EVIDENCE + "layout/exact-changes.json", EVIDENCE + "original-action.json"].sort();
const MAX_FILE = 8 * 1024**2, MAX_TOTAL = 16 * 1024**2, MAX_RECEIPT = 64 * 1024;
const ROOT = resolve(process.cwd()), OUTPUT = join(ROOT, ".metadata-publication-577a");
const frozenRepo = join(ROOT, "_metadata-frozen-577a");
const acceptedRepo = join(ROOT, "_metadata-accepted-577a");

function require(condition, message) { if (!condition) throw Error(message); }
function sha(raw) { return createHash("sha256").update(raw).digest("hex"); }
function record(raw) {
  return {bytes: raw.length, sha256: sha(raw),
    git_blob_sha1: createHash("sha1").update("blob " + raw.length + "\0").update(raw).digest("hex")};
}
function encode(value) { return Buffer.from(JSON.stringify(value, null, 2) + "\n", "utf8"); }
function boundedWrite(name, value) {
  const raw = encode(value); require(raw.length <= MAX_RECEIPT, "Oversize compact metadata report");
  writeFileSync(join(OUTPUT, name), raw); return raw;
}
function git(repo, args, maxBuffer = MAX_FILE + 1) {
  return execFileSync("git", args, {cwd: repo, maxBuffer});
}
function head(repo) { return git(repo, ["rev-parse", "HEAD"], 4096).toString("ascii").trim(); }
function readSet(repo, commit, paths) {
  require(head(repo) === commit, "Checkout is not the exact frozen commit");
  const listing = git(repo, ["ls-tree", "-z", commit, "--", ...paths], 64 * 1024)
    .toString("utf8").split("\0").filter(Boolean);
  require(listing.length === paths.length, "Incomplete exact tracked input set");
  const entries = {};
  for (const line of listing) {
    const match = /^(100644) blob ([0-9a-f]{40})\t(.+)$/.exec(line);
    require(match && paths.includes(match[3]) && !entries[match[3]], "Nonregular/extra/duplicate input");
    entries[match[3]] = match[2];
  }
  const texts = {}, records = {};
  let total = 0;
  for (const path of paths) {
    const full = join(repo, path), stat = lstatSync(full);
    require(stat.isFile() && !stat.isSymbolicLink() && stat.size <= MAX_FILE, "Unsafe/oversize input: " + path);
    const raw = readFileSync(full), row = record(raw);
    require(row.git_blob_sha1 === entries[path], "Input differs from frozen Git bytes: " + path);
    total += raw.length;
    require(total <= MAX_TOTAL, "Frozen input set exceeds its bound");
    const text = new TextDecoder("utf-8", {fatal: true}).decode(raw);
    require(Buffer.from(text, "utf8").equals(raw), "Input is not exact UTF-8");
    texts[path] = text; records[path] = row;
  }
  return {texts, records};
}
function controls() {
  const source = head(ROOT);
  require(/^[0-9a-f]{40}$/.test(source), "Invalid publisher commit");
  const expected = {
    GITHUB_ACTIONS: "true", GITHUB_REPOSITORY: REPOSITORY, GITHUB_EVENT_NAME: "push",
    GITHUB_REF: "refs/heads/" + BRANCH, GITHUB_SHA: source, GITHUB_WORKFLOW_SHA: source,
    GITHUB_WORKFLOW_REF: REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + BRANCH
  };
  for (const [key, value] of Object.entries(expected))
    require(process.env[key] === value, "Publisher source/workflow guard failed: " + key);
  for (const key of ["GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"])
    require(/^[1-9][0-9]*$/.test(process.env[key] || ""), "Missing publisher run identity");
  require(realpathSync(process.argv[1]) === join(ROOT, HELPER), "Unexpected publisher helper path");
  return {source, records: readSet(ROOT, source, [HELPER, WORKFLOW]).records};
}
function same(a, b) { return JSON.stringify(a) === JSON.stringify(b); }

function main() {
  require(process.argv.length === 2, "No source or publication overrides are accepted");
  mkdirSync(OUTPUT, {recursive: false});
  const current = controls();
  const frozen = readSet(frozenRepo, FROZEN, FROZEN_PATHS);
  const accepted = readSet(acceptedRepo, ACCEPTED, [ACCEPTANCE, MANIFEST]);
  require(frozen.records[PREPARER].git_blob_sha1 === PREPARER_GIT &&
    frozen.records[PREPARER].sha256 === PREPARER_SHA, "Reviewed pure preparer identity mismatch");
  for (const [path, pin] of Object.entries(PINS)) {
    const row = path === REVIEW ? frozen.records[path] : accepted.records[path];
    require(row.git_blob_sha1 === pin.git && row.sha256 === pin.sha256, "Accepted evidence identity mismatch");
  }
  const input = {
    integrationCommit: FROZEN, date: "2026-12-09",
    blueprintTexts: Object.fromEntries(BP.map(path => [path, frozen.texts[path]])),
    layoutChangesText: frozen.texts[EVIDENCE + "layout/exact-changes.json"],
    originalActionText: frozen.texts[EVIDENCE + "original-action.json"],
    acceptanceText: accepted.texts[ACCEPTANCE], manifestText: accepted.texts[MANIFEST],
    mathematicalReviewText: frozen.texts[REVIEW],
    ownedSources: Object.fromEntries(OWNED.map(path => [path, frozen.texts[path]])),
    acceptancePath: ACCEPTANCE, manifestPath: MANIFEST, reviewPath: REVIEW,
    authority: {
      sourceCommit: "0318bed02034cb3b7c20ec554aa084f38de1c51f",
      runId: 48230401036, attempt: 1, artifactId: 16250272247,
      acceptanceSha256: PINS[ACCEPTANCE].sha256, manifestSha256: PINS[MANIFEST].sha256,
      reviewSha256: PINS[REVIEW].sha256
    }
  };
  const result = vm.runInNewContext(
    frozen.texts[PREPARER] + "\nprepareContinuationClassConstancy577a(__input);",
    {__input: input}, {timeout: 300000});
  require(same(Object.keys(result.files).sort(), Object.keys(EXPECTED).sort()), "Wrong output inventory");
  require(same(Object.keys(result.evidenceFiles).sort(), [ACCEPTANCE, MANIFEST, REVIEW].sort()),
    "Unexpected evidence links");
  require(result.evidenceFiles[ACCEPTANCE] === input.acceptanceText &&
    result.evidenceFiles[MANIFEST] === input.manifestText &&
    result.evidenceFiles[REVIEW] === input.mathematicalReviewText, "Evidence bytes changed");
  const outputs = {}, files = {};
  let total = 0;
  for (const path of Object.keys(EXPECTED).sort()) {
    require(typeof result.files[path] === "string", "Output must be complete text");
    const raw = Buffer.from(result.files[path], "utf8"), row = record(raw);
    require(row.bytes <= MAX_FILE && row.sha256 === EXPECTED[path],
      "Output differs from independently reproduced bytes: " + path);
    total += row.bytes; require(total <= MAX_TOTAL, "Output total exceeds bound");
    outputs[path] = raw; files[path] = {...row, returned_git_blob_sha1: row.git_blob_sha1};
  }
  require(same(controls(), current), "Current publisher controls changed");
  require(same(readSet(frozenRepo, FROZEN, FROZEN_PATHS).records, frozen.records), "Frozen inputs changed");
  require(same(readSet(acceptedRepo, ACCEPTED, [ACCEPTANCE, MANIFEST]).records, accepted.records),
    "Accepted evidence changed");
  const receipt = {
    schema: "continuation-class-metadata-blob-receipt-577a/v1",
    status: "five-validated-unreferenced-metadata-blobs-created",
    publisher_source_commit: current.source,
    publisher_run_id: Number(process.env.GITHUB_RUN_ID),
    publisher_run_attempt: Number(process.env.GITHUB_RUN_ATTEMPT),
    repository: REPOSITORY, branch: BRANCH, workflow: WORKFLOW,
    frozen_input_commit: FROZEN, accepted_evidence_commit: ACCEPTED,
    accepted_proof_source_commit: input.authority.sourceCommit,
    controls: current.records, frozen_inputs: frozen.records, accepted_inputs: accepted.records,
    preparer: {path: PREPARER, git_blob_sha1: PREPARER_GIT, sha256: PREPARER_SHA},
    authority: input.authority, expected_output_sha256: EXPECTED,
    files, total_output_bytes: total, diagnostics: result.diagnostics,
    limits: {per_file_bytes: MAX_FILE, total_output_bytes: MAX_TOTAL, receipt_bytes: MAX_RECEIPT},
    remote_operations: {git_blobs_created: 5, trees_created: 0, commits_created: 0, refs_changed: 0,
      pull_requests_created: 0, status_updates: 0},
    scope: "Exact reviewed metadata bytes only; root separately reviews and installs the final tree and runs the unchanged normal blueprint builder."
  };
  require(encode(receipt).length <= MAX_RECEIPT, "Complete receipt exceeds bound before publication");
  boundedWrite("validation.json", {...receipt, status: "validated-before-publication",
    remote_operations: {...receipt.remote_operations, git_blobs_created: 0}});
  const published = {};
  boundedWrite("progress.json", published);
  // The only remote mutation is exactly one Git blob POST for each of these five paths.
  for (const path of Object.keys(EXPECTED).sort()) {
    const body = Buffer.from(JSON.stringify({encoding: "base64", content: outputs[path].toString("base64")}));
    const response = JSON.parse(execFileSync("gh",
      ["api", "--method", "POST", "repos/" + REPOSITORY + "/git/blobs", "--input", "-"],
      {cwd: ROOT, input: body, maxBuffer: MAX_RECEIPT}).toString("utf8"));
    require(response.sha === files[path].git_blob_sha1, "GitHub returned an incorrect blob identity");
    published[path] = {...files[path], returned_git_blob_sha1: response.sha};
    boundedWrite("progress.json", published);
  }
  require(same(published, files), "Incomplete exact five-blob publication");
  const raw = boundedWrite("receipt.json", receipt);
  console.log("CONTINUATION_METADATA_BLOBS_577A " + JSON.stringify(receipt));
  console.log("CONTINUATION_METADATA_RECEIPT_577A " + JSON.stringify({
    bytes: raw.length, sha256: sha(raw), path: ".metadata-publication-577a/receipt.json"}));
}
try { main(); }
catch (error) {
  const failure = {status: "failed-no-final-publication-claim",
    name: String(error.name).slice(0,128), message: String(error.message).slice(0,8192)};
  try { boundedWrite("failure.json", failure); } catch {}
  console.error(JSON.stringify(failure));
  process.exitCode = 1;
}
