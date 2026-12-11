# Inactive component receipt fallback

This is an **unexecuted research design**, saved at the monitor's request.
It is not installed under .github/workflows and is not activated.

While the draft was being prepared, the monitor reported that original run
48682001723 / attempt 1 failed its incremental/fresh step 14 at 00:54:40 UTC
on 2026-12-11. Packaging was still in progress. This draft therefore cannot
accept that producer. All artifact, index, and full-job identity placeholders
remain deliberately impossible. No terminal-success facts are fabricated.

The exact source it was designed to check is
875a3bbcc95bdcffddf80827fa4b7b04c6acc480, with original controller
9bddd3e314a6794301ccfb49ae54e599c94e2d5a. Any future successful producer
would require a new reviewed specialization, genuine terminal original
records, and root approval before activation. Merely filling an artifact ID
for this failed run cannot pass its terminal-success guards.

## Scope and trust boundaries

The embedded Python authenticates the exact run, attempt, head, branch,
repository, workflow, single job, required steps, full job-log hash, and
small-readable-artifact metadata. Archive size/SHA, index SHA/counts, all ZIP
members, canonical paths, regular-file kinds, UTF-8, and each indexed byte
hash are checked before the existing checker runs. Original metadata,
archive bytes, inherited records and full job log stay internal to the
ephemeral hosted runner.

The checked-out proof must be the exact source and parent, initially and
finally clean. The checker and parser are fetched/read at their immutable
pins and are not edited:

- wrapper 0138eb44b4c479c1d770cc6ddbb0e6576b368226f43c6ea833c58bb52878f71f,
  15,531 bytes, from public 7ea5ad8834b9c2715dd6143af9adb69a3775c6e4;
- parser 30ff08e5f58c7db3c2a877a1d12661450b20f6aaec5fdd6d99635e4aa775ea3a,
  16,004 bytes, from the original proof.

The exact unchanged wrapper performs the original full source/control,
fresh-receipt, inherited-mapping, fresh-owner import, and audit-record
checks. This draft does not replace any of those checks. Its original
binary-rehash/replay and mathematical-review qualifications remain in force.

Permissions are contents:read and actions:read. The GitHub token is not
forwarded to signed artifact/log storage URLs and is removed from the
checker subprocess environment. There is no Lean/Lake/toolchain/cache
operation and no external Git ref mutation. The runner writes only its
isolated checkout and task-specific temporary files.

## Outputs

The job log would print only a bounded derived count/hash summary. The
explicit result artifact path list contains only:

1. the unchanged checker's exact verification.json output;
2. the bounded summary.json;
3. input-record-hashes.json.

No original archive, inherited file, full job log, encoded archive chunk,
or broad temporary directory is eligible for upload. No full checker stdout
is printed or proposed for Git publication. Keeping its exact output as a
separate result artifact follows the root/monitor request for internal
receipt verification; this is not a route around the canceled archive
export. The rejected archive/base64 exporter remains canceled.

## Deliberate failure and review status

The script checks impossible terminal pins before network receipt
acquisition. A successful terminal run/job and all named original gates
are mandatory even after those pins are supplied. It cannot claim a fresh
result from a failed incremental run. Size limits and a 5 MiB reserve are
checked without removing original evidence.

The helper is duplicated byte-for-byte inside the YAML for readable review.
The YAML differs from the original component controller by being a new
read-only verifier job: the build/install/restore/pack actions are absent,
and the original build controls are inspected solely by the unchanged
wrapper. This is a new design, not an identity-only controller repin.

The author checked the embedded-source equality, original wrapper and
workflow byte hashes, fixed identities, output allowlist, and source-level
control flow. The native host is unavailable: Python AST, YAML/Bash syntax
checks and execution have **not** been performed. Independent design review
is pending. No action status or source acceptance is changed.

Files and exact hashes are recorded in PROVENANCE.json.
