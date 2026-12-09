# Independent review of evidence-reader template v2

Date: 9 December 2026. Reviewer: `claims_audit`. This new report reviews the exact unreferenced v2 template; it supplements the original reader-template review preserved as blob `c8161c49820e7f3f0b5c32e8bd7218b0943631fb`. No workflow execution or completed primary acceptance is asserted.

## Exact identities

| Item | Identity |
| --- | --- |
| Draft commit | `99d02266b8e47295f5d50b61ccb5f81d66a06d52` |
| Draft tree supplied by the controller author | `67ed168fe1e911096fa7befdb1c258c9d26db56d` |
| Workflow path | `.github/workflows/native-limit-evidence-review-ba51.yml` |
| Fetched workflow Git blob | `5de35dc7583e60fa643bec3ca63b008825699e1c` |
| Fetched workflow SHA-256 | `6cece50d52740c2aed5f81f9acba613c9bab47e947670966a08d2f7e6c2e6563` |
| Exact unchanged checker Git blob | `79717635a650a9ec9347be5f6e57d5c3c415975e` |
| Exact unchanged checker SHA-256 | `1d0ef3fb1599242c63b546428b22fd6e2cca79a23150317a3c7f112645d80524` |

I fetched both workflow and helper at this exact commit. The helper is byte-identical to the already reviewed 11,304-byte checker. The v2 workflow differs from v1 only by the conservative project-source inventory, its preservation/upload, and moving the 64 MiB archive guard before authenticated acceptance output.

## Conservative source inventory

The inventory reads the authenticated primary run's `strict-inherited.json` and takes every borrowed project path ending in `.olean`. The inspected CI producer only borrows from its project `.lake/build/lib/lean` namespace. Removing that prefix and the six-character `.olean` suffix, then appending `.lean`, produces the corresponding repository source path.

Each such source must occur in the already independently verified full tracked-source binding. Its digest is copied from that binding. All owned implementation/audit roots and the three files `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` are added explicitly. Duplicate paths collapse to one identical digest. A borrowed artifact whose source is absent from the binding causes failure rather than being silently ignored.

This is deliberately a conservative superset of the project sources needed by the fresh roots, because the fresh namespace borrows the available project namespace, including modules the roots may not actually import. It is not a minimal dependency closure, and it is not an additional compiler certificate. Its purpose is to give a sufficient source-hash boundary for comparing a later integration tree with the proven tree. That later comparison must check every listed digest, including all listed dependency sources and configuration files; checking only the 28 owned implementation sources would be insufficient.

The inventory JSON is sorted, saved, hashed into the authenticated result, uploaded, and emitted as indexed source/digest rows for recovery. No Lean premise, theorem type, proof source, compiler option or audit gate changes.

## Acceptance output ordering

The 64 MiB original-archive check now occurs before writing `authenticated-acceptance.json` or printing `NATIVE_LIMIT_AUTHENTICATED_ACCEPTANCE`. Therefore an archive exceeding the supported log-transfer size cannot produce that later authenticated-acceptance marker. The earlier full checker still verifies the actual proof evidence independently of the transport size.

The original provider ZIP remains untouched. All original producer, ZIP hash/size, exact proof tree and tracked-source comparison, extraction controls, fresh owned output/import checks, and exhaustive recursive-axiom gates remain in place. The workflow retains read-only contents/actions permissions and performs no repository or ref mutation.

## YAML and escape verification

I inspected the actual fetched UTF-8 bytes at the strict-checker run step. In both v1 and this exact v2, the byte following `run: |` is newline 10, followed by the expected indentation and `python3`. An apparent collapsed newline in a tool display was not present in the immutable GitHub source; no corrective v3 change is needed for these bytes.

The previously reviewed Python backslash and NUL-escape literals are unchanged, and the file contains no literal NUL byte. This is a static exact-source review while the workspace is offline; it does not pretend that a local YAML/Python execution occurred.

## Verdict and remaining condition

I found no blocking flaw in the reviewed v2 additions. The source inventory is conservative and fails closed on missing source correspondence; the size guard now precedes authenticated acceptance output; the exact checker is unchanged.

Before the template is published, all placeholders must be bound to the exact eventual passed primary producer run, job and artifact. The resulting reader run must then be authenticated and its unchanged full checker must pass on the real artifact. Mathematical contract reviews, actual final compiler evidence and the full recursive-axiom audit remain separate required evidence.
