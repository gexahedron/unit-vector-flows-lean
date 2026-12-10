# Independent hosted workflow source review

Reviewer: `paper_gap_review`. Action: `continuation-maps--breaking-limit-uniqueness`.

Reviewed workflow: `.github/workflows/continuation-limit-uniqueness-268b.yml`.

Reviewed SHA-256: `533727e2650454d9562cf1420823f81091e3501e9815e98ce034955392769db8`.

**Verdict: source-level GO to launch the scoped hosted check.** This review concerns the build/evidence procedure. It grants no successful compilation, axiom-audit, imported-binary, or mathematical acceptance before the actual output exists.

## Source and scope binding

The workflow runs only on pushes to the uniquely owned controller branch `codex/validate-continuation-limit-uniqueness-268b`. It checks that the controller commit has exactly the same tree as its first parent, and retains both commit/tree identities. It checks the hosted source SHA and ref against the actual checkout. This establishes that the controller compiles the proof parent's unchanged bytes while retaining an honest distinct execution commit.

The contribution manifest is restricted to the claimed action, the exact seven implementation modules, and `ContinuationLimitUniqueness.Audit`. The generated shared-ci plan must contain exactly those eight roots, the same audit root, and the actual source commit. A broader changed-source plan would fail this scope assertion instead of being silently represented as this scoped contribution.

The evidence collector checks every owned source, the audit scanner, the workflow, build tooling, contribution, and Lean/package configuration against `git show` at the hosted source commit. It includes their bytes and SHA-256 inventory. Those records permit the independent reviewer to compare the actual source and full theorem/definition output with the source-contract review.

## Reused provider and compatible caches

The unchanged `continuation_class_constancy_577a_bootstrap.py` pins official main run `48169698680`, attempt 1, source `8dff0128950400292d98f16e584be93e058ac31e`, workflow `.github/workflows/lean-ci.yml`, and artifact `16223281123` named `lean-checkpoint-1`. It verifies producer repository/branch/event/status/conclusion, artifact metadata, archive bytes/size/SHA, complete checkpoint file inventory, and exact compiler/configuration identity. It rechecks portable restore provenance before saving the receipt. Shared `ci.py restore` validates every restored member and rejects path traversal, links, source injection, or checksum conflicts.

An independent GitHub connector read at this review checkpoint observed run `48169698680` as completed/successful for the queried source. The artifact metadata independently matched ID `16223281123`, nonexpired state, size `3599096777`, digest `sha256:c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f`, and its original main-branch source. The original connector results are saved separately as `provider-run-query.json` and `provider-artifact-query.json`. These metadata reads do not verify archive bytes; that check remains part of the actual hosted bootstrap and later evidence review.

The workflow may first restore a compatible Actions cache. It retains the matched cache key or portable-restore outcome. Cache restoration is treated as dependency progress, not as evidence that any newly owned root compiled. The current lane's cache prefix and the pinned main-cache prefix do not change the required fresh owned-root gate.

## Fresh compilation and exhaustive audit

Shared `ci.py build --fresh --jobs 1 --memory-mib 10000` first lets Lake update dependency artifacts from the locked current sources, then creates a private compilation namespace. Every owned basename and its sidecars are excluded from that borrowed namespace. The strict phase orders the owned sources by their actual imports and compiles each one, preserving exact source, compiler, imported-binary, output, and log hashes and checking stability during the operation. Failed owned imports block dependent roots honestly. Existing owned cached output cannot satisfy the strict pass.

The workflow invokes the new scanner only on `logs/JainFirst.Unconditional.ContinuationLimitUniqueness.Audit.log` inside a unique run whose plan matches the exact hosted source and eight-root inventory. It does not scan the combined outer console, which could contain both incremental and strict audit copies. Missing or ambiguous current runs and missing audit logs produce explicit incomplete outcomes.

The audit itself requires 44 public heads from the seven actual implementation origins, prints their complete types and the ten definition bodies, scans every originating private/generated declaration, and rejects new axioms, unsafe/partial declarations, or recursive axioms outside the standard three. The scanner validates the full transcript structure and counts. Final acceptance must inspect the authentic strict receipts as well as that transcript; the scanner is deliberately not a replacement for successful compilation or contract review.

## Preserved evidence and failure behavior

The collector selects a unique exact-source/owned-plan run rather than trusting a restored historical `latest.json`. It retains original per-module logs, strict receipts, inherited-input records, plan/summary, any produced owned binaries and sidecars, scanner output, full outer console, source bytes, and available portable-bootstrap provenance. It distinguishes missing, running, interrupted, failed, and successful compiler states without converting incomplete results into acceptance.

It copies only regular nonsymlink files, checks source and copied bytes for stability, bounds the packet size, records per-file hashes/sizes, and uploads this raw scoped evidence before the larger cache or checkpoint transfers. The manifest explicitly says that independent declaration-origin, recursive-axiom, and original-contract review is still required. Evidence collection can therefore succeed on a failed build without misleadingly reporting a proof success.

The local Python syntax and synthetic scanner fixture checks are useful integrity checks only. Host signal-9 and exit-137 local failures remain incomplete attempts, and no local Lean result was credited during this workflow review.
