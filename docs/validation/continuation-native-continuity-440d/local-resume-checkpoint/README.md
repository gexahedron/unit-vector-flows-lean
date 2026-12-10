# Isolated local resume and resource-failure checkpoint

This checkpoint records diagnostic progress and a local resource failure. It is
**not** successful final fresh-gate evidence and does not close action
`continuation-maps--breaking-native-continuity`.

The eight owned Lean files still match both primary source checkpoint
`d66911d240fa17ae910f449fdb7a54b0c1396c82` and isolated validation commit
`400b278e117ad0536615737c1e2e3cf2d386ec48`. Their current SHA256 and Git blob
bindings are recorded in `manifest.json`. The validation tree is
`a3088ffbf0e78b4c7674a8f3c141d68a4a60271a`. The validation commit includes the
57 unchanged upstream `ContinuationEquationContinuity` sources; it is not a
main-branch build.

## Preserved progress

Before the interrupted diagnostic loop, five prerequisite modules, two affected
upstream producer modules, and the four main-only owned modules (`Core`,
`Interfaces`, `Families`, and `Paper`) had passed strict diagnostic compilation.
Those receipts remain separate from a successful final fresh-owned-root gate.

The old tool session could no longer be resumed. Its last `active.json` claimed
`EquationRepresentative` was running, but a stale pointer does not establish
process liveness. `interrupted-active-snapshot.json` preserves that observation
without attributing elapsed time to a compiler. Because an orphaned old loop
could not be excluded, the old scripts and output namespace were left intact.

A separate namespace was populated using bounded metadata parsing. It contains
11,423 admitted modules: 11,372 baseline cached modules, 40 unaffected upstream
modules, and the 11 completed diagnostic modules. The latter 51 modules have
private copies of all six output facets (70,249,824 bytes), so an old process
cannot overwrite the resumed inputs. All 14 remaining affected producer outputs
were excluded. The initial setup failed with exit 137; the bounded admission
subsequently completed successfully. See `resume-qualification.json`.

That admission freshly checked output hashes and inherited the previously
established source qualifications. The later independent pass in
`verify_resume_sources.py` explicitly rehashed **every one of the 11,423 current
source files** against its qualifying record. It completed successfully, as
recorded in `resume-source-recheck.json`. This distinction is deliberate; the
original admission record is preserved rather than rewritten to imply it had
performed the later check.

## Resumed compiler result

The resumed `EquationRepresentative` diagnostic ended after 17.55 seconds with
gate exit code 247, an empty log, and no output facets. The source, immediate
import facets, and unchanged shared compiler gate remained stable. See
`EquationRepresentative-receipt.json` and `local-resource-stop.json`.

The unchanged Python gate returns the child process status through `sys.exit`.
Exit 247 is consistent with a compiler terminated by signal 9 (`-9` modulo 256).
No kernel OOM attribution was available, and no Lean theorem diagnostic was
emitted. The process observer did not recognize a Lean child, so its
`gate-has-no-compiler-child` field does not establish that the whole interval was
spent waiting for the shared slot. These are observations and an interpretation,
not a successful compile or a demonstrated mathematical defect.

Further unchanged local compiler retries were paused under the same memory
pressure. Only explicitly identified task-owned intermediate metadata was
compressed, with decompression hashes verified before the original names were
removed. `own-metadata-compression.json` records the exact mapping. Sources,
compiler gates, donor artifacts, and possible orphan inputs were not changed.

## Contents and limits

`manifest.json` hashes the copied receipts, observations, and exact local harness
text. `run_common_fresh.py` and `verify_dependency_join.py` are saved plans for the
unfinished final gate and dependency join; their inclusion does not mean they
ran successfully. The local scripts retain the actual development paths for
forensic reproducibility. The repository's normal pinned-checkout build remains
the portable route described in the parent reproduction notes.

This directory contains no imported binary bodies, peer evidence archive, or
upstream source copies. The previously published main-only diagnostic evidence
and source/contract reviews remain useful partial progress. The three upstream
adapters, the owned Audit, and final fresh-gate acceptance still require compiler
evidence and independent review.
