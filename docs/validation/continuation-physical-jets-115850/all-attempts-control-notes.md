# Complete local compiler attempt history

This supplement preserves all existing ordinary local build-run files, including failed and interrupted attempts. It also includes actual non-symlink compiled outputs. Original files are archived byte for byte.

## Limitations and interpretation

- All existing ordinary build-run files are included unchanged. Borrowed dependency symlinks are excluded; their complete original qualification maps are retained.
- Original Python control-error and manual-interruption console text was emitted through tool outputs and not retained as local console files. Control notes are explicitly summaries, not invented raw transcripts.
- Two qualification-aborted empty run directories have no original plan or driver hash. No exact driver snapshot or Lean invocation is claimed for them.
- Some intermediate failing proof-source versions were not copied into per-run source snapshots. Their original source hashes remain in original plans/receipts. Current checked sources, source patch, initial parent and committed-source binding are preserved in the separate checked-evidence.tar.gz bundle; absent intermediate source bytes are not substituted.
- Four early missing driver snapshots are supplied as exact recoveries whose SHA256 equals the original recorded driver digest; original run files remain untouched.
- A successful per-module receipt inside an interrupted/failed run is not a successful full-run receipt. Every original pass/fail/blocked status is preserved.
- The hash-cache task file is an optimization/stat cache and does not by itself establish proof acceptance. missing-source.json is a historical initial sparse-checkout inventory, not a statement that every listed path is still absent.
- All twelve current source roots have passing receipts and the exhaustive audit passes. The all-nine-constructor/native-recovery application is absent and the full physical-jets action remains Open.

## Control summaries

These descriptions summarize observed controller/tool events. They are not raw original console transcripts. Original Lean diagnostic logs are archived separately without alteration.

### 1796827619877754549 — control-launch-failed-before-Lean

The repository lean_gate.py was not executable. Python raised PermissionError before Lean launched. The original empty Lean log, plan and qualification are preserved. A private executable copy fixed this. Raw Python traceback was present only in tool output.

### 1796827633483993888 — failed-owned-root

Displacement failed on unused section variables and a dependent rewrite. Original Lean diagnostics and strict record are retained.

### 1796827703414432303 — controller-interrupted-with-successful-prefix

Controller interrupted this prerequisite build after ten passed modules to prioritize the core proof and qualify additional cached prerequisites. The active next module did not receive a completed receipt. Original successful progress and empty active log are retained.

### 1796827831257879888 — failed-owned-root-with-blocked-dependent

Displacement failed on omit placement and zero-function application rewriting; ComponentValues was blocked by that import. Original Lean diagnostics are retained.

### 1796827884555383735 — qualification-aborted-before-Lean

Supplementary cache qualification aborted before any plan or Lean invocation. A TauCeti package artifact was incorrectly mapped under the project namespace. No ordinary files were produced in this run directory. The assertion appeared only in tool output.

### 1796827916350643973 — qualification-aborted-before-Lean

A retry exposed the same package/project mapping problem with a detailed assertion. Package paths were then resolved before project paths. No plan, driver snapshot, or Lean invocation was produced. Original assertion text was present only in tool output.

### 1796827922561751162 — failed-root-and-final-source-guard-rejection

Sixteen prerequisite modules passed; C0GradientNormalized failed an unused-section-variable lint, blocking three dependents. The final source guard also rejected the plan because C0GradientTame changed during the run. Per-root records are original; no successful enclosing-run summary is claimed.

### 1796827942652561723 — passed-requested-roots

Displacement and ComponentValues passed with stable recorded inputs.

### 1796828073621756313 — failed-owned-root

CompactValues failed a letI style lint under warningAsError. Original diagnostics are retained.

### 1796828100251414636 — passed-requested-roots

CorrectionDecay passed, with earlier successfully checked current-source dependencies requalified.

### 1796828113506708302 — passed-requested-roots

CompactValues passed after the letI-to-let repair.

### 1796828228527076124 — controller-interrupted-with-successful-prefix

Controller interrupted after eight completed prerequisite passes to schedule the earliest new analytic lemmas first. The next fresh run reused verified successful progress. No successful full-run summary is claimed.

### 1796828271433398194 — failed-root-and-final-source-guard-rejection

C0GradientNormalized and C0Gradient passed; C0GradientOpen failed helper-variable lints and a complex-strip membership conversion. Independent later prerequisites and C0SmoothOpen/C0SmoothTame passed. Final source validation rejected the plan after repairs changed planned sources. Each original per-root result is preserved.

### 1796828370172956649 — passed-requested-roots

C0GradientOpen and C0GradientTame both passed. This is a successful run, not a failed diagnostic.

### 1796828449440074871 — failed-owned-root

C0Smooth failed one real/complex chart-domain elaboration. The exact Lean diagnostic is retained.

### 1796828509073826074 — passed-requested-roots

C0Smooth passed after the explicit function arguments and preimage equality repair.

### 1796828551869842861 — passed-exhaustive-audit

The exhaustive audit passed: 91 declarations, 67 private, 21 required public heads, 11 implementation origins; only Quot.sound, Classical.choice and propext. Complete raw serialized types and transcript are included without truncation.

