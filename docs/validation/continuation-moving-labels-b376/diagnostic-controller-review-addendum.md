# Independent diagnostic-controller review addendum

This addendum preserves the earlier source review and records two concrete
preparation corrections. It grants no mathematical or final common-run acceptance.

| Current controller | SHA256 |
| --- | --- |
| `diagnostic_stage_v1.py` | `9889331bc5ea652c9c8079e74d7562c600064583ae5a316c5bddc6e8d4cd4387` |
| `run_diagnostic_root_v1.py` | `719d58d2c22403dd5e1d3a5cf9bb3c8b0a6fcd9e201ca56be0a7c02cbfadc3ed` |

I independently compared both complete narrow diffs with the preserved earlier
reviewed versions, stage `9e4eaa6731cb0213dd624e481372e6b6756741df00da1ef5c818d817101eccad`
and coordinator `3eaad85547ed48199e97cddbaf16857aa455decd4fd1c45c6dbfb4d50042e709`.

## Complete package view

The real dependency probe showed that an incomplete project overlay did not
provide module-by-module fallback to the qualified package root. The corrected
stage creates a complete separate project view. Ordinary subtrees point to the
qualified namespace and are used only as inputs; real directories are created
along the owned output path. All four owned basenames and companion files are
excluded from inherited links. Geometry and NativeView remain twelve verified
copies of the previously successful, source-identical outputs. OriginalContract
and Audit outputs are newly created in the diagnostic directory.

The input binding now records the actual overlay paths Lean loads for every
project dependency. Source/output/import verification, exact removed-import
ledger rebinding and before/after checks remain. No old common-run directory or
qualified dependency output is rewritten.

## Shared preparation slot

The coordinator now takes the existing shared single-worker slot before starting
the heavy preparation child and retains it through compilation and finalization.
It still holds the private writer lock and requires the other local queue to be
paused. This addresses the observed qualifier/peer-compiler overlap without
introducing a new parser, streaming qualification implementation or a weakened
input check.

The new preparation execution record captures the child exit, peak resource
usage and before/after observations, and explicitly remains diagnostic-only and
unaccepted. These observations explain failed preparation; they are not theorem
results. Acquiring a coordination slot reduces a concrete overlap risk but does
not establish a general guarantee that the host cannot exhaust memory.

## Scope of clearance

The reviewed pair is suitable for the fresh own diagnostic directory with
explicit memory setting 2500 MiB, proof source
`863f809080d7226119f55e3000227c1b39029333`, and the unchanged two diagnostic
roots. Earlier failed preparations and controller versions remain preserved.
Every successful diagnostic receipt remains `diagnostic_only=true` and
`accepted=false`. The unchanged complete four-root common gate and independent
actual mathematical/evidence review remain required.
