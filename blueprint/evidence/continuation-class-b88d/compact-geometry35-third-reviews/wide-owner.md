# Compact mixed-parent wide probe: exact compiler repair

Source-only repair of `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMixedParentWideProbeLimit`, executed as `3902d0242b3729d383be28748905023a054fe6d6` in source035be, run48763347533/job149908658688. The complete diagnostics are `3d68cf987d88e9dbf2df7a99b56e4e503c3c9d1e`; the canonical raw log is bound by `30292f62ca204c7eb3b13e382f1d0e8917d04c57`. I independently reconstructed all three raw parts and verified the full 527,828 UTF-8 bytes and SHA256.

The two actual errors were a selected-clock spelling mismatch at old line165 and a partially simplified embedding application at old line276. The new source is `fde82dd3a4994dd4e3b3ee5a4440ae633c866c63`, SHA256 `e4d9f6692210d172eb40f6a8d71b70c14d994c33b648f20bcef6f48245d28740`.

1. Before the existing lower/upper clearance simplification, explicitly change the existing hypothesis to use `clock n`. This unfolds exactly `clock := σ ∘ eta`; it changes no selected index or geometric equality.
2. Copy `hSigned z`, expose its existing zero-pivot embedding application with `change`, and simplify the two zero additions. The finite exceptional set, physical offset, sign and probe map stay identical.

Both proof patterns occur verbatim in `CompactOriginalMixedRootWideProbeLimit`, source `f6179761f22c7972ae1095809eca28748a91bf7c`. The actual complete log records that comparator's normal build as successful at line3412 (53 seconds). This is useful compiler evidence for the patterns, not fresh acceptance of this repaired module.

The full source differs by exactly these two reversible replacements. Its complete public header is byte-identical to the bound inventory (SHA256 `22455aa05173d3a72b2a7de680b271f228c7af41553bbdcde922cd1ca2889cdb`). All imports, options and axiom guards are exact. There are no new definitions, private declarations, assumptions or public conclusions. Exact hash/change data: `c4f506ac2003f482a4bd6a9b8b658767dbfe9aed`.

The source is unaccepted until its actual fresh compile and exhaustive audit pass. No branch, launcher, control or blueprint status is changed by this repair.
