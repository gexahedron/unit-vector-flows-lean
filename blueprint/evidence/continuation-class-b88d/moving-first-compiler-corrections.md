# Moving vacant/occupied modules: first compiler-blocker corrections

Date: 2026-12-10.

## Exact source bindings

| Module under `JainFirst/Unconditional/ContinuationLevelClass/` | Original blob | Corrected blob |
| --- | --- | --- |
| `OriginalMovingVacantPaddedMass.lean` | `2d79cdadd9fefda8b777d82400d7baf62a1fd8ad` | `96b4e3c080d5a7a9f2cc5d476cc3699a3be67f49` |
| `OriginalMovingOccupiedUniform.lean` | `14f53eb0878662667ed9d62cd36023be36fd5f69` | `f132d5af5612d8e518a57d90461beb37c4cd7dc7` |

Both predecessor blobs were fetched directly and matched the agent's previously saved source exactly. The corrected files were saved as blobs only; no active local source or branch ref was changed.

## Compiler evidence

The completed 16-root hosted run `48535276590`, job `149117665559`, compiled the original Padded source at checkpoint `720`. Its complete durable log is blob `e8e391fa574b558cca4cfa0a91de7740749af92a`.

At `2026-12-10T12:19:36Z`, the Padded module reported:

- At line 53:23, the notation expansion `(hΩ).isNondegenerate` could not pass quotation prechecking. Lean explicitly suggested `set_option quotPrecheck false`.
- At multiple locations, bare `closedStrip` was ambiguous between `Pairwise.closedStrip` and `Floer.closedStrip`.
- Subsequent contexts contained unresolved `hω` and strip placeholders, including the failed destructuring at line 109 and the final wrapper goal at line 528.
- The final zero-limit contradiction at line 468 also reported an insufficiently resolved real threshold.
- Both axiom guards showed `sorryAx` after the failed elaborations. Those guards were not successful acceptance evidence.

The dependent Occupied module contains the same notation and open namespaces. The parent authorized applying the same concrete parser/qualification correction there before its blocked compilation.

## Entire correction scope

1. Add `set_option quotPrecheck false` before the local notations in each module. This follows the compiler's suggested notation fix and leaves the notation expansion itself unchanged.
2. Qualify all standalone `closedStrip` occurrences as `Floer.closedStrip`: ten in Padded and one in Occupied. Existing already-qualified occurrences and names containing `closedStrip` as part of a larger identifier are unchanged.
3. In Padded's final contradiction only, replace
   `Iio_mem_nhds hδ` by
   `Iio_mem_nhds (show (0 : ℝ) < δ from hδ)`.

No linter, proof checker, or axiom guard is disabled. No `sorry`, new axiom, new analytic premise, or replacement density is introduced.

The actual maps, gauges, signed coordinates, selected clocks, finite widths, and witnesses are unchanged. In particular:

- `hClean` still quantifies over every strict selector and every positive strict-intermediate scale, with its same further strict zero-ring refinement.
- The padded conclusion remains “for every fixed pair of admissible cuts, eventually,” with the eventual index allowed to depend on the cuts.
- The occupied conclusion remains locally uniform convergence off the supplied finite exception set on the same clock, including the real boundary.
- The ordered wrapper retains the same readout and composes the clean-mass selector exactly as before.

These corrections address the observed first elaboration blockers. Further proof-body errors may become visible once those blockers are removed. A new successful standard compile and the unchanged axiom guards are still required; this note does not claim either has already passed.
