# Independent review: parent readback and native boundary leaf compiler fixes

Reviewer: `/root/claims_audit`. Scope: two source-only compiler deltas authored by the parent agent for issue #242 / PR #245. This review does not modify a branch or certify an executable build.

## Exact source bindings

All paths below are under `JainFirst/Unconditional/ContinuationLevelClass/`.

| File | Previously submitted blob | Reviewed replacement blob |
| --- | --- | --- |
| `ActualParentReadbackAfterApproximatePatches.lean` | `20f6cc85f0d4d8b2111b26283e14920f9fdc8687` | `aa3b09d49932e62ce0512687f7dd80d1e4a9f973` |
| `NativeBoundaryDiscLeaf.lean` | `bb93f7c184f66e918950c8afcdff76634b25db9b` | `852a8999a67929d458d4749c597bbb7bb15b274d` |

Compiler evidence: the full hosted run 48535276590, job 149117665559, source checkpoint 720, saved as Git blob `e8e391fa574b558cca4cfa0a91de7740749af92a`. The original-map definition was independently read from blob `c6b3515027abf9e3ee7d6961810a8a539fbba229`.

## Parent readback: expose the same literal original map

I compared the complete old and new source strings. Deleting the single newly added line

```lean
  dsimp only [nativeOriginalPhysicalAffineMap] at hLimit
```

from the replacement reproduces the old source exactly. The line appears immediately after `have hLimit := hClose z hz`. No theorem binder, assumption, conclusion, import, selector, map, scale, support, or subsequent consumer changes.

The saved compiler goal shows the precise mismatch: `hLimit` bounds a distance whose second argument is the named `nativeOriginalPhysicalAffineMap`, while the triangle inequality and the patched-map estimate use its literal `stripMap` expression. The definition independently read from the bound prerequisite is

```lean
def nativeOriginalPhysicalAffineMap
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    (c : ℕ → ℂ) (r : ℕ → ℝ) (n : ℕ) (z : ℂ) : M :=
  stripMap (u (σ n)).map (L (planeRescale (c n) (r n) z))
```

The parent source's notation `aff` is exactly `StableExtraction.planeRescale`; the prerequisite opens that same namespace. The inserted simplification therefore exposes the identical original sequence `u (P.subsequence n)` at the identical signed physical point. It changes no mathematical quantity.

After this exposure, the intended arithmetic is the existing triangle inequality together with `hLimit < δ / 2`, `hPatch ≤ ε n`, and `hError : ε n < δ / 2`. These imply the required sum is strictly below `δ`. No new convergence or analytic premise is introduced.

Both public statements remain textually unchanged:

- `original_packed_parent_regular_reads_preserved_by_vanishing_child_changes`;
- `original_packed_parent_approximate_values_away_from_attachments`.

This is a defensible elaboration repair for the exact saved `linarith` failure. A successful compiler rerun is still required.

## Native boundary leaves: remove two unreachable tactic tails

I compared the complete old and new source strings. The old source has exactly two occurrences of the string ` <;> ring`; deleting those two occurrences reproduces the replacement exactly. No other character changes.

Both occurrences follow the same coordinate simplification in the respective `hChart` proof. The first chart is the lower-boundary identity using the retained scale; the second is the upper-boundary identity using the negative of that scale. The earlier `apply Complex.ext <;> simp [...]` remains in each proof, with its exact list of definitions and the actual edge-center equation.

The saved hosted log reports, at old lines 109 and 186, that the trailing `<;>` can be removed and that `ring` is never executed. Thus the log directly supports deletion of these unreachable tails. The removal neither changes the signed chart identities nor replaces the proofs with an assumption.

Both public statements remain textually unchanged:

- `fixed_matched_forest_original_lower_disc_leaf_excision`;
- `fixed_matched_forest_original_upper_disc_leaf_excision`.

The same original forest, original maps and clock, frozen disc payload, coefficient labels, class splitting conclusions, and remainder estimates are retained.

## Verdict and limits

Independent source review passes for both exact replacements. Their mathematical contracts and proof strategy are unchanged; the first exposes a definitional equality already present, and the second removes tactics identified as unreachable by the compiler.

This review does not claim that either replacement has passed the repository's strict warnings gate, a fresh build, or the exhaustive origin/type/transitive-axiom audit. Those acceptance checks must run on the integrated corrected source. The full continuation level-class-conservation action remains open; these repairs do not supply the remaining full-forest class identity or omitted attachment regularity.
