# Owned phase import cut: exact source contract

This is an isolated source candidate, not compiler acceptance. The five Lean files are pinned to helper commit `099d799d8246758359785bfa50780d03ade3494e`, tree `b671b5d677be603f8858836ec14336bc2ecf04b3`, and are compared against the exact implementation sources at `c0d11667c07b310c17fec24e0b65c2e0e3784730`. The candidate author ran no Lean process and changed no upstream file, active compiler snapshot, audit, primary ref or integration ref.

## What changes

| File | Production import/API change | Existing declarations |
| --- | --- | --- |
| ComponentTest | Import the actual generic trine Ambient owner and the three original normalization proof dependencies. Add one shared normalization theorem copied from the original ordinary Test proof. | Existing statement unchanged; its proof changes only the callee name. |
| ReferenceComponentTest | Use that shared normalization theorem. Imports unchanged. | All 13 existing declarations keep their statements; one proof changes only the callee name. |
| DualContinuity | Import the actual sourceFunctional owner directly. Unfold literalPhaseFunctional in one convenience conclusion. | All four existing proofs are byte-identical. |
| LinearSlice | Import the actual sourceFunctional owner directly, retaining the existing import-all access to the genuine separating-state proof. Unfold literalPhaseFunctional in three convenience conclusions. | All eight existing proofs are byte-identical. |
| PhysicalPullback | Import the actual generic physical-phase owner. Prove the final aligned pullback directly using the original chart and value-reader APIs. | All four existing statements are byte-identical; the first three proofs are byte-identical. |

The only new public head is `JainFirst.Unconditional.ContinuationPhysicalPhase.exists_normalized_componentPhaseTest`. Its complete declaration and proof are copied byte-for-byte from original upstream Test blob `a9ca2005ffc8f799b88aeb1226d657be0864b085`; the declaration/proof SHA256 is `c037e716b7bad22942463aea31f90f67a50c33cd5fc423414a73afc16173ac63`. The copied proof constructs a separating continuous linear functional by Hahn–Banach, chooses a smooth compact cutoff in the positive set, proves its integral is positive, and rescales by its inverse. The premises and the original `InteriorPhaseTest` structure are unchanged.

The exact added imports are:

```lean
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
```

## Literal functional correspondence

Original ordinary Ambient blob `2f532606addaa8cf41e0943ec513b00cd644c162` defines:

```lean
def literalPhaseFunctional (K : InteriorPhaseTest E) (hδ : 0 ≤ δ)
    (shift : ℝ) (Θ : E ≃ₗᵢ[ℝ] E) : StripW1p δ planes 4 →L[ℝ] ℝ :=
  K.sourceFunctional hδ shift Θ.symm.toContinuousLinearEquiv
```

The four changed conclusions write that exact right-hand side. They keep the same inverse twist, weight, boundary planes, original weighted source, source gauge and operator-norm continuity target. No replacement functional or alias is introduced. The equality between the old and new expressions has the source proof `rfl`; `literal-functional-defeq.lean.txt` records it separately so the production import graph does not regain the ordinary assembly dependency. This witness has not been compiled by the candidate author.

## Full-region physical pullback

The public statement of `physicalPhase_pullback_of_reference_tube` is unchanged. For an arbitrary original source state `x ∈ T.region`, the proof reads the actual `T.fullBoundedValue x`. Its original radius bound and the isometry `e` put the aligned value in the full reference ball. The existing whole-ball tube equality identifies the physical map with the actual augmented chart value. Applying the same chart's left inverse gives the literal inverse-chart displacement. The actual upstream ambient-functional formula and the measure-preserving strip shift identify the two integrals.

The proof retains the same fixed reference chart, full chart source, original tube region, equality of original radii and whole-ball comparison. It does not choose a smaller region, a second gauge or a replacement physical map. The actual upstream `physicalPhase`, `physicalPhaseDomain`, `augmentedTube`, `shiftedPhysicalMap`, `sourceFunctional` and `fullBoundedValue` remain the mathematical objects.

## Reproducible source check

`compare.mjs` strips nested Lean comments and strings while preserving character positions, checks all ten source hashes, extracts the declarations in these five files, and verifies the exact permitted changes. Run it against checkouts of the two pinned source trees:

```sh
node compare.mjs OLD_CHECKOUT NEW_CHECKOUT
```

The actual invocation exited zero: 30 existing declarations, 31 candidate declarations, 26 byte-identical statements, four exact definitional expansions and 27 byte-identical existing bodies. The two normalization call-site changes are checked by an exact name substitution. The complete copied normalizer declaration and proof are checked against the original upstream file. `source-comparison.json` includes every old/new statement and body hash; `candidate.patch` is the exact five-file diff.

This is a lexical source check, not Lean elaboration. The independent non-author review, actual compiler gate and complete updated declaration audit are still required.

## Dependency and acceptance limits

A separate read-only overlay check by the build agent reports that the heavy three-root project closure falls from 2,755 to 1,642 modules. All 1,638 original modules in that reduced closure are already qualified, leaving zero new original-module compiles before the four owned modules. The full 33-root plus two-audit closure falls from 3,420 to 3,125; among 73 nonbaseline originals, 40 already have matching fresh receipts and 33 remain. The blocked original `StageGluing.RightInverse.Retained.Readback.Main` disappears from both reduced graphs. The source and six compiled facets of each of the three newly direct external imports also match the original inventory, 21 of 21 files.

These are dependency and receipt qualifications. They do not prove that the candidate elaborates, that all 33 implementation roots pass, or that the paper-facing action is accepted. Adding the one theorem will require the primary inventory to increase from 257 to 258 heads and the selected-family integration inventory from 264 to 265 heads; definition-body counts remain 55 and 57. The native-core 49-head inventory is unchanged. No inventory or acceptance status is modified in this helper checkpoint.
