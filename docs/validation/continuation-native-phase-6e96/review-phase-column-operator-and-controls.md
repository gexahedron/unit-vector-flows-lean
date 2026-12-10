# Supplementary independent review: column operator and audit extension

Reviewer: `native_review`, independently of `PhaseColumnOperator` author
`compile_monitor` and the root integrator's audit/manifest changes.
Date: 10 December 2026.
Verdict: **PASS for the mathematical statements and source-level audit
coverage.** No compiler or Lean audit execution was performed by this reviewer.

## Exact reviewed bytes

| File | SHA-256 |
| --- | --- |
| `JainFirst/Unconditional/ContinuationBreakingSlicedInverse/PhaseColumnOperator.lean` | `38c424dd34b86b9862a6d5d89831a6e92fd60e6944e161e173aa37a6eac094ae` |
| `JainFirst/Unconditional/ContinuationBreakingSlicedInverse/PhaseAuditScan.lean` | `9ba4b1077e1ba3b0fe2e87dc97aa3114d5d989c04d674ba97712cb6810512a06` |
| `ci/lean/contributions/continuation-native-phase-20261210-6e96.json` | `53840588ba6ee81023cd401e2349c72a6dd64a5ebed9711b5f30f7998e6d8142` |

The comparison baseline is published commit
`a26d2590f8b46f19f71cf651c11869e07f691bd4`. Its audit source has SHA-256
`ae708f60850049a7f5b58ea4528aff3d20f31c803800058afcceb3a23f99e771`.

## Mathematical review of all six public heads

`physicalPatchedColumnMap` is literally
`ContinuousLinearMap.toSpanSingleton ℝ (physicalPatchedColumn ...)`.
Thus its value at a real scalar `c` is `c • u`, with `u` the same supplied
completed physical column. It keeps the original input state, translation,
directional multiplier, patch, target trace planes, and weight. The
construction does not assert that `u` is nonzero; the identities below are
valid even in that case.

`norm_physicalPatchedColumnMap` gives exactly `‖c ↦ c • u‖ = ‖u‖`.
`norm_comp_physicalPatchedColumnMap` gives
`‖D ∘ (c ↦ c • u)‖ = ‖D u‖` for the supplied continuous linear map `D`.
Both are the real scalar-domain norm identities for the literal map.
No completeness, finite-dimensional target, or additional analytic bound
is required. The second identity neither identifies an arbitrary `D`
with the native derivative nor proves that its value on `u` is small.

`norm_scaled_phase_comp_physicalPatchedColumnMap_sub_id` evaluates the
real-to-real linear map at `1`. Its exact norm is therefore

\[
 \left|e^{\delta|a|}\Lambda(u)-1\right|.
\]

The phase here is the original `K.sourceFunctional` on the same completed
target source, scaled by the displayed positive real number. No phase or
column is replaced and no inverse is assumed.

`negative_physicalPatchedColumnMap_phase_error` applies that identity with
`a = ℓ`, `α = -δ`; `positive_physicalPatchedColumnMap_phase_error` uses
`a = -ℓ`, `α = δ`. Since `ℓ > 0`, both have scale `exp(δ*ℓ)`.
They apply the previously reviewed signed response estimates without
weakening their hypotheses: the same physical value identity, smooth field,
normalization, compact support radius, separation `2R ≤ ℓ`, and actual
inverse-frame plateau law remain explicit. Both obtain the operator error
bound `(δ/ℓ) * ∫ |phaseColumnDensity K ξ|`.

These are genuine operator versions of the existing scalar estimates. They
supply neither the actual translation-column identification nor its native
equation-defect bound, and do not conclude the sliced inverse.

## Audit and manifest controls

A read-only structural comparison confirmed all of the following:

- The manifest retains the same action and audit root and appends exactly
  `PhaseColumnOperator` to its implementation roots.
- The manifest's seven roots equal the audit's seven owner entries in the
  same order. Every owner has a direct `public import` and `import all`.
- All previous 33 required rows are unchanged. The six new rows match the
  source-declared names, their exact new implementation origin, and their
  kinds: one definition and five theorems. There are no duplicate owners
  or required names. Totals are **39 heads: 35 theorems and four definitions**.
- `physicalPatchedColumnMap` is added to `contractDefinitions`. This list
  now equals the set of all four required definitions, so the new actual
  map body is covered by the existing complete-body printing and rejection
  of open bodies or abbreviated output.
- Every byte from `for contractName in contractDefinitions do` through the
  end of the audit is identical to the published baseline. Including that
  line, the shared suffix has SHA-256
  `d57c8bace96f5f23177e8bd948f034bbc26c4cbdfaf630c61c9aefd783c11c28`.
  Changes before it are confined to the added imports, owner, six required
  rows, inventory sizes, and definition-body inventory.

Consequently the extension preserves the checks for actual module origin,
public export and declaration kind, complete closed public types, complete
contract bodies, and duplicate/unknown entries. Actual-origin enumeration
still covers private and generated declarations. New axioms, unsafe or
partial declarations, and recursive axioms outside `propext`,
`Classical.choice`, and `Quot.sound` remain rejected. This conclusion is
about the checker source and its coverage, not an executed audit result.

## Acceptance boundary

The previously recorded five-module source review and the separate plateau
review remain applicable to their unchanged hashes. No Lean source was
modified in this review. Fresh owned-root checks, the complete compiled
audit transcript, and evidence acceptance remain required. The original
`continuation-maps--breaking-sliced-inverse` action remains Open. No
manuscript change is indicated by this operator conversion.
