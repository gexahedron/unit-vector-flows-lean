# Compact relative-family adapter design and current ledger scope

Read-only source review by paper_audit. Proof snapshot: d8941f8f66017af24b1d49c2d91ebff87106a8a6. Current paper/ledger snapshot: bb6957099011e07b7776e223e38c2c3403485c2c. This is a design report, not a compilation certificate or an action-closure claim.

## What the current proof requires

The compact fixed-boundary branch remains part of the paper. In `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, the ordinary fixed-boundary continuation discussion is at lines 759–811, the moving relative round trip at lines 1360–1406, and the separate compact fixed-boundary relative round trip explicitly at lines 1408–1420. PR #225's `blueprint/evidence/open-obligation-reduction-20261210/mathematical-reconstruction.md`, lines 7–11, preserves both `translatedData` and `selectedCompactRelativeData`. It removes an unnecessary extra finite comparison-map face; it does not remove compact relative homotopies.

The frozen Original/Aggregate modules implement only the actual moving `translatedData` branch. That limitation is explicit in their module documentation and in the prior current-paper report (blob 45a4a34b075b0afbab8c31337de00c06b298954d).

## Existing compact geometry is sufficient for a concrete conditional reducer

The following accepted source interfaces provide the physical construction. Their geometry must be retained literally.

| Existing source | What it already supplies |
| --- | --- |
| `NativeRelativeContinuationCompactRelative.lean` | `selectedCompactRelativeData Qf Qr bf br τ c`, with c : HilbertParameters; exact identity at τ=0; original selected forward/reverse members in the broken limit; original collars and boundary structures |
| `NativeRelativeContinuationSectionCompact.lean` | `compactNeckNeighborhood`; `compact_section_realizes` on the original weighted tube; joint smoothness, actual residual readback on the represented smooth core, state and parameter derivatives; local cutoff |τ₀|+2 |
| `NativeRelativeContinuationSectionCompactReadout.lean` | `FixedSphereProductReadout`, with one exact tube, both full ends, both original embedded boundary supports, tangent iff statements, finite feature/readout/background/domain |
| `NativeRelativeContinuationSectionCompactCoefficients.lean` | `compact_coefficients_of_retained_readout`, producing jointly smooth original principal/zeroth coefficients at that same tube/radius |
| `NativeRelativeContinuationSectionCompactAttachment.lean` | `exists_compactRelative_nativeContinuationSection`, constructing the full physical section from the original native strip, nonnegative retained weight, and actual full end jets |

The compact target is the original sphere product `Dart Edge → UnitSphere`; its state fibre is `Dart Edge → EuclideanSpace ℝ (Fin 2)`. It is not the moving cylindrical fibre. The generic Selection/Reassociate/Index modules already allow these differing fibres.

## Minimal exact compact API

A proposed `OriginalCompactChart` would retain the following fixed data before selection:

- The same finite Edge, endpoint data A and B, opposite `CompactContinuationFamily` records Qf : A→B and Qr : B→A, and the supplied selected parameters bf/br.
- The same lower/upper smooth embeddings j₀/j₁ and their ranges, positive or nonnegative retained weight δ, and complete input/output `HamiltonianChord A (range j₀) (range j₁)` objects.
- A centre (τ₀,c₀), one original `SpatialStripTube`, its centre native solution and exact map equality, both full end paths, original fixed boundary supports and exact tangent iff clauses.
- The actual bounded feature background, open coefficient domain and native principal/zeroth coefficients used by `compact_section_realizes`.

Its completed map would be the literal `S.spatialRelativeSection ... (|τ₀| + 2)`, not an independently supplied function. Its physical map would simply be `S.map x`; the compact boundary geometry does not move with τ.

The native carrier would be exactly:

```lean
ContinuationStrip (selectedCompactRelativeData Qf Qr bf br τ c)
  (fun _ => Set.range j₀) (fun _ => Set.range j₁)
  input.val output.val
```

The designated native domain can again consist of represented smooth-core coordinates in the original finite-neck neighborhood that equal an actual native strip. Existing Sard–Smale permits an arbitrary designated subset, so this does not require a theorem that every completed zero is a native strip.

A constructor module could build this chart from `FixedSphereProductReadout` and `compact_coefficients_of_retained_readout`. A second constructor can use `exists_fixedSphereProductReadout` from the original δ and full end-jet certificate. Both would preserve the exact tube (HEq if planes are transported), centre, background/domain, and original native map; neither assumes regularity.

The exact weighted state is second countable by the same existing finite-fibre `cobordismFixedBoundary_finiteJointStripW1p_secondCountable`; the actual Hilbert space is second countable by `secondCountableTopology_hilbertParameters`. These are standard established inputs, not new analytic chart hypotheses.

## Residual selection and one common parameter with moving problems

The compact selector has literal parameter Λ := HilbertParameters. The moving selector has literal parameter Λ×Λ. These are different Lean carriers and must not be silently identified.

There is a simple faithful simultaneous construction that keeps the current moving parameter pair. First derive the compact all-problem residual property Rcompact(c) on Λ from its actual geometric input packets. Derive the moving property Rmoving(c₊,c₋) on Λ×Λ using the existing Aggregate module. Pull Rcompact back through the first projection and intersect the two residual sets before making any choice:

```lean
have hCompactPair : ∀ᶠ c : Λ × Λ in residual (Λ × Λ), Rcompact c.1 :=
  (tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst) hCompact
have hBoth := hMoving.and hCompactPair
```

The named projection theorem already exists in Mathlib/Topology/Baire/BaireMeasurable.lean (line 189). This uses a continuous open projection; it makes no arbitrary pullback-of-residual claim.

One point in a prescribed positive-radius ball of Λ×Λ then supplies c₊ for every compact relative family and (c₊,c₋) for every moving family. The original selected comparison parameters bf/br remain unchanged. Since the product norm is the maximum norm, membership of the pair in the radius-r ball gives the same radius-r allowance for the compact first coordinate. A fresh third Hilbert coordinate is unnecessary. A product with independent compact and moving parameters is also valid, but would change the top-level retained relative carrier and require explicit analytic-ball bookkeeping.

For countably many compact comparisons/full endpoint pairs, derive each residual set from its packet and intersect before the above projection step, just as the existing moving Aggregate does. The concrete enumeration still needs to be attached to the actual compact comparison list; assuming only a supplied Countable type does not establish completeness of the paper's list.

## The analytic premises that still have to be supplied

The compact analogue would require, at every represented original positive-neck native point, the exact fixed-c state-plus-neck Fredholm derivative and the exact joint state+neck+c derivative onto. It would also require a countable native chart cover and exact original-weight identity state regularity at τ=0. Those are the same kinds of predecessors used in the moving reducer, but they are not supplied by a compact section construction alone.

This produces a precise current ledger-scope mismatch:

| Current action | Current contract scope | Consequence for a compact adapter |
| --- | --- | --- |
| parameter-data | Broad relative inverse-homotopy statement; accepted reconstruction retains both families | Exact compact family already exists |
| parameter-sections | Broad original residual/physical chart statement | Existing compact physical producer gives the local section attachment |
| parameter-fredholm | Broad literal state-plus-geometric operator statement | Compact all-native-point Fredholm attachment is still needed; a centre-only local theorem is insufficient |
| universal-onto | Ordinary retained continuation-family onto statement | Potential upstream ingredient; it does not by itself identify the compact relative c derivative |
| parameter-universal-onto | Its explicit assumptions specialize to retained cylindrical selected members, two opposite moving comparisons, two-sided c, and round-trip moving track | This moving contract cannot be instantiated to `selectedCompactRelativeData` merely by renaming variables |
| parameter-chart-cover | Explicitly the same selected cylindrical members, comparison members and two-sided parameter space | A compact native atlas/countable cover attachment is not supplied by that moving contract |
| identity-face-regularity | Explicitly all proper cylindrical stages, stationary starting test graph, same cylindrical weight | Compact fixed-boundary identity regularity needs its own exact original-chart/weight attachment |

The parent parameter-regularity action and the paper are broader than these three specialized predecessor descriptions. Adding a compact reducer would expose the missing compact instances; it would not prove them. It would be misleading to claim the full parent action closed from moving-only predecessor contracts. This is a ledger attachment/scope issue, not evidence that the paper must be changed.

The present moving hFredholm/hTotalOnto/hCover hypotheses are global in c, matching the explicit moving contracts. No extra global-versus-small-ball premise was found. A compact design should retain all-c hypotheses if that is what its eventual suppliers establish; otherwise localize the designated domain and hypotheses to an admitted open set before selection. No such localization is needed for the current moving source.

## Smooth-core recovery and implementation cost

The represented core is not the space of compactly supported coordinates: it retains a smooth representative with the exact weighted raw jet. Compact support occurs only in the dense generating core. Thus there is no mathematical obstruction from noncompact native tails.

For moving readouts, compactFeature and feature_eq_stripMap are already stored; the existing `continuation_value_smooth_of_physicalSmooth` plus `mem_core_of_fullBoundedValue_contDiffOn` gives the desired connector.

For `FixedSphereProductReadout`, the constructor internally constructs compactFeature, but the current record retains only its smooth uncompactified feature and readback. The existing smooth-coordinate helper is phrased with `feature : C(Square,Z)`. Its proof uses only the pullback feature's smoothness, exact readback and vertical invertibility. A compact implementation can preserve the constructed compactFeature witness, or use the same local argument for an arbitrary smooth feature. This is a small missing connector; no extra compact-support axiom should be introduced.

Estimated source scope is one concrete compact selector module, one constructor/core connector module, and a short actual-family aggregation/joint-selection section. It would also require importing the exact compact attachment dependency branch, expanding the exhaustive origin/type audit, and fresh compilation/evidence for every added root. Given the ongoing validation of the frozen seven implementations, the compact work should be treated as a separate explicitly reviewed extension, not silently inserted into an already bound source checkpoint.

No implementation, action-record edit, theorem promotion, or claim of compact analytic completion is made by this report.
