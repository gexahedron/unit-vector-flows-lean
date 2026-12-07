# Retained relative-continuation readouts and compact section attachment

This contribution constructs the compact relative continuation section from an
original native solution and its end-jet estimates. It also supplies the finite
moving-readout and domain-preservation part of the prescribed moving-boundary
construction. The broad action `continuation-analysis--parameter-sections`
remains **Open**: the contribution discharges supporting construction obligations,
not the entire original homotopy-section contract.

Proof PR: [#92](https://github.com/gexahedron/unit-vector-flows-lean/pull/92).
Pinned proof source: `07c2d8a488c250651245b54e13851938d886dcd3`.
Contribution manifest:
`ci/lean/contributions/relative-continuation-retained-readouts-20261207-002968.json`.
The exact compiler/evidence result is recorded in `acceptance.json`; the readable
mathematical reviews and manuscript map are independent of that executable gate.

## Main construction

Let `Qf` and `Qr` be the original two compact continuation families, `bf` and `br`
their supplied selected parameters, and `p₀ = (T₀, c₀)` the center. The theorem
`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_compactRelative_nativeContinuationSection`
takes an actual solution `u` of
`selectedCompactRelativeData Qf Qr bf br T₀ c₀`, the two smooth boundary
embeddings, a weight `δ ≥ 0`, and `ContinuationStripFullEndJets u δ`.

It constructs one physical tube `C`, one completed section `Ψ`, the actual state
derivative `L`, and the full parameter derivative `Bparam`. With the very same
retained boundary tangent planes and weighted completion, the conclusions include:

- `Ψ` is jointly smooth on the whole retained state region times the real neck
  parameter and the full Hilbert perturbation space.
- `Ψ (0, p₀) = 0`, and its derivative at the center is `L.coprod Bparam`.
- Both derivatives are identified with the original native residual and its
  derivatives in the retained frame. The almost-complex structure is allowed to
  depend on the geometric parameter.
- For a smooth-core state and `T ∈ (T₀ - 1, T₀ + 1)`, with every original Hilbert
  parameter `c`, the section equals the weighted framed native residual of the
  literal physical tube map, almost everywhere on the open strip.
- In that same parameter neighborhood, a smooth-core section zero is equivalent
  to the pointwise original continuation equation on the open strip.
- In that same finite-neck parameter neighborhood, every zero in the full
  completed state region satisfies the uncut original weak coordinate equation
  almost everywhere, in the same fixed tube.

The cutoff `R = |T₀| + 2` is chosen before the tube radius. The construction never
silently shrinks that resulting radius, reselects the tube, changes the weight,
or replaces the complete parametrized chord paths. The full region smoothness
statement and the local physical readback statement have different scopes;
physical readback is asserted on the indicated finite neck neighborhood.

## What is constructed instead of assumed

The earlier `compact_section_realizes` interface required smooth coefficients,
their identities with the native expression, a bounded background and its open
domain for a supplied physical tube. The earlier retained-readout coefficient
theorem reduced these inputs to finite readout geometry. The new construction
now returns that geometry together with the actual tube.

| Former supplied input | Construction in this contribution |
|---|---|
| A physical tube at the original solution, with compatible boundary planes | `exists_fixedSphereProductReadout` constructs the tube, exact center map, full endpoints, both branes and tangent-plane identities. |
| A finite feature map and bounded feature jet | The retained readout contains the source clock, full finite feature map and its first jet; the end-jet hypothesis supplies the required bound. |
| A smooth ambient readout, normalization and open coefficient domain | The constructor retains the smooth ambient retraction and open domain with the same readout and unchanged displacement ball. |
| Smooth coefficients with native identities | The compact attachment applies the accepted coefficient producer to those retained witnesses. |
| A completed section and its actual state/parameter derivatives | The compact attachment applies the accepted weighted-section calculus with that same tube, frame, completion, radius and weight. |
| Identification of represented section zeros | The native-zero module proves the smooth-core equivalence and completed weak-equation implication. |

This is a reduction to the repository's existing finite-dimensional geometry,
coefficient calculus and weighted-section results. It does not introduce a new
Floer-theory axiom or assume the desired section-realization conclusion.

## Moving finite readout

`NativeRelativeContinuationSectionMovingReadout.lean` works in the literal
ambient space used by the planar/sphere target. For an actual reference readout
`q₀` and the prescribed shear clock, it proves joint smoothness, the vertical
chain rule, and equivalence of vertical injectivity before and after the shear.
The clock is independent of the displacement variable, as required by that
chain rule.

The standard domain in which every sphere coordinate is nonzero is preserved by
the shear. Consequently the entire readout coefficient domain is equal to the
original domain for every real shear time. This requires no time bound and no
smaller displacement ball. The theorem concerns this specified normalization
domain; it does not identify it with an arbitrary existential ambient retraction
domain from the compact construction.

The raw finite clock agrees with the actual `sectionGaugeClock` on the whole
closed strip for every neck parameter. Bounded-source saturation and physical
tube readback use `T ∈ (T₀ - 1, T₀ + 1)`. At the reference parameter the physical
readout is literally the original readout, and on that neighborhood
`relativePhysicalReadout_eq_tube` identifies it with the actual
`relativeMovingTube` throughout the original displacement ball.

The reference cylindrical readout and its range inclusion are still supplied.
Full moving coefficients `G/F`, including the horizontal terms from source and
parameter derivatives of the moving shear, are not constructed here.

## Files and public interface

| Source under `JainFirst/Pairwise/` | Role | Required public heads |
|---|---|---:|
| `NativeRelativeContinuationSectionCompactReadout.lean` | Construct one retained tube/readout/first-jet/domain package from the original solution. | 7 |
| `NativeRelativeContinuationSectionNativeZero.lean` | Recognize original pointwise smooth-core zeros and completed weak zeros. | 2 |
| `NativeRelativeContinuationSectionCompactAttachment.lean` | Construct the compact relative section and identify its actual derivatives. | 1 |
| `NativeRelativeContinuationSectionMovingReadout.lean` | Preserve moving finite readout geometry and the complete original coefficient domain. | 20 |
| `NativeRelativeContinuationSectionReadoutAudit.lean` | Audit every declaration of actual implementation origin, including private/generated declarations, and the 30 required public heads. | Audit |

The audit enforces actual origin, exported visibility and exact declaration kind
for every required head, and recursively permits only `propext`,
`Classical.choice`, and `Quot.sound`. The two Prop-valued instances are correctly
required to have theorem declaration kind. Their kind-table repair changes no
implementation theorem or hypothesis.

## Manuscript correspondence and remaining assumptions

The correspondence map is in [paper-correspondence-map.md](paper-correspondence-map.md).
It checks the fixed-boundary residual in Section 3, the compact relative
comparisons and moving change of variables in Section 3.1, and the manuscript's
end-asymptotic background. No mathematical manuscript correction was identified
within this scope; the manuscript is unchanged.

The significant retained analytic input is `ContinuationStripFullEndJets u δ`.
It contains all-order exponential end control toward the actual full chord
paths at rates strictly above the same weight, together with global closed-strip
jet bounds. It is stronger than endpoint convergence. The constructor uses its
global first-jet component. Applying the existing continuation end-analysis
theorems to every required relative datum at the already retained weight remains
a separate attachment. The original `ContinuationStrip` also already supplies
smoothness, boundary conditions, its equation and finite energy; this theorem
does not construct an original solution.

The following obligations remain open in the larger argument:

1. Construct the actual moving `G/F` coefficients and attach the accepted moving
   section calculus with the same readout, clock, tube, domain and completion.
2. Attach full end jets for all required relative members at their original
   retained weight and end operators.
3. Attach same-state Fredholmness, its geometric index interpretation and the
   required relative regularity. The full Hilbert parameter is not a
   one-dimensional index extension.
4. Recover smooth finite-energy native solutions from arbitrary completed zeros
   and prove native zero-chart coverage, including the required relative
   boundary charts.
5. Complete the separately owned compactness, energy/class, gluing and count
   identities needed for the paper's global continuation argument.

The source and paper reviews are [compact-math-review.md](compact-math-review.md)
and [moving-math-review.md](moving-math-review.md). They were written independently
of the respective source authors. They pin the four implementation byte strings
at `e32d7364`; those byte strings are unchanged at proof source `07c2d8a4`, whose
only change is the two declaration-kind entries in the aggregate audit.

## Verification and coordination

The validation helper is separate from the proof PR and is never merged. It
authenticates the pinned successful PR77 checkpoint, all 2,226 project
prerequisites and the pinned external foundation before compiling any owned
root. It deletes all five owned outputs, performs all five fresh strict checks,
rechecks the prerequisite evidence afterward, and requires the exhaustive audit.
An independent consumer checks the source, executed controls, actual workflow,
raw receipts, compiler recipes, input snapshots, recursive source certificates,
owned output bytes and complete audit transcript. Official external caches are
the declared trusted build foundation; their source/revision/configuration and
artifact inventories are checked, without claiming a fresh rebuild of them.

Failed diagnostic runs are retained as diagnostics and do not establish aggregate
acceptance. The final executable result, exact run/attempt/artifact identities,
source bridge and independent evidence reports are in `acceptance.json` and the
accompanying evidence files. This is scoped validation of the five manifest
roots, not a claim that the whole-project CI has passed.

The original full action is preserved in `original-contract.json`; its canonical
SHA-256 is `4fc4b655b198658e02068ca2ccdf83140dea2ad9d1944066b67e83353d155b41`.
The work was claimed early under session `00296802fa1d`. It adds uniquely named
files, leaves existing relative-data and section/frame/Fredholm sources read-only,
and preserves every peer's claim. No blueprint statement, dependency, status,
layout or manuscript is changed by this contribution.
