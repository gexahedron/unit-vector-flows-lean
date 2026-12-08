# The actual collared continuation class

## Scope and current disposition

Action: `cylindrical-continuation-energy--class-identification`.

> Identify the relative class of the same actual strip after the full-product
> boundary collar and endpoint caps.

This contribution supplies the whole-strip class comparison missing from the
PR #89 handoff. The exact proof source is `b14a17d1d2d8d0c93267080b0a2d1d783ad6c969`
in [PR #117](https://github.com/gexahedron/unit-vector-flows-lean/pull/117).
**The original action is accepted as Conditional**, with the original statement
and all three prerequisites unchanged. Its condition is copied verbatim from
endpoint-caps. The [verification record](collared-class-c70e/verification.json)
binds the [independent mathematical review](collared-class-c70e/original-contract-review.md),
the complete fresh build, the exhaustive audit and the independently extracted
byte certificate. The exact frozen proof commit also passed
[GitHub Lean CI](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48140773657).

The implementation is additive under
`JainFirst/Unconditional/ContinuationCollaredClass/`. It does not alter the
original continuation data, endpoint-cap implementations, coefficient labels,
analytic index construction, or another contributor's selected-family work.

## The class being identified

Fix the original actual continuation strip, its complete ordered input and
output paths, the full-product boundary collar, and the original pair of
endpoint charts and caps. Let `Q` denote the whole compactified collared
square. Its lower and upper boundaries lie on the two prescribed fixed
Lagrangian labels.

The existing smooth caps use a fixed transverse smoothing `r`. The matching
finite middle window uses the same smoothing. Write `Q_r` for the whole
collared square with that transverse parametrization. The literal finite
capped class is

\[
 [C_k]=[\text{negative cap}_k]+[\text{window}_k]
        -[\text{positive cap}_k].
\]

The contribution constructs the comparison proving that, beyond one index
depending on the actual strip,

\[
 [C_k]=[Q_r].
\]

In particular, the same original capped windows have equal classes at any
two sufficiently late retained cuts. No new cap record, chart, datum, or cut
sequence is selected in this assertion.

The complete sewn end paths can be nonconstant, even when the original raw
Hamiltonian chords are constant. Consequently transverse smoothing has to
retain the explicit endpoint correction squares. If `E_0` and `E_1` are the
squares traced by the original full negative and positive end paths under
the explicit interpolation from the identity to `r`, then

\[
 [Q_r]=[Q]+[E_1]-[E_0],\qquad
 [C_k]=[Q]+[E_1]-[E_0].
\]

The signs agree with the signed end boundary, positive end minus negative
end. Neither correction is assumed zero. This statement concerns the open
signed labelled class with its full endpoint boundary; an individual capped
window is not asserted to be a closed relative cycle.

For two strips with the same full ordered ends and the same clock values at
those ends, the correction squares coincide. Hence, at independently late
cuts,

\[
 [C^u_j]-[C^v_k]=[Q^u]-[Q^v].
\]

The interior continuation equations may differ. The endpoint comparison also
allows different interior clocks with equal endpoint values. This is the
class-difference statement needed by the manuscript's relative index and
area argument. It does not prove the downstream analytic index or Maslov
identification itself.

## Construction and retained choices

`RetainedCharts` strengthens the original endpoint-rate handoff at its
existing choice. It retains the exact chart, centered value, positive
coordinate radius, chart target ball, both original linear boundary planes,
and both side-image statements from that same witness. It constructs the
caps using those charts. A second independently chosen chart pair is never
identified with the first.

`TailConfinement` derives containment of every slice of the whole sufficiently
remote physical tail from the continuous native compactification at the
same constant raw endpoint. Bounds only on a sequence of slices would not
suffice. The original exhausting cut sequences eventually enter those
whole-tail regions.

`CutHomotopy`, `ActualCutFamilies`, and `CutIndependence` give an explicit
comparison of late finite windows. They interpolate the two physical cuts
inside the corresponding tail half-lines, use the actual radial-cap and
finite-window formulas, reverse the positive cap, and glue at fixed
longitudinal subdivisions. The full exterior sewn paths are fixed
throughout.

`CompactTailHomotopy` constructs the further comparison required for the
whole strip. Inside the retained chart, a convex interpolation deforms the
radial cap into the original compact tail. The interpolation remains in the
same target ball. The two linear subspaces preserve both boundary labels;
the center and attaching paths remain fixed. The same file proves the
signed three-restriction subdivision formula for the original whole square.

`SewnCompactTail` applies the original endpoint shear and transverse
parametrization to that raw homotopy. `WholeStripComparison` then assembles
the two compact tails and the actual finite middle window. Its conclusion
identifies the literal original `SmoothCappedWindow.polygonClass` with
`actualSewnWholeClass`, rather than merely comparing numerical areas.

`TransverseCorrection` proves the exact correction identity on the source
square and pushes it forward to the ambient labelled class.
`ActualTransverseCorrection` instantiates the construction with the original
collar and the already published explicit smoothing homotopy. The complete
end paths, not only their labels or endpoint points, determine cancellation.

## Actual selected applications

The final application theorems are in
`JainFirst.Pairwise.NativeCylindricalSelectedComparison`:

- `selectedContinuation_collaredClassIdentification_of_originalPacketWeight`;
- `selectedRelativeContinuation_collaredClassIdentification_of_originalPacketWeight`.

The original chart pair and its geometry precede every auxiliary parameter
and every actual strip. The cap record and eventual index can depend on the
strip, as they do in the original construction. No uniform-in-solution or
uniform-in-neck cut threshold is claimed.

The relative application uses the literal datum

```lean
translatedData Kfirst.family Ksecond.family bfirst bsecond T c
```

with `c : HilbertParameters × HilbertParameters`. Both supplied families,
both selected base parameters, and both components of `c` are retained
independently. The theorem covers every `T ≥ 0`, including `T = 0`, with no
upper neck bound. It derives exact tails and both compact-clock plateaux
from this producer; it does not ask for a class equality, cap homotopy, or
tail-confinement conclusion as an additional input.

The remaining upstream contract is the same one already recorded by the
fixed-boundary-collar and endpoint-caps actions: the required original
selected one-way and relative strips must be represented by these retained
families. The published round-trip producer and the separately recorded
finite selected-map face requirements have not been identified by this
contribution. Once this exact same-object prerequisite is supplied, the
generic and selected class constructions require no new internal class
argument. The independent review accepts Conditional status on precisely that
remaining prerequisite; the complete executable and artifact checks have passed.

## Correspondence with the paper

The source is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`: the
whole-tail radial contraction following `lem:vanishing-end-caps`, and section
3.1's moving-boundary collar and relative collared-class formula.

The full-end correction formula makes the cap-smoothing comparison explicit.
The manuscript uses differences between strips with the same ordered ends,
so these corrections cancel exactly as required. The reviewed class step
does not require changing the paper's theorem. The upstream family-face
question remains visible and belongs to the existing separate action.

## Verification

The contribution manifest is
`ci/lean/contributions/collared-class-20261208-c70e.json`. It names all 16
implementation roots and the exhaustive `Audit` root. The audit requires the
explicit public theorem/definition inventory and scans every declaration
whose actual origin is one of those implementation modules, including
private and generated declarations. Its recursive axiom allowance is exactly
`propext`, `Classical.choice`, and `Quot.sound`.

All 16 implementation roots and the Audit passed a fresh warning-as-error
check through the unchanged common `tools/lean/ci.py::_strict_check_seeded`
driver. The private dependency view excluded every owned cached output. The
fresh audit covered all 469 actual-origin declarations in the 16 implementation
modules, including 253 private declarations, and 127 required public heads:
92 theorems, 34 definitions and one structure. Only the standard three axioms
occurred. The 16 implementation logs contain no warnings.

Independent executable review checked all 102,375 frozen inputs, all 2,902
project-source Git bindings, 528 actual import entries, both complete native
lookup inventories, all raw receipts and logs, and all 102 fresh compiled
output bodies. The before/after input inventories are identical. Compatible
compiled dependencies were authenticated and reused; this does not assert
a fresh rebuild of the entire repository and external dependency closure.

The [portable certificate](collared-class-c70e/build-certificate/README.md)
preserves the actual fresh bodies, source snapshots, raw records and reviews:
5,958 regular files in 46 ordered parts. A separate verifier safely extracted
every entry and compared all fresh bodies and original records to measurements
made before packaging. The final acceptance links that independent review;
the archive does not contain its own outer acceptance record.

GitHub's unchanged Lean CI also completed successfully for the exact frozen
proof commit (run 48140773657, attempt 1). The
[API observation](collared-class-c70e/hosted-ci-observation.json) records the
successful scoped-fresh-check step. This later observation is kept outside
the immutable local certificate, whose raw records correctly describe their
earlier observation time. No additional axiom, placeholder, compiler-gate
change or manuscript amendment is part of this acceptance.
