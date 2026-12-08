# Invariant area of the actual capped continuation class

## Scope and current acceptance

Contribution to `cylindrical-continuation-energy--class-identification`, whose
original statement remains: “Identify the relative class of the same actual
strip after the full-product boundary collar and endpoint caps.”

This contribution supplies the invariant-area attachment for the actual finite
capped representative. The broader action remains **Open**: equality of classes
at different cuts and identification with the original whole-strip collared
class are separate geometric obligations. No Maslov/index or final energy
identity is claimed here.

All nine required roots passed fresh strict Lean compilation. The exhaustive
audit covered 145 actual-origin declarations and all 16 required public
heads (11 theorems and 5 definitions), permitting only `propext`,
`Classical.choice` and `Quot.sound`. Both independent consumer proofs passed
their separate axiom guards. The complete inherited dependency bodies and
actual lookup precedence were rechecked after the successful runs.

The separate executable checker and mathematical reviewer accepted this finite
scope at proof-source commit `dff809c6783ff06ebd6902626c916cfdb4ba4b58`.
The final machine-readable decision is
[`verification.json`](continuation-invariant-area-776a/verification.json).
The [build certificate](continuation-invariant-area-776a/build-certificate/README.md)
preserves all 54 actual fresh output parts, raw logs, receipts, source bindings,
complete authenticated inventories, failed-attempt diagnostics and independent
reviews. It can be verified and extracted without this temporary workspace.

The expired temporary outputs were checked afresh; historical summaries are
not used as substitutes for missing bodies. Inherited dependencies are clearly
separated from the nine fresh roots. The original GitHub run refused retry;
new source commits requested fresh hosted CI, whose observed queue status is
recorded separately in
[`RESUME.md`](continuation-invariant-area-776a/RESUME.md).

## Mathematical result

Let `C` be the existing `SmoothCappedWindow`, retaining the literal negative cap,
physical finite window and positive cap. Its signed ambient chain and original
native labelled class are the already constructed objects

\[
c_C=c_-+c_{\mathrm{window}}-c_+,
\qquad [C]=[C_-]+[C_{\mathrm{window}}]-[C_+].
\]

Here `PolygonClass` is the existing labelled degree-two chain quotient
`polygonComplex.opcycles 2`. The complete end boundary is retained by
`PolygonClass.boundary`; these capped representatives are not asserted to be
cycles. The result evaluates that precise labelled class space.

The new theorem proves that the invariant native area character, with the two
actual boundary manifold models, evaluates this same class by

\[
\mathcal A([C])=\langle\omega,c_C\rangle
=\int C_-^*\omega+\int C_{\mathrm{window}}^*\omega-\int C_+^*\omega.
\]

The native application constructs this character from the original moved lower
graph brane and completed upper trace times the remaining stage. Their existing
smooth embeddings, native support atlases, Lagrangian conditions and the
closedness of the product form discharge every geometric hypothesis of the
generic normalization. No smooth-lift, isotropy, support identification or
area-equality assumption is added to the selected-family theorem.

For the identical original caps and cuts, the selected one-way and relative
applications therefore prove

\[
\mathcal A([C_k])-
\bigl(A_{\mathrm{strip},k}+A_{\mathrm{collar},k}\bigr)
=A_-(k)-A_+(k)\longrightarrow 0.
\]

For every positive allowance the absolute correction is eventually smaller
than that allowance. This is a sequence of evaluated actual finite classes;
it does not assert that the classes themselves are constant in `k`.

## Construction and source interface

All paths below are under `JainFirst/Pairwise/`.

| Source | Result |
| --- | --- |
| `NativeContinuationEndpointInvariantAreaSides.lean` | Lifts each of the six literal side curves through its actual smooth embedding, builds the intrinsic smooth chains, and proves `nativeClassUnrelabel_polygonClass_eq_ofSmoothChains`. |
| `NativeContinuationEndpointInvariantArea.lean` | Applies the existing `areaEvaluationFamily_of_twoSmoothSides`; proves `nativeClassAreaFamily_polygonClass_eq`, its three-integral form and its finite-window correction. |
| `NativeContinuationEndpointInvariantAreaBranes.lean` | Reuses the established native `pairArea` and actual brane geometry; defines `fixedBoundaryArea` and proves `fixedBoundaryArea_polygonClass_eq` without additional native geometric premises. |
| `NativeContinuationEndpointInvariantAreaApplication.lean` | Attaches invariant area to both original selected endpoint-correction theorems, retaining their charts, exact maps, caps, original packet weight, datum and exhausting cuts. |

The lower intrinsic chain is `negative + window - positive`; the upper chain
has the same piece signs and is negated in the relative boundary. The canonical
`Bool` to `Fin 2` equivalence preserves the two distinct labels. No endpoints
are collapsed or replaced by constant points in the chain normalization.

The relative theorem uses exactly
`translatedData Kfirst.family Ksecond.family bfirst bsecond T c`, for every
`T ≥ 0` and both independent parameters in `c`. Both same-end cap clocks are
the original starting clock. The physical tail thresholds remain `-T` and
`T + 1`, including at `T = 0`.

## Quantifier and witness order

The area character is fixed by the original geometry before the continuation
parameter, solution, cap record or cut. The selected endpoint charts precede
the positive allowance, neck length, both relative parameters and solution.
The existing endpoint theorem may choose a cap record after the solution and
allowance; the area attachment uses that exact record and its original cuts.
It makes no new choice of data, weight, brane, chart, strip or cap.

The independent consumer in
`continuation-invariant-area-776a/referee/Check.lean` tests this order on
arbitrary neck and two-parameter sequences. It keeps one common chart pair,
chooses one actual cap record per supplied solution, and then obtains diagonal
cut indices `k_m ≥ m` for any sequence of positive error allowances. It does
not assert a common cutoff or convergence rate over all solutions.

## Validation boundary

The uniquely named contribution manifest is
`ci/lean/contributions/continuation-invariant-area-20261207-776a.json`.
Its exhaustive audit inventories all declarations actually originating in the
four implementation modules, including generated/private constants, and
requires all sixteen explicit public heads with their original declaration
kinds. Only `propext`, `Classical.choice` and `Quot.sound` are allowed as
recursive axioms.

Compatible inherited dependency artifacts are checked against the exact
current sources, compiler, configuration and recorded input/output bytes.
Owned roots and the independent consumer must be freshly elaborated with
warnings as errors. Cache reuse and compiler receipts do not certify the
original mathematical contract. Operational admission deferrals are distinct
from compiler attempts and from successful checks.

## Paper correspondence and remaining construction

The scoped result supplies the fixed-brane class-area step used in §3.1 of
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, with the complete
compact factor retained in the actual collar. The independent bounded review
found no manuscript correction needed for this step; it does not certify
unreviewed portions of the manuscript.

The next geometric task is to compare the original capped representatives
while retaining their complete endpoint paths. The current sewn-square
homotopy changes the transverse parametrization of those paths, so the
fixed-full-path hypotheses of
`signedSquareClass_eq_of_fixed_end_homotopy` cannot be silently assumed.
Construct the actual fixed-path comparison or its endpoint correction chains,
then identify the cut-independent class with the original collared strip.
The downstream collared Maslov/index and final continuation energy statements
must concern that same class.

The adjacent `continuation-invariant-area-776a/next-construction.md` records a
specific unproved, unclaimed cut-comparison construction. It identifies the
extra same-chart centred, linear-label and whole-tail data needed before
convex interpolation of cut positions can be justified. It does not promote
the parent action or assert that current discrete cap fields already suffice.
