# Actual off-centre ordinary splice recovery

**Status: UNCOMPILED SOURCE CANDIDATE; independent source/API review pending.**
This research package continues action **#213,
continuation-maps--breaking-sliced-inverse**. It contains four new
modules, with 11 public theorems, four concrete definitions and two
private supporting theorems. It does not change production, frozen
earlier candidates, workflows, contribution manifests or blueprints.

## Outcome

For the literal negative or positive continuation preglue and the
already retained ordinary `CompletedPhysicalSection C`, the final
theorems construct **one recovery map Q**, one rate \(\kappa>\delta\)
and one bound \(B>0\), all before the neck length \(R\) or its
admissibility proof is supplied.

On the original width-two splice window inside `openStrip`, put
\[
s_R(z)=z+(R,0)\quad\text{(negative)},\qquad
s_R(z)=z-(R,0)\quad\text{(positive)},
\]
\[
e_R(z)=\iota(\operatorname{preglue}_R(z))
       -\iota(u(s_R(z))),
\qquad
\xi_R(z)=Q(\chi_C(s_R(z)),e_R(z)).
\]

The final source proves:

1. \(\xi_R(z)\) lies in the ball of **exactly the original radius**
   `C.tube.radius`.
2. The original ordinary feature–coordinate pair lies in the original
   `mixedStageCompatibleCoreSpatialCoefficientDomain`.
3. Evaluating the literal original ordinary tube at
   \((s_R(z),\xi_R(z))\) gives the actual centre of `T.frames R hR`.
4. This physical readback is a **full source-germ equality** at \(z\),
   not just equality of a value.
5. \(\xi_R\) is locally \(C^\infty\) at \(z\).
6. Its value and full source derivative satisfy
   \[
   \|\xi_R(z)\|+\|D\xi_R(z)\|
   \le B e^{-\kappa R/2}.
   \]

The source locations are exactly
\[
|z_1+R/2|\le1 \quad\text{(negative)},\qquad
|z_1-R/2|\le1 \quad\text{(positive)}.
\]
The closed horizontal endpoints of these windows are included.
The transverse strip endpoints \(z_2=0,1\) are not included in this
package.

The two public final theorems are
`exists_negative_actualOrdinary_spliceRecovery` and
`exists_positive_actualOrdinary_spliceRecovery`.

## Proof chain and original data

| Module | Work actually discharged |
| --- | --- |
| `RegionalFiberDifferenceFirstJet` | Converts the existing compact finite fibre-difference estimate into a full source-operator-norm estimate at one point, with a constant preceding all fields |
| `ContinuationPreglueResidual/AmbientFirstJet` | Converts the original cutoff-coordinate first jet into the actual physical preglue's ambient first jet relative to the complete matched chord |
| `ContinuationPreglueResidual/AmbientOrdinaryDifference` | Derives the difference between the actual preglue and the original translated ordinary component from matched original endpoint jets at a common rate above \(\delta\) |
| `NativeContinuationPreglueOrdinarySpliceRecovery` | Instantiates production recovery at the original ordinary radius and attaches the derived smallness, first-jet bound, exact physical readback, source germ and coefficient-domain certificate |

### Regional finite calculus

Production `exists_fiberDifference_firstJet_bound` gives the value
and directional derivative estimate for
\(Q(a,v)-Q(a,0)\) on one compact finite parameter range.
The new regional lemma applies the chain rule at the actual point,
then uses the existing
`norm_plane_linearMap_le_directions` to bound the full derivative
operator norm by its two source-coordinate values.

Only pointwise smallness and local differentiability of the actual
displacement enter. A global smallness condition on the whole strip
would be false for the preglue-versus-ordinary difference, and is not
assumed here. A factor of three is kept in the constant to combine
the value and two directional estimates.

### Physical ambient error, including the full chord derivative

The finite formula is the original production
`ambientChordTube i coordinates`:
\[
(t,v)\longmapsto
\iota\bigl(\operatorname{flow}_P(t,\operatorname{chart}^{-1}(v))\bigr).
\]
Its value at \(v=0\) is the full matched chord \(\iota(\gamma(t))\).
The proof differentiates the **difference** from that profile.
Consequently the nonconstant chord's transverse derivative is retained
and cancels only in the actual difference.

The preglue's original buffered chart formula gives a physical source
germ throughout the width-two window, including its horizontal
endpoints. The production `eventually_cutoffCoordinate_C1` supplies
the coordinate value and full first derivative at the original rate.
The finite calculus then gives the ambient relative first-jet bound.

For the original ordinary component, production
`ambient_relativeFirstJet_of_endJets` supplies the same two kinds of
error directly. The negative component is evaluated at \(z+(R,0)\);
the positive at \(z-(R,0)\). On the splice window, the resulting
ordinary exponential factor is bounded by
\(e^\kappa e^{-\kappa R/2}\). This factor is absorbed into the
constant, without lowering the common rate.

Both ordinary and preglue errors are measured against the same full
time-dependent chord. Their subtraction is exactly \(e_R\), as a
function, so the full derivative difference follows by the product
norm and ordinary derivative subtraction. No physical-map equality
on the splice window and no PDE for the global preglue is assumed.

### One original tube and its whole radius

Production
`exists_mixedStageCompatibleCoreSpatialRecovery` accepts any positive
prescribed fibre radius. Here that radius is literally
`C.tube.radius`. It supplies \(Q\) on an ambient neighbourhood of the
compact original ordinary feature range and gives exact readback into
the canonical compact tube.

The field `C.compactTube_eq` identifies that canonical tube with
the **same retained ordinary tube**. No replacement chart, regular
continuation family or new ordinary model is chosen.

The original `C.background_eq` and the production feature bound give
\[
\|D\chi_C\|\le2\|C.\mathrm{background}\|,
\]
also after the displayed source translation. Applying the regional
finite estimate to \(Q\) gives the recovered coordinate bound. Its
zero-displacement value vanishes on every original compact feature.

For sufficiently large \(R\), the previously derived ambient error
is smaller than half the ambient recovery neighbourhood radius.
This only increases the neck threshold. It does not shrink the
retained fibre radius or alter any selected state.

The actual feature–coordinate pair belongs to the original
coefficient domain by production `mem_coefficientDomain_of_tube`,
using exactly the recovered point's membership in the original
tube ball. No coefficient-domain membership is added as an input.

The strict derived ambient smallness and continuity also hold in a
neighbourhood of each point under consideration. Reapplying the same
recovery there proves the full physical source-germ equality. This
argument does not need the neighbouring points to remain inside the
closed horizontal width-two window.

## Exact remaining hypotheses

The actual application theorems take:

* The original graph, stage, ordinary datum and axes, and the literal
  ordinary `CompletedPhysicalSection C` at the original weight
  \(\delta\).
* The actual retained `NegativeBreakingFrames` or
  `PositiveBreakingFrames T` for the original matched pair and its
  original chord-flow coordinates.
* The production `EndpointRateSupplier` at that same \(\delta\),
  and the original `NegativeExactCollar` or
  `PositiveExactCollar`.

The two matched end-jet certificates, their common rate, ambient
smallness, first-jet estimates and recovery field are **derived**
from these inputs. No neck-uniform comparison bound, coordinate
transition estimate, residual-zero premise or translation isometry
is supplied as an additional hypothesis.

The conclusions preserve the original ordinary tube, frame, operator,
endpoint paths, stage, weight and ambient carrier. They do not modify
the original index-one translation-kernel or phase data.

## What this does not yet establish

The recovered field is a regional pointwise coordinate field. This
package does **not** produce a global element of `StripW1p δ C.planes 4`
representing the whole preglue. It also does not prove trace-plane
compatibility at the strip boundaries.

The physical source germ is an input to the forthcoming full
fibre-variation covariance calculation. It is not by itself a
coefficient-conjugacy theorem. In particular, the global preglue has
a nonzero residual on the splice window; the reader-residual
correction from the earlier package must be retained.

The existing production
`completedSection_coefficients_eq_pair` can identify the original
ordinary finite coefficients at the recovered coordinate when
instantiated with the original height-Hamiltonian equality. That
identity must come from the actual ordinary datum; it is neither
assumed silently nor manufactured from the weak fact that a
`CompletedPhysicalSection` exists.

The remaining implementation must attach the full first-jet
covariance, compare the actual original coefficient symbols with
the required rate, and assemble the weighted completed cut/patch
operators with the original translation kernel and phase.
The present source does not close action #213.

This concrete recovery is for ordinary stage endpoints on the sphere
product. Compact endpoints with other branes and moving edge-first
endpoints still need their own original model/transport adapters.

## Dependencies and validation

These four modules depend only on production sources plus each other.
They do not import `RegionalReadoutJets`, the ten retained-native
research modules, the frozen generic preglue comparison, or the
ordinary-collar candidate package.

The production inputs were read at the immutable
`feb57f942cde3a9e2825a4074706e3d4eaa96a40` baseline; their exact
blob and SHA256 identities are recorded in `PROVENANCE.json`.
Direct `import all` of the production `BlockF2ClosedCore` module
supplies the private `stripClosed_mem_nhds` helper where used.

Author review checked the original radii and selected data, both
translation signs, the original rate gap \(\kappa>\delta\), the full
chord derivative, the distinction between regional and global
coordinates, and the private helper visibility. No compiler or
workflow was run. Source checks, unchanged production references
and public readback hashes do not constitute proof acceptance.
