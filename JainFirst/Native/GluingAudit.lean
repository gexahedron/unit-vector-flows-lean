module

public import JainFirst.Native.GluingNodalMatching
public import JainFirst.Native.GluingCorrectionGraph
public import JainFirst.Native.GluingRecovery
public import JainFirst.Native.GluingConstantStrip

/-!
# Critical path 4: exact signatures, audit, and remaining geometric obligations

Status: partial library progress. Neither polygon gluing onto a Gromov neighbourhood
nor constant-strip/disc smoothing has been proved. No root card is closed and no
new hypothesis has been added to a root declaration or card. All source additions
are in the exclusive `JainFirst/Native/Gluing*` prefix. Scratch logs use
`.lake/scratch_gp4/`.

The exact geometric targets and boundary/end setting are stated first in
`GluingNodalMatching`. The library and coefficient results have no Morse or pearl
inputs. The Banach and topological lemmas apply beyond compact monotone targets;
the native constant-component results use the existing time-dependent
`Floer.StripData`, with Hamiltonian identically zero. Their application is the
unmarked-strip convention `K = 0`. They do not assert that an arbitrary supported
interior Hamiltonian admits a constant strip.

## Proved content

* `surjective_equation_evaluation_iff`: simultaneous equation/evaluation
  surjectivity is equivalent to equation surjectivity and evaluation surjectivity
  on its kernel.
* `fixedEvaluation_regular`, `fixedEvaluation_bijective`: fixing a single regular
  evaluation gives a surjective Fredholm operator, subtracts the evaluation
  dimension from the index, and gives a bounded right inverse. Equality of the
  original index with that dimension makes the restriction bijective.
* `nodalPair_regular`: a regular broken pair and regular evaluation on one kernel
  suffice for a regular node-matched operator, index equal to the sum of component
  indices minus the matching dimension, and a bounded right inverse.
* `exists_sliceZeroHomeomorph`, `exists_neck_slice_homeomorph`: the Newton estimates
  give a homeomorphism onto the full small slice zero locus. This locus is defined
  by the equation and ball/range constraints, independently of the constructed
  solution. The inverse is projection. The large-neck correction is bounded by
  `4 * B * A * exp (-(delta * R))`; its inverse operators are constructed by the
  integrated Neumann formula.
* `norm_sub_zero_le_residual`: every point in the small slice is within
  `2 * H * norm (f x)` of the corrected zero.
* `recoveredModuliHomeomorph`: representation, recovery, and gauge compatibility
  transport an analytic slice chart to a prescribed geometric neighbourhood.
  Every geometric premise is explicit; none is established for Gromov topology here.
* `stationary_strip_map`, `stationary_strip_endpoints`, `stationary_strip_unique`,
  `zeroEnergy_strip_unique`: stationary zero-Hamiltonian native strips are constant,
  connect only equal generators, and are unique at a prescribed intersection.
* `constantStripDiscFiberEquiv`, `card_constantStripDiscFiber`,
  `weighted_constantStripDiscFiber`: retaining the actual stationary main strip
  gives exactly the sum of the two labelled Maslov-two evaluation fibres. Arbitrary
  additive coefficients are allowed, including coefficients in the completed probe
  ring. This is multiplicity one for nodal configurations, not for smoothed ends.
* `constantStripBubblePotential_eq_sum`: for two lifts of the same background,
  the unsigned nodal count is exactly the sum of the two actual disc potentials.
  In characteristic two with source potential zero this is the intended scalar;
  identifying it as a coefficient of the square of the differential remains open.

The commands below print the full elaborated signatures of all 32 new public
constructions and results, including every implicit parameter and typeclass.
They also print the actual axiom dependencies of each declaration.

## Every conditional input

All ambient normed, manifold, smoothness, Hausdorff, finite-dimensional, and
completeness assumptions appear in the printed signatures. The additional inputs
are as follows; none is discharged for arbitrary geometric polygons by this work.

1. `surjective_fixedEvaluation`: the equation operator is onto and its single
   evaluation restricted to the kernel is onto. `fixedEvaluation_regular` adds
   Fredholmness and a finite-dimensional evaluation target.
   `fixedEvaluation_bijective` also assumes index = evaluation dimension.
   `nodalPair_regular` assumes Fredholmness and surjectivity of both component
   operators and evaluation surjectivity on the first kernel. These are the
   target's regularity hypotheses once native operator realization is supplied.
2. `sliceZeroHomeomorph`: a continuous family of small slice zeros and uniqueness
   of every zero in each closed ball/range slice. `exists_sliceZeroHomeomorph`
   derives that family and uniqueness instead, from: complete source, nonnegative
   `H,C,r`, `4*H*C*r <= 1`, exact right inverses with norm at most `H`, the displayed
   quadratic remainder bound, `H*norm(f p 0) <= r/2`, continuity in the parameter of
   `f p b` for each fixed ball point, and continuity of the linearization and inverse.
3. `norm_sub_zero_le_residual`: the same right-inverse, norm, smallness, and
   quadratic bounds, two points in the closed ball and inverse range, and zero
   residual at the second point. Completeness and parameter continuity are not used.
4. `exists_neck_slice_homeomorph`: complete source and target; `B,C >= 0`,
   `r,delta > 0`, `8*B*C*r <= 1`; eventual bound `norm(S R) <= B`; norm of
   `D R * S R - id` tending to zero; the displayed eventual quadratic estimate;
   eventual defect bound `norm(f R 0) <= A*exp(-(delta*R))`; parameter continuity
   of `f R x` for each ball point and of `D,S`. Neither continuity of a chosen
   correction nor existence/continuity of exact inverses is an input.
5. `recoveredModuliHomeomorph`: the analytic homeomorphism and agreement of its
   first coordinate with the parameter; continuity of `repr` on parameter x ball;
   continuity of `read` on the prescribed target `U`; representation of every
   small slice zero lies in `U`; reading any represented small slice zero gives
   its parameter; every `z` in `U` has `read z` in the parameter set and a small
   slice zero at that parameter representing `z`. For the requested application,
   `U` must independently be a Gromov neighbourhood in the actual topology.
   These are the existing U2 recovery/gauge obligations, not a proved inverse map.
   `recoveredModuliHomeomorph_apply` has exactly the same inputs.
6. Native constant-component declarations: the displayed smooth strip data, an
   actual intersection point, and identically zero Hamiltonian. Stationary
   classification assumes `not Nonstationary`; the zero-energy theorem derives
   it from the existing positivity theorem. They assume no Fredholm, regularity,
   or evaluation theorem. The fibre equivalence needs no finiteness assumption;
   its cardinal/sum results assume finiteness of both actual evaluation fibres.
7. The potential adapter additionally takes two `BackgroundBrane` lifts of the
   same `chi`, their actual evaluation weights, and a coefficient field, as
   required by the existing `Floer.discPotential`. The arbitrary-coefficient
   weighted theorem only requires `AddCommMonoid`. The chosen Maslov maps and
   disc structure are data; their geometric meaning is not inferred from a label.

## Precise remaining obstructions and planning sizes

The following are the existing blueprint U1--U4 budgets, with overlap. They are
not additive new cards; no numerical reduction in the root budget is claimed.

* U1, 2--5k lines: geometric weighted bundle charts, actual pregluing/splice
  estimates and native equation/energy realization for arbitrary regular strip pairs.
* U3, 6--14k lines: polygon domain plumbing and bundle-coordinate assembly with
  coherent domain-dependent J and supported K.
* U2, 3--8k lines: recover a unique neck/gauge for every nearby solution, prove
  the small weighted-norm bounds, and prove continuity/coverage in the actual
  Gromov topology.
* U4, 3--6k lines: boundary-node plumbing, uniform inverse and nonlinear estimates
  for a constant strip plus a pointed Maslov-two disc, native smoothing, unique
  recovery, and multiplicity one.

`StripGluing.eventually_exists_nativeStrip_of_capping` still requires
geometric coefficient families, capping realization, chart-image containment,
a native compactified-square reading, and a weighted longitudinal energy reading.
Those have not been constructed for an arbitrary broken pair. Its single target
chart hypothesis is not guaranteed for an arbitrary polygon image; bundle charts
and their transitions, rather than a global target-chart assumption, are required.
`StripGluingLocal` specifies sequential neighbourhood traces but does not construct
an actual polygon/disc-bubble Gromov compactification or prove recovery.
The new node-matching result supplies the linear restriction argument; it does not
supply the boundary plumbing comparison with a smoothed operator.

Single-point disc evaluation regularity at `p` is still needed in that comparison.
No multipoint evaluation submersivity, arity-independent Maslov bound, negative-index
exclusion, or exhaustive fourteen-face boundary theorem is asserted. The boundary
identification and compact-one-manifold parity proof are also needed before deriving
the square of the differential. A nodal coefficient calculation alone is insufficient.

## Verification

Each implementation module was checked separately with
`LEAN_NUM_THREADS=2 lake env lean -M4096 JainFirst/Native/<module>.lean`, and built
separately with `LEAN_NUM_THREADS=2 lake build JainFirst.Native.<module>`.
The audit command is
`LEAN_NUM_THREADS=2 lake env lean -M4096 JainFirst/Native/GluingAudit.lean`.
The full output is saved to `.lake/scratch_gp4/GluingAudit.txt`.
-/

public noncomputable section

set_option pp.universes false

-- GluingNodalMatching

#check @JainFirst.Native.Gluing.surjective_equation_evaluation_iff
#print axioms JainFirst.Native.Gluing.surjective_equation_evaluation_iff

#check @JainFirst.Native.Gluing.surjective_fixedEvaluation
#print axioms JainFirst.Native.Gluing.surjective_fixedEvaluation

#check @JainFirst.Native.Gluing.fixedEvaluation_regular
#print axioms JainFirst.Native.Gluing.fixedEvaluation_regular

#check @JainFirst.Native.Gluing.fixedEvaluation_bijective
#print axioms JainFirst.Native.Gluing.fixedEvaluation_bijective

#check @JainFirst.Native.Gluing.nodeDifference
#print axioms JainFirst.Native.Gluing.nodeDifference

#check @JainFirst.Native.Gluing.surjective_nodeDifference_on_kernel
#print axioms JainFirst.Native.Gluing.surjective_nodeDifference_on_kernel

#check @JainFirst.Native.Gluing.nodalPair_regular
#print axioms JainFirst.Native.Gluing.nodalPair_regular

-- GluingCorrectionGraph

#check @JainFirst.Native.Gluing.SliceZeros
#print axioms JainFirst.Native.Gluing.SliceZeros

#check @JainFirst.Native.Gluing.sliceZeroHomeomorph
#print axioms JainFirst.Native.Gluing.sliceZeroHomeomorph

#check @JainFirst.Native.Gluing.exists_sliceZeroHomeomorph
#print axioms JainFirst.Native.Gluing.exists_sliceZeroHomeomorph

#check @JainFirst.Native.Gluing.norm_sub_zero_le_residual
#print axioms JainFirst.Native.Gluing.norm_sub_zero_le_residual

#check @JainFirst.Native.Gluing.exists_neck_slice_homeomorph
#print axioms JainFirst.Native.Gluing.exists_neck_slice_homeomorph

-- GluingRecovery

#check @JainFirst.Native.Gluing.recoveredModuliHomeomorph
#print axioms JainFirst.Native.Gluing.recoveredModuliHomeomorph

#check @JainFirst.Native.Gluing.recoveredModuliHomeomorph_apply
#print axioms JainFirst.Native.Gluing.recoveredModuliHomeomorph_apply

-- GluingConstantStrip

#check @JainFirst.Native.Gluing.constantChord
#print axioms JainFirst.Native.Gluing.constantChord

#check @JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian
#print axioms JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian

#check @JainFirst.Native.Gluing.constantStrip
#print axioms JainFirst.Native.Gluing.constantStrip

#check @JainFirst.Native.Gluing.constantStrip_energy
#print axioms JainFirst.Native.Gluing.constantStrip_energy

#check @JainFirst.Native.Gluing.constantStrip_not_nonstationary
#print axioms JainFirst.Native.Gluing.constantStrip_not_nonstationary

#check @JainFirst.Native.Gluing.stationary_strip_map
#print axioms JainFirst.Native.Gluing.stationary_strip_map

#check @JainFirst.Native.Gluing.stationary_strip_endpoints
#print axioms JainFirst.Native.Gluing.stationary_strip_endpoints

#check @JainFirst.Native.Gluing.stationary_strip_unique
#print axioms JainFirst.Native.Gluing.stationary_strip_unique

#check @JainFirst.Native.Gluing.zeroEnergy_strip_unique
#print axioms JainFirst.Native.Gluing.zeroEnergy_strip_unique

#check @JainFirst.Native.Gluing.StationaryAt
#print axioms JainFirst.Native.Gluing.StationaryAt

#check @JainFirst.Native.Gluing.stationaryDecorationEquiv
#print axioms JainFirst.Native.Gluing.stationaryDecorationEquiv

#check @JainFirst.Native.Gluing.ConstantStripDiscFiber
#print axioms JainFirst.Native.Gluing.ConstantStripDiscFiber

#check @JainFirst.Native.Gluing.constantStripDiscFiberEquiv
#print axioms JainFirst.Native.Gluing.constantStripDiscFiberEquiv

#check @JainFirst.Native.Gluing.card_constantStripDiscFiber
#print axioms JainFirst.Native.Gluing.card_constantStripDiscFiber

#check @JainFirst.Native.Gluing.weighted_constantStripDiscFiber
#print axioms JainFirst.Native.Gluing.weighted_constantStripDiscFiber

#check @JainFirst.Native.Gluing.constantStripDiscWeight
#print axioms JainFirst.Native.Gluing.constantStripDiscWeight

#check @JainFirst.Native.Gluing.constantStripBubblePotential
#print axioms JainFirst.Native.Gluing.constantStripBubblePotential

#check @JainFirst.Native.Gluing.constantStripBubblePotential_eq_sum
#print axioms JainFirst.Native.Gluing.constantStripBubblePotential_eq_sum

