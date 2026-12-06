# Comparison families at the selected cylindrical member

## Mathematical contribution

Action: `cylindrical-test-curves--selected-comparison-endpoints`.

The earlier `CylindricalContinuationFamily` construction is over the split
seed `actualSharedData`. The actual counts instead retain
`A = retainedData hQ W p s b`, including the chosen end-family parameter `p`
and the chosen cylindrical parameter `b`. A Cayley perturbation in the
central region need not preserve global planar splitting. Replacing `A`
by its seed, or assuming that it is globally split, does not construct the
comparison required by the counts.

The new theorem `NativeCylindricalSelectedComparison.exists_retained_families`
constructs both directions at this literal `A`, for every supplied `p`, `b`
and stage `s`. Thus it also applies to the parameters selected by cylindrical
regularity, without selecting them again. The original height, end family,
lower and upper branes and complete chord paths remain fixed. The construction
does not depend on a Fredholm weight and therefore leaves any retained weight
unchanged.

## Construction and geometric control

`Family` contains an actual `AdmissibleContinuationFamily` over
`ContinuationData.ofStripData A`, with both full endpoint equations equal
to `A`. It retains the entire complex structure of `A`. The auxiliary
Hamiltonian is supported in the interior source core and a fixed compact
target region. The existing generic construction supplies a smooth linear
Hilbert family, exact collars, affine residual directions and density of
localized Hamiltonian directions.

The moving clock and lower graph have exactly the formulas of the original
comparison: the forward clock is the smooth transition from zero to one,
the reverse clock is its complement, and the graph is the affine
interpolation of the two test profiles. Joint smoothness and the exact
`cylindricalTestComplexShear` identity are proved. The moving lower support
has the original outgoing and incoming collars and is the support of the
corresponding smooth Lagrangian graph brane on every slice. The upper brane
is unchanged.

Write `WB = bufferedWindow W`, as required by the already retained family.
The zero-Hamiltonian tight rectangle is
`window (WB.C + 2) WB.H`. The auxiliary Hamiltonian target and the comparison
confinement rectangle use one further margin,
`window (WB.C + 3) (WB.H + 1)`. In terms of the raw input `W`, the latter is
`window (W.C + 4) (W.H + 2)`. Both rectangles are fixed before the end and
cylindrical parameters, and no test curve is changed by this enlargement.

The geometric proof uses only the supplied member's exterior planar
splitting. Outside the larger rectangle the auxiliary Hamiltonian vector
field vanishes, so the existing planar barrier confines every comparison
solution. The bounds apply to every original full end-chord pair and the
whole compactified map.

For the free-region visit, suppose that a solution avoids the open target
region throughout the source core. Inside the source core its image then
lies in the closure of the complement of the compact Hamiltonian support;
outside that core the Hamiltonian perturbation vanishes by source support.
The auxiliary Hamiltonian vector field consequently vanishes along the
whole map. The projection is holomorphic wherever it lies outside the tight
rectangle, which is exactly the hypothesis of `compactified_mem_window`.
Tight confinement puts the source midpoint strictly inside the open target
region, a contradiction. This argument makes no assertion of holomorphic
projection in the central nonsplit region.

## Original structures and curvature

The retained application proves full-dart lower-structure readback and the
original final-frame complex-structure readback on each open end
neighbourhood and its distinguished fibre. These are the structures of the
same `Q.data p` and the same retained height. They are transported through
the original assembly derivative, rather than replaced by equal boundary
slices of another datum.

The full endpoint **equations** are fixed on the longitudinal collars.
Inside the source core the auxiliary Hamiltonian may be nonzero, including
at a point of an end fibre. The end-neighbourhood assertions inside that
core preserve the complex structure; they do not falsely identify the
entire perturbed equation with the zero-Hamiltonian endpoint equation.

`retained_family_curvature_bound` supplies nonnegative constants `B₀, B₁`
before every auxiliary parameter `c`, full chord pair and native solution,
with absolute curvature integral at most `B₀ + B₁ * ‖c‖`. The proof uses the
constructed compact window and its proved confinement, not an additional
assumed confined carrier. `retained_family_curvature_bound_on_ball` gives
one nonnegative allowance for all parameters in any fixed bounded ball.

## Manuscript and blueprint corrections

The action's old phrase “unchanged planar split” must distinguish the
exterior split from an unjustified global splitting condition. The new
contract retains the entire selected complex structure and states its
exterior projection property explicitly. The printed rectangle must also
record the actual buffered profiles and the additional continuation margin.
Neither correction changes the selected witnesses or the action's input
arrows.

The paragraph following `eq:planar-collar-area` now separates the geometric
area bound from the energy bound. Energy equals area for the unperturbed
zero-Hamiltonian comparison. The scalar-Hamiltonian convention must be
translated explicitly: TauCeti's `SmoothTwoForm.hamiltonianVectorField`
satisfies `i_X omega = dH`, whereas the manuscript fixes
`i_X omega = -dH`. The same vector field and native equation therefore use
`H_Lean = -H_paper`. With zero endpoint Hamiltonians, `ContinuationEnergy`
and `ContinuationEnds` give `E = Area - integral(partial_s H_Lean)`, while
the manuscript identity is `E = Area + integral(partial_s H_paper)`.
The absolute curvature integral is invariant under this sign translation,
so the proved bounded-ball curvature allowance is added to the geometric
area bound in either convention. The paragraph explicitly retains the
requirement of one
uniform total curvature allowance for the separating-transition homotopy;
a collection of estimates for individual finite neck lengths is insufficient.

## Verification and boundary

All six new modules passed Lean 4.36.0 with warnings treated as errors.
The exhaustive audit checked 148 actual-origin declarations across the five
implementation modules, including 66 private declarations. It requires
41 exported heads with exact owners and declaration kinds: 30 theorems,
10 definitions and the `Family` inductive. The recursive axiom inventory
contains only `propext`, `Classical.choice` and `Quot.sound`.

The exact acceptance state, source and imported-artifact fingerprints,
strict compiler results and exhaustive axiom inventory are recorded in
`selected-cylindrical-comparisons.json`. The separate referee report reviews
the original-member contract and the manuscript correction. The audit
enumerates actual-origin declarations, including private and generated
declarations, and enforces the standard three recursive axioms.

Each accepted new-root receipt binds its source, configuration, compiler,
direct-import sources and artifact parts before and after compilation,
together with the successful compiler log and resulting artifacts. Prior
successful checks are reconciled against the final inputs; an unchanged
success is not presented as an additional fresh compilation. Reused
dependency artifacts and locally rebuilt inherited modules have their
separate provenance records. The current runtime-library snapshot does not
retroactively assert producer-time library checks, and the 19 early local
dependency receipts retain their disclosed weaker import-binding boundary.
This is targeted verification of the new construction against reconciled
dependencies, not a clean rebuild of the entire project.

This contribution constructs the admissible comparison data. It does not
construct a regular comparison parameter, its Fredholm charts, the
geometric area limit, the uniform long-neck comparison homotopy,
compactifications, collars, the comparison chain maps or their homotopy
identity. Those existing analytic and geometric actions retain their
separate obligations and statuses.
