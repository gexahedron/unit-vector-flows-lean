module

public import JainFirst.Native.CompactnessCurvature
public import JainFirst.Native.CompactnessEnds
public import JainFirst.Native.CompactnessNecks

/-!
# Compactness critical-path audit: partial result

The requested stable polygon compactness theorem is NOT proved. In particular this file
introduces no predicate or structure that packages stable extraction, class conservation,
or boundary exhaustiveness as an allegedly constructed object. The exact proved signatures
and axiom dependencies are printed below. All new declarations are model independent.

## Target

Fix an arity, compact Lagrangian labels with transverse corners, corner generators and
coherent polygon data in a compact symplectic manifold. End Hamiltonians vanish; K has
compact support away from the ends and boundary; J equals J₀ at the boundary. For every
energy-bounded sequence of solutions of Fredholm index at most two, construct an increasing
subsequence and a finite stable building, including all constant stabilizing components.
Its nonconstant components are polygons broken at corners, boundary J₀ discs and interior
spheres for the structure frozen at their attachment parameters. Require smooth convergence
off nodes, matching node values, no neck energy, eventual equality of the integral labelled
class with the sum of component classes, and convergence of total energy to the sum of
component energies. The signed curvature integral converges to the sum on perturbed
components; every bubble has zero curvature contribution. Monotonicity must use the actual
integer Fredholm index, not only its parity or a freely assigned integer.

For one-dimensional regular moduli, prove that every actual end has one of the retained
ledger descriptions below, with the asserted exclusions and stabilizations. This requires
the existing all-negative-index regularity and coherent perturbation cards to be discharged.
An index inequality by itself does not establish a geometric boundary identification.

## Proved here

* `CompactnessEnergy`: literal polygon energy equals symplectic area minus signed curvature;
  area and curvature are integrable; geometric energy is nonnegative. No compactness,
  monotonicity, Morse data or class normalization is assumed for these calculations.
* `CompactnessEnds`: compact interior support and smoothness imply zero Hamiltonian
  coefficients on the unpunctured boundary and uniformly on every strip-like tail.
  The actual perturbed derivative is consequently unperturbed on these tails.
* `CompactnessCurvature`: compact targets give a map-independent curvature bound on each
  fixed marked domain. Signed and absolute curvature converge under almost everywhere
  convergence, also under convergence off any countable set. Shrinking regions carry no
  curvature. A bound on actual area implies a bound on polygon energy with a derived
  curvature allowance. The target need not be monotone for these statements.
* `CompactnessNecks`: transverse linear boundary conditions bound cut values by cut speeds.
  Within-rectangle Stokes gives a neck-area bound independent of length. Vanishing cut
  speeds imply zero limiting area, also after transport through a symplectic chart.

## Every geometric or convergence premise still needed to apply these results

For energy identities: the literal `PolygonData`, nondegeneracy of its form, and
`InteriorSupport D`, namely one compact set C inside the open unit disc outside which
both Hamiltonian coefficients vanish for every target point. Smoothness and integrable
energy are fields of the actual `Polygon`, not additional compactness assumptions.

For curvature bounds and convergence: compactness of M and the same support condition.
The convergence theorems assume continuous source maps and almost everywhere convergence,
or pointwise convergence off the displayed countable set. Obtaining those limits from
solutions is separate. The small-set theorem assumes only containment in the open disc
and convergence of the regions' real volumes to zero. The energy-bound theorem still
needs an upper bound on the actual area integral for the polygon under consideration.
It does not prove the native area/class or full Fredholm-index comparison.

For coordinate necks: fixed disjoint isotropic boundary subspaces, C² regularity within
the closed rectangles, the two boundary conditions, nonnegative cut-speed bounds qₙ,
and qₙ tending to zero. The speed bounds concern only the two endpoint slices. For the
manifold version additionally supply a single smooth partial diffeomorphism preserving
the symplectic form and both boundary labels, and confinement of every whole neck in
its source. The original maps are C² on the closed strip. Construction of this chart
confinement and of the cut-speed estimates from an extracted sequence is not proved.

These are local geometric hypotheses and the already-budgeted convergence/neck obligations.
No new root assumptions or root adapter files have been introduced.

## Pure polygon ledger: retained obligations, not a proved exhaustive boundary theorem

The numbering is that of the fourteen rows in `prove2me/progress_v6_root.md`.

1. Distinguished-end breaking: identify the actual two compositions at both ends.
2. Other transverse-corner breaking: identify every source differential insertion.
3. Two mixed polygons: identify all nested module compositions, with stable ghosts.
4. A mixed and a source polygon: identify every source-operation insertion.
10. Unmarked boundary disc with stable residual main domain: forget the node in ALL
    perturbation data. For Maslov μ ≥ 2 the residual dimension 1 - μ is negative;
    excluding the face requires the actual all-negative regularity theorem.
12. A Maslov-two disc on a constant strip: identify the stabilized strip and matching
    evaluation fibre. The scalar count and unique collar require bubble gluing.
13. Higher-Maslov boundary discs: their formal boundary codimension is still one.
    Stable-main and unstable residual cases both need their own exclusions. Regularity
    only in dimension -1 is insufficient. Use arity-dependent Maslov budgets.
14. Interior spheres: the formal codimension is two. Actual exclusion in dimension one
    still requires the sphere, ghost and residual-component dimension analysis.

Rows 5, 6, 7, 8, 9 and 11 involve flow edges, flow markings or two-pointed pearls and
are absent from the pure polygon task. Constant polygon ghosts and stabilization remain.
The later `blueprint_cuts_check.md` says eight rows disappear, but also counts sigma-zero
and marked-strip obligations which are not rows of this literal fourteen-row table.
Here row 13 is retained explicitly as the higher-Maslov exclusion obligation, even when
it is incorporated into the all-Maslov stable-main argument in the pure polygon model.
The identities already proved in `Floer/V6/IndexBounds.lean` are only integer dimension
calculations; this audit does not promote them to geometric face identifications.

## Remaining obstructions and planning estimates

These ranges estimate NEW Lean after the existing integrated libraries; they overlap.
They are not a claim that any root hypothesis has been closed by these local results.

* Actual polygon concentration and boundary/interior rescaling with interior-supported K,
  in varying marked domains and end charts: approximately 2--5k lines. The integrated
  `StripBubble4Native` and `StripBubble4Blowup` still require globally zero strip H.
* A common subsequence, separated bubble tree, maximal ordered levels and the implication
  from terminal mass removal to smooth components plus thin necks: approximately 3--7k.
  `StripBubble4Stopping` proves termination relative to a mass-removal relation only;
  `StripLevels` explicitly leaves maximal geometric level extraction open.
* Whole-neck confinement/cut construction, labelled geometric prisms to the extracted
  limit, and actual area/class normalization: approximately 2--5k. `StripPrism` supplies
  finite subdivisions and conservation from displayed prisms, not the required prisms.
* Stable domain charts, coherence under stabilization and the eight retained geometric
  ledger rows: approximately 5--12k, shared with the domain and regularity lanes. The
  project blueprint budgets C4 at 6--14k and the full treed C6 at 12--30k; dropping flow
  faces does not resolve stable ghosts, node forgetting or higher-Maslov exclusions.
* Actual affine area/full-integer-Fredholm comparison and uniform curvature allowances
  over degenerating normalized families: approximately 1--3k, shared with the index lane.
  Parity comparisons in `FredholmGrading` do not supply this comparison.

The gluing-surjectivity and constant-strip bubble-collar obligations remain on the next
critical-path card; neither forward gluing nor the area estimates here close them.
The cuts check was read when it became available during this task; its proposed pure
polygon and rotation-gauge models need no changes to the statements proved here.
No existing source, registry, dependency, toolchain, or planning file was modified.
-/

#check JainFirst.NativeCompactness.InteriorSupport
#check JainFirst.NativeCompactness.areaDensity
#check JainFirst.NativeCompactness.curvature

#check JainFirst.NativeCompactness.energyDensity_eq_area_add_exterior_sub_curvature
#check JainFirst.NativeCompactness.energy_and_curvature_integrable
#check JainFirst.NativeCompactness.polygon_energy_identity
#check JainFirst.NativeCompactness.polygon_energyDensity_nonneg
#check JainFirst.NativeCompactness.polygon_energy_nonneg
#check JainFirst.NativeCompactness.hamiltonian_zero_off_support
#check JainFirst.NativeCompactness.hamiltonian_zero_on_boundary
#check JainFirst.NativeCompactness.hamiltonian_eventually_zero_on_end
#check JainFirst.NativeCompactness.derivative_eventually_unperturbed_on_end
#check JainFirst.NativeCompactness.exists_continuous_curvature_extension
#check JainFirst.NativeCompactness.exists_curvature_bound
#check JainFirst.NativeCompactness.curvature_integrable
#check JainFirst.NativeCompactness.curvature_integrals_tendsto
#check JainFirst.NativeCompactness.curvature_integrals_tendsto_off_countable
#check JainFirst.NativeCompactness.curvature_small_sets
#check JainFirst.NativeCompactness.exists_curvature_cost_bound
#check JainFirst.NativeCompactness.exists_energy_bound_of_area_bound
#check JainFirst.NativeCompactness.exists_transverse_path_value_bound
#check JainFirst.NativeCompactness.exists_transverse_neck_area_bound
#check JainFirst.NativeCompactness.tendsto_transverse_neck_area_zero
#check JainFirst.NativeCompactness.tendsto_geometric_transverse_neck_area_zero

#print axioms JainFirst.NativeCompactness.energyDensity_eq_area_add_exterior_sub_curvature
#print axioms JainFirst.NativeCompactness.energy_and_curvature_integrable
#print axioms JainFirst.NativeCompactness.polygon_energy_identity
#print axioms JainFirst.NativeCompactness.polygon_energyDensity_nonneg
#print axioms JainFirst.NativeCompactness.polygon_energy_nonneg
#print axioms JainFirst.NativeCompactness.hamiltonian_zero_off_support
#print axioms JainFirst.NativeCompactness.hamiltonian_zero_on_boundary
#print axioms JainFirst.NativeCompactness.hamiltonian_eventually_zero_on_end
#print axioms JainFirst.NativeCompactness.derivative_eventually_unperturbed_on_end
#print axioms JainFirst.NativeCompactness.exists_continuous_curvature_extension
#print axioms JainFirst.NativeCompactness.exists_curvature_bound
#print axioms JainFirst.NativeCompactness.curvature_integrable
#print axioms JainFirst.NativeCompactness.curvature_integrals_tendsto
#print axioms JainFirst.NativeCompactness.curvature_integrals_tendsto_off_countable
#print axioms JainFirst.NativeCompactness.curvature_small_sets
#print axioms JainFirst.NativeCompactness.exists_curvature_cost_bound
#print axioms JainFirst.NativeCompactness.exists_energy_bound_of_area_bound
#print axioms JainFirst.NativeCompactness.exists_transverse_path_value_bound
#print axioms JainFirst.NativeCompactness.exists_transverse_neck_area_bound
#print axioms JainFirst.NativeCompactness.tendsto_transverse_neck_area_zero
#print axioms JainFirst.NativeCompactness.tendsto_geometric_transverse_neck_area_zero
