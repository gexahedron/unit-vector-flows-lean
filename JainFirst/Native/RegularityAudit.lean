module

public import JainFirst.Native.RegularityStrips
public import JainFirst.Native.RegularityStripLp
public import JainFirst.Native.RegularityPolygons
public import JainFirst.Native.RegularityGhosts
public import JainFirst.Native.RegularityDomainDirections
public import JainFirst.PolygonFredholmCapping

/-!
# CP2 statement, hypothesis and dependency audit

The geometric CP2 target remains OPEN. The results below prove its countable all-index
Banach-chart implication, strip and polygon universal-surjectivity implications, a concrete
strip cokernel representation, and local relative Hamiltonian and ghost statements. They
do not construct one global Seidel-consistent perturbation family or its nonlinear atlas.
The exact signatures, including every typeclass and every hypothesis, are printed below.

## Exact conclusions of the two conditional main declarations

`strips_allIndices` and `polygons_allIndices` prove, for their displayed `f`, `U` (respectively
`Q`), integer `dimension` and common parameter space `P`, that the following set is dense
and belongs to `residual P`:

`{a | (forall j, IsRegularParameterOn (f j) (U j) 0 a) and
  forall j, dimension j < 0 -> IsEmpty {x // (x,a) in U j and f j (x,a) = 0}}`.

There is no bound on `dimension`, and the smoothness order may vary with the problem.
`allIndices_of_universal` allows heterogeneous equation spaces and arbitrary levels as well.
`negative_fibre_empty` uses the actual state derivative, including a genuine slice if an
automorphism dimension has been removed. It does not subtract a nominal gauge dimension.

## Remaining geometric application hypotheses, within existing budgets

* CP1 / native analytic realization: identify the actual weighted state derivative as
  Fredholm with the integer virtual dimension, including domain and slice parameters.
  These are exactly `hFred` and `hindex`. The available conditional bridge is named
  `JainFirst.PolygonFredholm.CappingData.isFredholm_index`; its exact signature is printed.
  At this audit, the new CP1 source files prove weighted strip excision and compact
  commutators, not a complete geometric polygon Fredholm theorem. No new name is invented
  for that missing theorem. The blueprint's remaining CP1 estimate is 6--14k lines.
* R2 / native analytic realization: construct countably many nonlinear charts covering
  ALL solutions and relative classes, with their actual equations `f`, designated loci,
  smoothness `hcont`, coefficient and map identities, state tests, and strip end limits.
  For strips, `hrep` is proved for the concrete GLU2 operator by
  `completed_strip_cokernel`; identifying that operator with each native chart remains
  necessary. Stationary zero-Hamiltonian strips still require `hstationary` (onto state
  derivative at each stationary solution), rather than a J-variation at a constant map.
* R3 / simultaneous data and M2 / node perturbations: construct a common separable Banach
  perturbation chart of admissible smooth `(K,J)` with the prescribed boundary J, compact
  interior K support, zero end Hamiltonians, Seidel consistency over domain moduli,
  and compatibility with forgetting auxiliary boundary nodes.
  Prove `happrox` in this SAME constrained parameter space. For strips this realizes
  compatible time-dependent J tests; for polygons it realizes interior Hamiltonian tests.
  `exists_domain_supported_hamiltonian` proves local smooth relative directions but not
  their simultaneous Banach realization or the base coherent extension. Residuality in
  `P` must also be identified with the chosen topology on geometric perturbation data;
  merely taking the image of a residual set under a dense map would not suffice.
* R3 / ghost choice: realize the corrected nonzero `(0,1)` residual simultaneously over
  the domain family at every candidate constant polygon. The local ghost obstruction and
  supported removal are proved here. A collection of pointwise choices does not establish
  a smooth consistent family over the uncountable domain-moduli parameter space.
* R2--R3 coverage: use actual chart coverage for every geometric solution, as in
  `surjective_of_chart_coverage` and `empty_of_chart_coverage`. A selected collection of
  rigid representatives is insufficient. All corner types, all classes and all negative
  dimensions must occur in this coverage; no further lower-index cutoff is permitted.

For the CP2-owned work after CP1, retain the blueprint's 6--15k remaining-line range;
the checked assembly alone does not justify lowering it. Indicative overlapping pieces
are 3--7k for the constrained smooth Banach family and its direction realization, 3--6k
for nonlinear atlas/coverage/derivative comparisons, 0.5--1.5k for stationary strip
realization, and 0.8--2k for the coherent ghost choice. Domain compactification itself is
the separately budgeted M1 work (5--12k). These estimates are not additive.

The geometric statements are independent of Morse and pearl data and so survive a switch
to a pure polygon model. Local analytic and variation lemmas use no compactness or
monotonicity: they specialize to the requested compact symplectic sphere products and
to general compact monotone targets. No root adapter, registry or existing source was
modified. `prove2me/blueprint_cuts_check.md` appeared during the work and was then read;
its pure-polygon cut retains all-negative regularity and node-forgetful compatibility.
-/

public noncomputable section

#check @JainFirst.Native.Regularity.negative_fibre_empty
#check @JainFirst.Native.Regularity.allIndices_of_universal
#check @JainFirst.Native.Regularity.allIndices_of_annihilators
#check @JainFirst.Native.Regularity.surjective_of_chart_coverage
#check @JainFirst.Native.Regularity.empty_of_chart_coverage
#check @JainFirst.Native.Regularity.timeVariation_boundary_zero
#check @JainFirst.Native.Regularity.stripUniversal_of_timeDependentJ
#check @JainFirst.Native.Regularity.strips_allIndices
#check @JainFirst.Native.Regularity.completed_strip_cokernel
#check @JainFirst.Native.Regularity.polygons_allIndices
#check @JainFirst.Native.Regularity.constant_polygon_residual
#check @JainFirst.Native.Regularity.constant_polygon_residual_ne_zero_iff
#check @JainFirst.Native.Regularity.no_constant_polygon_on_interior
#check @JainFirst.Native.Regularity.remove_constant_polygon_locally
#check @JainFirst.Native.Regularity.exists_domain_supported_hamiltonian
#check @JainFirst.Native.Regularity.domain_hamiltonian_slice_smooth
#check @JainFirst.Native.Regularity.domain_variation_frozen
#check @JainFirst.PolygonFredholm.CappingData.isFredholm_index

#print axioms JainFirst.Native.Regularity.negative_fibre_empty
#print axioms JainFirst.Native.Regularity.allIndices_of_universal
#print axioms JainFirst.Native.Regularity.allIndices_of_annihilators
#print axioms JainFirst.Native.Regularity.surjective_of_chart_coverage
#print axioms JainFirst.Native.Regularity.empty_of_chart_coverage
#print axioms JainFirst.Native.Regularity.timeVariation_boundary_zero
#print axioms JainFirst.Native.Regularity.stripUniversal_of_timeDependentJ
#print axioms JainFirst.Native.Regularity.strips_allIndices
#print axioms JainFirst.Native.Regularity.completed_strip_cokernel
#print axioms JainFirst.Native.Regularity.polygons_allIndices
#print axioms JainFirst.Native.Regularity.constant_polygon_residual
#print axioms JainFirst.Native.Regularity.constant_polygon_residual_ne_zero_iff
#print axioms JainFirst.Native.Regularity.no_constant_polygon_on_interior
#print axioms JainFirst.Native.Regularity.remove_constant_polygon_locally
#print axioms JainFirst.Native.Regularity.exists_domain_supported_hamiltonian
#print axioms JainFirst.Native.Regularity.domain_hamiltonian_slice_smooth
#print axioms JainFirst.Native.Regularity.domain_variation_frozen
#print axioms JainFirst.PolygonFredholm.CappingData.isFredholm_index
