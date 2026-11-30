# Remaining formalization plan

Snapshot: 30 November 2026. **The unconditional Lean proof of
`JainFirst.JainFirstConjecture` remains open.** This is the single published plan
for the remaining work, consolidated from this plan and the corrected
manuscript/literature route. The former plans and build journals are local history.

The [current manuscript](paper/v1_main/s2_flows_bridgeless_graphs.pdf) contains the
mathematical argument. The [frozen blueprint](blueprint/index.html) records 289
milestones and 562 dependencies, with per-node mathematical references and exact
reading locations. A formalized node records its stated scope; it does not certify
that all consumers are constructed or that the current aggregate build passes.

## Target and fixed construction

The target is [JainFirstConjecture](JainFirst/Graph.lean): every finite bridgeless
multigraph admits a real unit-vector flow in dimension three. Preserve its
quantifiers and the reductions for loops, parallel edges, empty graphs and
disconnected graphs.

Follow the manuscript and the cited literature through the full ordinary-pearl
and counted-PSS route. Each accepted count, map and family needs a realization
theorem for its designated moduli space. Prove regularity for the data actually
used. A smaller conditional endpoint is useful wiring, but does not discharge
construction obligations that it happens not to consume.

Keep one selected geometry `D`, its literal source and universal-torus pullbacks
`S` and `T`, their finite generator bases, original characters, arbitrary relative
lifts and the resulting category `C` together. All local comparisons must land in
`C.homComplex .vertex .vertex` and `C.homComplex .edge .edge` for that same `C`.
Independent regular ordinary pearl data are allowed; counted comparison maps
connect them to the chosen global Floer data.

The corrected interface now exists in
[Native/Witness.lean](JainFirst/Unconditional/Final/Native/Witness.lean) as
`FinalNativeOrdinaryPearlWitnessConstruction`, with its implication to the graph
target in [Native/Adapter.lean](JainFirst/Unconditional/Final/Native/Adapter.lean).
[NativeAnalysis.lean](JainFirst/Unconditional/Final/Native/NativeAnalysis.lean)
defines its native-chart, integer-index and regularity obligations. These
interfaces and conditional implications do not construct their witnesses.

Retain the selected torus pairs with their proved strip regularity and the
relative-generic global self-pairs as destinations of continuation from regular
split data. Retain arbitrary lifts, normalized integral classes, the original
character and cap-unit conventions. Do not replace the completed universal-torus
algebra isomorphism by a one-sided retraction, ordinary pearl theory by an
uncompared adapted datum, or Smith's fixed special model by a chosen existential
map. Repaired native sliced charts replace the defective old `Realizes` predicate.

## Completed scope to retain

The specific pearl-data mismatch is repaired in the mathematical argument through
independent ordinary data and class-refined PSS. The normalized signed output
class and selected unary class/count/cap comparison have scoped Lean proofs.
General PSS and compactification formalization remain separate open obligations.

| Component | Retained scope | Remaining boundary |
| --- | --- | --- |
| Graph geometry and algebra | Cubic reduction, compatible weights, branes, relative topology, area/Maslov calculations, explicit discs, Koszul/completion algebra, periodic Künneth and the matrix-factorization endgame | Construct the geometric inputs consumed by the conditional reductions. |
| Domains and selected strips | All-tree harmonic atlas, coherent coefficients, selected graph strip regularity/parity, and torus strip regularity | Polygon index, regularity, compactification and the other operation families remain. |
| Signed classes and unary comparison | Normalized output classes, actual unary quotient/class correspondence, capped differential entries and diagonal cap gauge | Existing finiteness, count parity and weighted-boundary hypotheses remain explicit. |
| Ordinary local preparation | Ordinary parameter neighborhood, independent nearby Morse triple, first-incidence calculations, classical square/cube counts and low-binary algebra | Construct the regular finite geometric families and their boundary identities. |
| Split products and mixed PSS preparation | Isolated-strip and capped tensor identities under factor hypotheses; elementary cap-plus-ray carriers | Regular factors, complete carriers, finite counts, continuation and homotopies remain. |
| Polygon/gluing preparation | Weighted spaces, transports, body parametrices, pregluing and local estimates | Full recovery, capping/index, nonlinear correction and exhaustive collars remain. |

## Gate 0. Reconcile and complete current-source verification

Past receipts cover different, overlapping snapshots. They are not a fresh full
verification of this publication. Keep the toolchain and dependency pins in
[lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and
[lake-manifest.json](lake-manifest.json): Lean/Mathlib 4.36.0 and the pinned Tau Ceti
revision.

1. Record source, dependency and public-aggregate hashes; identify stale consumers
   and accepted modules outside the public aggregate.
2. Build a dependency-ordered integration set containing all intended public
   targets and accepted leaves. Every accepted leaf must be publicly imported or
   explicitly checked as a leaf target.
3. Repair compilation failures without changing mathematical claims. Check the
   affected closure and then the public aggregates with warnings treated as errors.
4. Record successful exits against the current hashes and run the relevant
   exact-type and axiom guards. A historical or running job is not a success receipt.

```sh
lake exe cache get
lake --wfail build +JainFirst +JainFirst.Audit +JainFirst.ConstructionProgressAudit
lake env lean -j 1 -M4096 -DwarningAsError=true JainFirst/PaperFaithful/FinalAudit.lean
lake env lean -j 1 -M4096 -DwarningAsError=true JainFirst/PaperFaithful/FinalOrdinaryPearlWitnessAudit.lean
```

The aggregate does not import every source file. Its successful build alone would
not certify all leaves. Keep the verification scope explicit and use one compiler
at a time for dependency-ordered leaf checks unless resources are coordinated.

**Exit condition:** current-source strict checks for all declared targets and
accepted leaves, with reproducible hashes and exact scope.

## Gate 1. Audit the corrected route contract

Use `FinalNativeOrdinaryPearlWitnessConstruction` and its existing adapter. Assign
every field to Gates 2–10, including the fields retained by the manuscript route
even when terminal wiring does not consume them. Construct the data before proving
the properties attributed to them.

The contract retains native charts, relative integer index and regularity on
`D/S/T`; all three full `GraphNativeCompactifications`; actual universal marked
counts with completed normalization, bijectivity and algebra compatibility;
the fixed source constructions in
[FinalComparison.lean](JainFirst/PaperFaithful/FinalComparison.lean) and
[FinalSpecial.lean](JainFirst/PaperFaithful/FinalSpecial.lean); and full
`Pearl.OrdinaryLocalPSSAcceptance` into the literal global self complexes.

For universal-torus normalization, use
[CO2.UniversalTorusComparison](JainFirst/PaperFaithful/CO2/GraphComparison.lean).
Smith Proposition C.7 is a cohomological algebra isomorphism. An arbitrary
chord-level linear equivalence is stronger than that statement, while a retraction
alone is weaker. Construct the quasi-isomorphic comparison, its actual incidence
equation and algebra compatibility. Derive any weaker retraction afterwards.

For units, distinguish counted cohomological units, geometric homotopy units and
algebraic strictification. Seidel Lemma 2.1 addresses strictification; it does not
supply the geometric extension consumed here. FOOO Theorem 7.3.1 gives the
homotopy-unit construction, with the conditional nature of Lemma 7.3.2 and the
forgetful-map compatibility issue in Remark 7.3.4 retained. Follow Sheridan
§2.4, §4.3 and §5.1 for the designated geometric construction.

**Exit condition:** the full field-to-gate assignment and checked adapters preserve
the selected data, all required constructions and the unchanged graph target.

For the module references below, `U/` means `JainFirst/Unconditional/`, `PF/` means
`JainFirst/PaperFaithful/`, and `P/` means `U/Polygon/`. “Retain” preserves the
proved scope of an existing result, including any remaining hypotheses.

## Gate 2. Complete analysis, integer index, and regular perturbation data.

This supplies the analytic foundations of the category and localized mirror functor in manuscript §3.2, and the regular-data assertions used in §§4–5.

The literature statements to formalize are:

- Weighted Cauchy–Riemann Fredholm theory: Seidel §8h–i, equations (8.15)–(8.18); Oh, *Symplectic Topology and Floer Homology*, Vol. II, Theorems 15.1.2–15.1.3.
- The index by capping and gluing: Seidel equation (11.9), Lemmas 11.7 and 11.11, Proposition 11.13, orientation operators (11.39), and polygon equations (12.2)–(12.3).
- Consistent ends and perturbations: Seidel Lemmas 9.2, 9.3, 9.5 and §9k.
- Exponential asymptotics needed for the native weighted spaces: Robbin–Salamon 2001, Theorems A–B.
- Disc Riemann–Roch: McDuff–Salamon, second edition, Theorem C.1.10.

Seidel’s integer-graded presentation has hypotheses unavailable on $(S^2)^N$. Formalize relative integer indices and the required mod-two grading; do not import a global $2c_1=0$ assumption.

Retain the selected pair/coefficient construction, finite generators, product boundary structures, disjoint-pair convention, strip parity, and the now-completed torus strip regularity. Retain:

- `Centre/SelectedEndModels.lean: exists_selectedCentreChart_isFredholm`;
- `Centre/SelectedCentre.lean: exists_selectedUniversalChart_centre`;
- `Capping/SelectedNativeChart.lean: exists_selectedNativeChart`;
- `Capping/CentreReplacement.lean: exists_centreDeepReplacement`;
- `Orbit/TransportUniform.lean` and `Orbit.selected_hE`;
- the selected unary orbit law;
- the existing Sard–Smale engine, universal-topology/countability results, and quasilinear estimates.

The remaining capping construction is substantial:

1. Construct actual once-punctured input and output cap domains, totally real boundary conditions, cylindrical weighted Sobolev spaces, and Fredholm operators at the selected exponent and admissible weight.
2. Construct bounded end identifications and the linear gluing/excision maps, with compact commutator errors in the actual norms.
3. Apply the disc index theorem to the genuinely glued operator and boundary loop.
4. Establish each cap’s index convention against the selected geometric chord degree.
5. Derive the polygon integer index formula, its relative-class additivity, and then parity. Include domain parameters and the strip translation quotient correctly.

The existing arity-zero disc machinery is useful, but it is not already the required once-punctured cap package. `ChordCapDiscGrading` supplies normalization checks, not one-ended Fredholm existence.

In parallel, finish recovery and nearby-solution coverage for the same `SelectedNativeChart`: inverse-tube traces, first-derivative control, weighted membership with $\delta_\star<\gamma$, parameter variation, and section smallness. Then construct the regularity and evaluation-transversality statements needed for the actual zero- and one-dimensional families, using one coherent admissible choice.

Also discharge `Extraction.EnergyAreaBound`: the bound is uniform over degenerating domains **after fixing arity and the other specified data**, not a single constant for all arities.

The Lean outputs are the realized-chart, index, and regularity predicates in `NativeInterface/V2/Analysis.lean`, their installation on `D`, `S`, `T`, the integer-index/additivity package, and the derived `CountParity` fields. The current `selected_directCountPremises_of_exact'` remains an intermediate consequence; its remaining parity/recovery inputs are not a substitute for this gate.

Set aside the strip-reference parity route and the old/interior-only `Realizes` acceptance.

## Gate 3. Extract complete limiting buildings and prove finite class support.

This supplies the compactness behind the operations and comparisons invoked throughout manuscript §3.2 and §§4–5.

Use the standard compactness construction, with:

- Oh Vol. II, Theorem 14.2.17 for broken strips under its hypotheses, and §14.3 for cusp trajectories;
- McDuff–Salamon Theorem 5.3.1, Corollary 5.3.2, and Theorem 5.4.1 for compactness, class control, and uniqueness in their stated setting;
- Frauenfelder–Zehmisch, Theorem 1.1, for stable disc compactness;
- Seidel §9l, equations (9.28)–(9.30), for the required polygon strata.

These are components of the proof, not a citation that directly fills the native predicate. In particular, the sphere statements need the boundary/puncture adaptation, and Seidel explicitly does not prove all the compactification topology asserted there.

Retain the existing strip extraction, no-neck estimates, `BuildingAccounting`, `ComponentStability`, `UnaryStabilitySelected`, `StripChain*`, `LevelChartConvergence`, `InteriorBuildings`, `PositiveFaceBuildings`, and class-transport modules at their current scopes.

Construct a simultaneous subsequence carrying:

- every principal level and its order;
- sphere and disc trees, ghosts, attachments, and marked evaluations;
- convergence of physical perturbation data and equations;
- total energy equality;
- eventual equality of the original integral class with the sum of component classes.

The exact principal endpoint is [StableExtractionAcceptance](JainFirst/NativeInterface/V2/Boundary.lean#L423). Its convergence is the defined `FullConverges`, not a newly chosen relation.

Use the integer index, monotonicity, energy bounds, and incidence dimensions to prove the complete allowable low-dimensional face list. Then prove `FiniteRealizedClassesAcceptance`, including both finite support across classes and finite fibres within each class.

Produce `Extraction.PolygonExtraction` and the relevant `FaceBuildings.Gate3Accepted` inputs. Restore full extraction even though `DirectConsumed` does not consume it.

Keep separate extensions for nullary, marked, annular, pearl, and PSS families. Positive-arity polygon compactness does not automatically prove those statements.

## Gate 4. Construct nonlinear gluing and exhaustive native compactifications.

The manuscript uses these results implicitly in its Floer, pearl, closed–open, and comparison identities.

The reference construction is Oh Vol. II, Theorem 15.5.2, for strip gluing; McDuff–Salamon Theorem 10.1.2, Proposition 10.5.1, and §10.7 for gluing, uniformly controlled right inverses, and coverage; and Seidel Lemma 9.2 and §9l for domains and boundary strata. The McDuff–Salamon theorem is not already a punctured Lagrangian-boundary theorem: formalize that adaptation.

Retain the physical pregluing, `KernelFrame`, `SliceCoverage`, `GeometricSlice`, `StrongParametricNewton`, `GluedConvergence`, `StripLocalInterval`, and the conditional `M1Reduction` results.

For each actual face, construct the uniform right inverse in the fixed native norms, prove nonlinear estimates, solve the physical equation, and establish uniqueness modulo the prescribed reparametrizations. Prove continuity, the needed smoothness, coverage of all nearby solutions, and compatibility where collars meet.

Combine these results with Gate 3 using the **same face-to-building maps**. Produce the actual compact Hausdorff one-manifolds and finite rigid loci, with their exhaustive boundary realization.

The exact assembly path is `Gluing/CollarAcceptance.lean`: `CollarRoute`, `FibreConvergence`, `GluingAt`, `CollarsAt`, and `graphNativeCompactifications_of_collarRoutes`. The gate closes with `PF.GraphNativeCompactifications` for `D`, `S`, and `T`.

The unary M1 construction is a useful first completed instance. It does not close the polygon, marked, or annular cases. Set aside any acceptance based solely on an unrelated topological existence witness.

## Gate 5. Construct regular ordinary pearl complexes and prove local nonvanishing.

This is manuscript §4: trine and antidiagonal.

The source chain is:

- Biran–Cornea 2012 §§2.1–2.2: relative-class coefficients and ordinary pearl theory; Proposition 2.2.1 and Remark 2.2.2: minimal models and perfect Morse data; §2.4, equation (9): specialization.
- Biran–Cornea, *Quantum Structures for Lagrangian Submanifolds*, Proposition 3.1.3: unary regularity and finiteness; Proposition 5.2.1 and Lemmas 5.2.2–5.2.3: mixed product regularity and boundary identities.
- Oh 1996, Theorem IV: the spectral sequence.
- Buhovsky, Theorems 4–5: Leibniz and the ordinary product on the first page.
- Biran–Cornea 2012, equation (17), in the proof of Proposition 3.3.1: the integral boundary sweep.
- Lazzarini, Theorem A: the simple-disc decomposition used in the minimal-disc argument.

For the trine, formalize the manuscript’s calculation:
$$
H^*(RP^3;K)=K[a]/(a^4),\qquad
\delta_1(a)=n(b_1+b_2+b_3)=0.
$$
Use derivation and generation by $a$ to kill $\delta_1$. For $r\ge2$, $\delta_r(a)$ has degree $2-2r<0$; derivation kills the remaining differentials. With regular ordinary data and a perfect Morse function, this gives the zero pearl differential.

Keep integral relative classes and the torsion boundary class until reduction modulo two. Equation (17) supports that argument. The complex-character coordinate formulation of Proposition 3.3.1 is not a substitute for the integral sweep identity.

Retain the ordinary parameter neighborhood, independent nearby Morse triple, first-incidence calculations, actual classical square/cube counts, sphere-budget exclusions, and low-binary algebra.

The exact construction target is `LowBinaryAccepted`, with its actual finite unary/binary families. In `U/OrdinaryPearl/TrineOrdinaryAssembly.lean`, complete `OrdinaryTrineResidual` and the finiteness inputs, then apply `lowBinaryAccepted_of_residual`, `weightedUnaryCount_eq_zero_of_lowBinary`, and the ordinary factor assembly.

The needed geometry includes the retained Maslov-four sectors. Prove the mixed Leibniz equations at input pairs $(1,1)$ and $(1,2)$, including central splitting, bead breaking, zero-length edges, and switched-label reductions. Empty slots in a restricted algebraic model do not establish geometric emptiness.

For the antidiagonal, use a perfect Morse function with critical degrees $0,2$ and minimal Maslov number $4$. Complete the ordinary regularity/solution-index interpretation and apply `AntidiagonalUnaryComplex` to obtain zero differential and nonzero homology. Retain `AntidiagonalUnaryFamily.lean` and `AntidiagonalUnaryRealization.lean`; distinguish their proved expected-dimension exclusion from the still-needed analytic regularity and PSS theory.

Set aside adapted-$J_0$ survival and one-class constructions as replacements. No full local curved $A_\infty$ structure is required solely for this gate.

## Gate 6. Construct factorwise PSS, split products, and continuation to the literal global complexes.

This is manuscript §4’s pearl/Floer identification and §5.

For PSS, use Zapolsky Theorems 5.1–5.2 for the chain maps, Theorem 5.6 for continuation compatibility, Theorem 5.7 for the Floer composite ending at continuation, and Theorem 5.8 for the pearl composite. Section 3.9.1.2 supplies continuation to the identity; §6.1 treats the relevant bubbling cancellation; §7.3 supplies relative-homology descent. These are the precise results behind the required comparison. [Zapolsky, *The Lagrangian Floer–quantum–PSS package*](https://arxiv.org/pdf/1507.02253v2).

First construct regular factor Floer data and the split product theory specified below. Then construct complete PSS carriers, including all bead and parameter families, regularity, finite class support, compactification, gluing, and both composite homotopies.

Retain:

- `MixedPSSPerturbationData`, `MixedPSSEndCharts`, and elementary cap-plus-ray carriers;
- reference-cap, relative-Hurewicz, mixed-half-square, and capped-strip class identities;
- `NarySplitChords`, `NarySplitStrips`, `NarySplitIsolated`, `NarySplitCount`, and `NarySplitVertex`;
- `SplitSelfStripCappedClasses`;
- `Floer/SplitProductDifferential.lean: correctedSplitProductDifferential_cochains`;
- arbitrary-lift factorization and `VertexProductLift`.

Discharge every factor regularity, stationary-isolation, degree, and finiteness premise of those split results. Build the actual graded chain identification with `tensorSelfComplex` and apply the established Künneth algebra. Construct class-preserving continuation from the split complexes to the selected non-split global self-pairs.

The resulting maps must land in
`C.homComplex .vertex .vertex` and `C.homComplex .edge .edge`.
A tensor of factor PSS maps followed by the constructed continuation is acceptable because its constituent maps, counts, class identifications, and homotopies have all been constructed.

The exact outputs are `CappedCountedPSSAcceptance` for both targets and therefore [OrdinaryLocalPSSAcceptance](JainFirst/PaperFaithful/FinalOrdinaryPearlWitness.lean#L50), yielding `SourceSelfNonzero C`. `FinalPSSData`, `FinalPSSSourceAssertion`, and `FinalPSSAdaptation` remain the explicit source/native bookkeeping interfaces.

Preserve the audited Hamiltonian sign conversion, the input/output cap-unit ratio, and the original character. Establish finite classwise identities before specialization. Do not evaluate an unproved infinite Novikov sum at $T=1$, or assume that homology commutes with that specialization.

Set aside `SelfSurvivingClass`, the product-ambient one-class route, and direct even-edge nonvanishing as gate-closing substitutes.

## Gate 7. Prove the actual universal-torus closed–open isomorphism.

This is manuscript §3.2.

Follow Smith Appendix C:

- Proposition C.1: basic Maslov-two discs and evaluation degrees;
- Proposition C.3: universal torus Floer cohomology and the Jacobian ring, using the pearl spectral sequence and Koszul calculation;
- §C.3: divisor images;
- Proposition C.7: the twisted algebra isomorphism;
- Remark 1.16(iii): ambient multiplicative twisting.

For this manuscript the normalization is
$$
x_i\longmapsto z_i,\qquad
\operatorname{Jac}(W)=S/(z_i^2-q_i).
$$
Completion uses flatness for the finite-rank Floer complex and the nilpotent maximal-ideal action on the Jacobian algebra, as in manuscript §3.2. See [Smith’s published paper](https://sigma-journal.com/2026/013/sigma26-013.pdf).

Construct the actual poles, universal marked-disc choices, finite incidence fibres, parity, and all required closed–open boundary equations. Compute the toric pearl model and transport its normalization through actual model comparisons to the selected universal pullback `T`.

Retain `EquatorJacobian`, `EquatorCompletion`, `CliffordClosedOpen`, `CliffordTotalCompletion`, and the completed Koszul algebra. Their algebraic conclusions do not identify the selected geometric counts.

The repaired Lean target is `CO2.UniversalTorusComparison`, together with the actual algebra compatibility expressing C.7. Apply `completedGraphCOZero_bijective_of_Koszul_comparison` and `universalTorusSelfNonzero_of_Koszul_comparison`.

Constructing the comparison map and its quasi-isomorphism is part of this gate. A spectral-sequence calculation of cohomology does not by itself furnish an arbitrary chord-level chain equivalence.

Set aside the current weak retraction as a complete C06/C35 acceptance. Retain it only after deriving it from the constructed comparison/homotopy data.

## Gate 8. Construct Smith transfer, marked/annular comparisons, and counted units.

This realizes the transfer and generation machinery used in manuscript §3.2.

For transfer, formalize Smith Theorem C through Theorem 4.5 and Proposition 4.6, with Remark 1.16(iii). For generation use Smith Theorem 1.1.

For its counted realization, use Sheridan’s duality and annulus constructions: Proposition 2.6, Lemma 2.15, and Corollaries 2.16–2.18 in the **arXiv v5 edition**. Numbering differs from the published reference cited by Smith; that edition’s injective-CO criterion is Corollary 2.18.

Construct:

- source marked closed–open and all-input open–closed families;
- actual finite counts and boundary identities;
- fixed source quantum, completed, and Hochschild carriers;
- the quantum identification and both actual comparison squares;
- injectivity of the completed-target comparison;
- pairing separation on the required image, adjointness, and the annular/Cardy equation.

The full-Hochschild comparison does **not** need to be injective. Conversely, the completed-target comparison’s injectivity must actually be proved.

The annular construction must retain the coupled nodes and the diagonal/incidence comparison involved in its degeneration. An arbitrary bilinear pairing or annulus map satisfying a desired equation is not its realization.

For units, construct the nullary counted unit and its cyclewise laws, then the geometric homotopy-unit extension described above. Prove:

- the prescribed unary differential on the extension;
- exact inclusion of the original positive operations;
- the reverse functor with the specified first component;
- mixed unit-action homotopies for the **same own-count functor**;
- the required all-cochain equations.

Retain `CO2.CountedCycleUnitLaws`, `RootUnits.exists_sourceCountedUnits_of_cycleLaws`, the algebra extending cyclewise identities to primitives, existing bar-composition algebra, incidence-pairing algebra, and source-square reductions. Preserve curved terms wherever the underlying mixed objects are curved.

The exact fixed interfaces are [FinalComparisonData, FinalComparisonConstructed, and FinalComparisonAdaptation](JainFirst/PaperFaithful/FinalComparison.lean#L80). This gate supplies their non-special geometric fields. Gate 10 supplies the proved Smith assertion; Gate 9 supplies the special fields. Together they feed `countedComparisonAcceptance_of_final`.

Set aside S-stab as a replacement for these constructions. Do not assume native closed–open injectivity or split-generation while constructing the maps intended to prove them.

## Gate 9. Construct Smith’s fixed special source and compare the actual functor.

This is manuscript §3.2.

The principal references are Smith 2026 Proposition 7.1(ii), Corollary 7.2, and §3.4, especially Lemmas 3.5–3.6. The source construction is Smith, *Superfiltered $A_\infty$-deformations of the exterior algebra, and local mirror symmetry*, §§6.2–6.4: Lemmas 6.9–6.10, Proposition 6.11, and the quasi-isomorphism argument following Remark 6.12. See the [1910.01096v3 preprint](https://arxiv.org/pdf/1910.01096v3).

Fix the product perfect Morse function, gauge hypertori, pearly-tree data, and actual maps before asserting their properties. Formalize the leading wedge action, lower-filtration correction, conjugation of endomorphism models, and the proof that the **specified** special map is a quasi-isomorphism.

The source requires a critical local system, not a nondegenerate critical point of $W$. Characteristic-two degeneracy is therefore not an obstruction to applying this result.

Use the existing selected global chord data and construct the §3.4 comparison. This preserves the completed strip work while following the manuscript’s explicit invariance clause.

The exact endpoint is [FinalSpecial.lean](JainFirst/PaperFaithful/FinalSpecial.lean#L64):

- fixed `SpecialPearlData`;
- `SpecialPearlConstructed`, including
  $$
  d_{\rm pearl}^2=0,\qquad D_{\rm mixed}^2=(W-a)\,\mathrm{id};
  \]
- `SpecialPearlComparisons`, including both inverse homotopies for the pearl/chord and mixed-endomorphism comparisons;
- `SpecialPearlSourceAssertion`;
- `FixedSpecialSquare` for the literal first component of the own-count functor.

In particular,
$$
F^1p-\operatorname{output}\circ\phi
=d_B\,h+h\,d_{\rm pearl}
$$
must be proved for the previously fixed maps. The square alone does not prove bijectivity.

Retain `FinalHonesty.lean`, the fixed comparison algebra, and applicable completion/support lemmas. Completion of the special endomorphism comparison needs the support/action argument used by Smith; flatness alone does not prove an arbitrary map to a completion is a quasi-isomorphism.

Set aside `TorusEndpointReduction`’s direct chord-evaluation criterion as the campaign route, together with its pending leading-triangle or one-unit calculation. The curved mixed comparisons here are not discharged by ordinary square-zero local PSS.

## Gate 10. Prove every source assertion used by the constructed route.

This gate runs alongside Gates 2–9; it is not a final citation audit.

Maintain separate entries for:

| Inventory | Required proved content |
|---|---|
| LI01 | Lazzarini’s simple-disc decomposition and the precise minimal-disc consequences used here. |
| LI02 | Ordinary pearl regularity, compactification, product/Leibniz, and the multiplicative calculation used in Gate 5. |
| LI04 | The integral boundary-sweep equation, followed by the stated reduction and character specialization. |
| LI06 | The actual capped PSS chain equations, continuation, and composite homotopies. |
| LI07 | Smith’s completed transfer theorem on the fixed source maps. |
| Source part of LI08 | Smith’s special-source quasi-isomorphism on the fixed auxiliary data. |

The concrete remaining Smith endpoints are `FinalSmithCAssertion` and `FinalSpecialAssertion`. They must become theorems of the constructed data, not caller-supplied propositions.

Retain the established filtered-comparison, unit-evaluation, adic-completion, support, and Clifford/Smith algebra. Trace each result through its actual hypotheses before using it.

Check the source hypotheses explicitly: monotonicity, compactness, minimal Maslov numbers, trivial image in ambient fundamental group, the mod-two grading, curvature summand, coefficient ring, twisting, and completion. Here ambient simple connectedness supplies Smith’s fundamental-group condition. Characteristic two removes signs but does not remove the grading or class-bookkeeping obligations.

Seidel’s exact-setting results, Sheridan’s coefficient conventions, and FOOO’s perturbation framework require the adaptations already assigned above. Their theorem names cannot stand in for those adaptations.

A source assertion may disappear from an implementation only when its mathematical content has been proved through the constructed equations and the dependency trace records that fact. “The reduced endpoint does not read it” is not sufficient.

## Gate 11. Assemble the manuscript route and audit the unchanged theorem.

The manuscript assembly is:

1. universal-torus closed–open isomorphism;
2. Smith transfer to injectivity of full closed–open;
3. split-generation by Smith Theorem 1.1;
4. the localized mirror functor of Definition 2.10;
5. its quasi-isomorphism on the torus from Gate 9;
6. extension through shifts, cones, and summands in **each** argument;
7. full faithfulness;
8. local self-nonvanishing from Gates 5–6;
9. the established matrix-factorization nonorthogonality argument and graph reduction.

This is the logical progression of manuscript §3.2. Nonzero mirror images do not replace steps 2–6.

Collect the construction on one witness for each `ClassesInput`, including arbitrary lifts and the literal `D/S/T` relationship. Instantiate `FinalNativeOrdinaryPearlWitnessConstruction` and apply its existing adapter to the direct endpoint and graph target. Recheck the adapter on the constructed data.

Retain the existing graph reductions, coefficient algebra, twisted-complex and split-generation algebra, Künneth algebra, and matrix-factorization endgame. Revalidate their affected dependency closure.

Export a theorem of the unchanged type `JainFirst.JainFirstConjecture` through `JainFirst.lean`. Preserve loops, parallel edges, empty graphs, and disconnected cases through the existing reductions. Inspect the final declaration and every remaining argument; no construction, regularity, finiteness, count identity, source assertion, or nonvanishing premise may remain.

Run Gate 0’s fingerprint reconciliation, the affected closure, public aggregates, exact-type guards, and axiom audits against the current sources. A standard-only axiom printout for a theorem with mathematical hypotheses is not unconditional completion.

## Required generalization for split products

The correct resolution is to generalize the strip theory to the factor ambients. It is not necessary to formalize every symplectic manifold, but the reusable layer must cease depending essentially on `Dart E`, a graph, or the decorated graph-label table.

A sufficient scope is finite sphere products with specified compact monotone Lagrangian boundary data. Instantiate it for
$$
((S^2)^3,L_\triangle),\qquad ((S^2)^2,L_{\mathrm{ad}}),
$$
and then for their products.

The generalization must include the following.

1. **Factor data and parameter spaces.** Construct transverse Hamiltonian chord data, finite generators, geometric degrees, prescribed endpoint/chord neighborhoods, and admissible factor-local variations of $J$. Prove the required richness of those variations.

2. **Factor analysis.** Generalize the strip Banach spaces, physical linearization, Fredholm/end models, exponential decay, index, stationary invertibility, unique-continuation argument, and universal transversality. Generalize the countable-cover/Sard–Smale selection. Obtain actual regular factor data, including the marked-evaluation conditions needed for PSS.

3. **Factor complexes.** Prove factor compactness, finite class support, gluing, and the boundary identities defining each Floer complex. Do not infer factor $d^2=0$ from a product identity; that inference can lose information, particularly in characteristic two.

4. **Regularity of the split product.** Take the sum Hamiltonian and product almost-complex structure. Prove that the parametrized operator is the direct sum of factor operators. Constant factors require their own invertibility/surjectivity statement. For nonconstant factors, regularity and the translation direction give the index bound that forces an index-one strip to have exactly one active factor. Then handle the quotient by the single global translation.

5. **Weights and tensor identification.** Prove degree additivity, integral capped-class decomposition, and character factorization. Derive a genuine graded chain isomorphism between the split Floer complex and the tensor of factor complexes, then apply Künneth over $K$.

6. **Continuation to the selected category.** Construct class-preserving continuation and its inverse homotopies from these split data to the current relative-generic global self-pairs. Compose with factor PSS and the existing cap gauge to obtain the exact Gate 6 targets.

For each finite graph, choose a common admissible weight below the finitely many relevant spectral thresholds. The direct-sum proof establishes regularity of the split datum; no claim that split data form a residual subset of the full graph parameter space is needed.

The current `selectedVertexFactor` uses $J_0$ and does not supply this factorwise regularity theorem. Its Hamiltonian and chord-identification results remain useful. The needed regular factor structures and their analytic theory remain work to build.

## Complete ledger crosswalk

This table accounts for every row of the existing N/C/T ledger. Rows are obligations to trace, not independent pieces to add to a time estimate. The ordinary local route retains the full counted PSS and global construction obligations described above.

| Ledger rows | Work package and disposition |
| --- | --- |
| N01 | Gates 1–2: select the already constructed geometric/chord ingredients together and retain their bases. |
| N02–N04 | Gate 2: polygon realization, regularity and index. Selected native strip regularity/parity is already available. |
| N05 | Geometric atlas/coefficient part completed; Gates 1–2 install the exact final selections and pullbacks. |
| N06–N07 | Gate 2: fixed product structures and disjoint-pair zero Hamiltonian. |
| N08–N11 | Gates 3–4: full extraction, finite support, exhaustive compactification and native collars. |
| C01–C04, C06, C35 | Gate 7, with the C06 design check in Gate 1. |
| C09–C12, C14–C16, C18–C19, C21–C24 | Gate 8: source/marked/open–closed, fixed source squares, pairing and annular/Cardy data. |
| C25–C29 | Gate 8: counted units, reverse functor and same-functor action homotopies. |
| C30–C34 | Gate 9, with capped PSS infrastructure from Gate 6 and source assertions from Gate 10. |
| C05, C07–C08, C13, C17, C20 | Already derived algebraic consequences; reuse them after their actual inputs are supplied. No new independent acceptance field. |
| T01–T03, T05, T07–T11 | Gate 5: the ordinary route retains actual unary/low-binary carriers, finite counts, index/positivity, marked sweep, first incidence, Morse and cup data. Reuse the completed ingredients on the chosen family. |
| T04, T06 | The older route requires full local compactification and nullary comparison. The ordinary adapter replaces that full local acceptance with its required low-index boundary identities; T06 is not a `LowBinaryAccepted` premise. Independently required global nullary/marked obligations remain. |
| T12–T14 | Gate 5's ordinary antidiagonal route needs its actual unary carrier and individual index theorem; emptiness, finiteness and nonvanishing then follow. The older full local boundary acceptance is not needed solely for this unary endpoint. PSS boundaries remain Gate 6. |
| T15–T19 | Gate 6: counted maps, finite fibres, chain/homotopy equations and source/continuation identifications. |
| T20 | Gate 6: same global complexes, product comparison, character and cap normalization. |
| LI01, LI02, LI04, LI06, LI07 and source part of LI08 | Gate 10, only as used by the chosen dependency path; the native LI08 adaptation is also in Gate 9. |

## Work order and completion records

Start with Gates 0–1. Then complete the following packages in dependency order;
source proofs in Gate 10 belong alongside the construction that uses them.

| Stage | Required package | Completion condition |
| --- | --- | --- |
| 1 | One-ended caps, integer index, native recovery, evaluation regularity and energy bounds | One coherent native analytic package on the selected geometry. |
| 2 | Full extraction and class support; nonlinear gluing with the same faces and convergence | All three actual native compactifications and exhaustive boundary realization. |
| 3 | Ordinary trine/antidiagonal pearls; regular factor strips, split complexes and Künneth | Geometric Gate 5 complexes and the regular split Floer targets for PSS. |
| 4 | Full counted PSS and continuation; universal-torus marked/pearl normalization | `OrdinaryLocalPSSAcceptance` and the complete Gate 7 comparison. |
| 5 | Smith transfer, CO/OC, annular/Cardy, counted units and geometric homotopy units | Non-special `FinalComparison` fields with their source assertions proved. |
| 6 | Fixed Smith special model and curved same-functor comparisons | `FinalSpecialAssertion`, `FixedSpecialSquare` and the full constructed witness. |
| 7 | Final assembly, export, current-source integration and independent scope audit | The unchanged unconditional theorem, with no mathematical premise left. |

Each completed package should record the exact declarations, selected objects and
maps, remaining hypotheses, source result and adaptation, changed modules, strict
build/axiom checks and current hashes. A constructed carrier, a conditional
identity, an accepted moduli family and a completed theorem are different claims.
There is no reliable current end-to-end completion estimate; module counts and
green-node proportions are not proof-completion percentages.

## Remaining manuscript consequences

After the main intersection theorem, finish the prescribed-rotation corollary
(§6.1) and real-algebraic-coordinate corollary (§6.2): rotation/background transport
and polynomial real-closed-field transfer respectively. Their blueprint nodes
remain separate obligations until their own proofs are exported and checked.

## Blueprint maintenance

Update status and evidence in `blueprint/milestones.json` and reading locations in
`blueprint/math-references.json`, then run `python3 blueprint/build.py`.
The 289 nodes and 562 arrows, their titles, groups, dependencies and positions are
locked by `blueprint/frozen.lock.json`. Ordinary updates must preserve that lock;
helper lemmas belong inside the existing milestones. A structural change requires
an explicit decision to revise the frozen blueprint. The builder checks published
source paths and citation coverage; it does not run Lean.

## Public mathematical sources

The editions below are the ones used by the reading-location catalogue. The
blueprint popups provide the section, theorem, page and search phrase for each
node. External source PDFs are not bundled with this repository.

- [Paul Seidel — Fukaya Categories and Picard–Lefschetz Theory](https://ems.press/books/zlam/2). EMS, 2008.
- [Yong-Geun Oh — Symplectic Topology and Floer Homology, Vol. II](https://www.cambridge.org/core/books/symplectic-topology-and-floer-homology/CAD2E29443A70E96F6CCCF36E40386B9). Cambridge University Press, 2015.
- [Dusa McDuff and Dietmar Salamon — J-holomorphic Curves and Symplectic Topology](https://doi.org/10.1090/coll/052). Second edition, AMS, 2012.
- [Fukaya, Oh, Ohta and Ono — Lagrangian Intersection Floer Theory](https://doi.org/10.1090/amsip/046.2). Parts I–II, AMS/IP, 2009.
- [Jack Smith — Hochschild cohomology of the Fukaya category via Floer cohomology with coefficients](https://sigma-journal.com/2026/013/sigma26-013.pdf). SIGMA 22 (2026), 013.
- [Jack Smith — Superfiltered A∞-deformations of the exterior algebra, and local mirror symmetry](https://arxiv.org/pdf/1910.01096v3). arXiv:1910.01096v3; J. London Math. Soc. 105 (2022).
- [Nick Sheridan — On the Fukaya category of a Fano hypersurface in projective space](https://arxiv.org/pdf/1306.4143v5). arXiv:1306.4143v5, 2016 (127-page version).
- [Paul Biran and Octav Cornea — Lagrangian topology and enumerative geometry](https://msp.org/gt/2012/16-2/gt-v16-n2-p09-s.pdf). Geometry & Topology 16 (2012), 963–1052.
- [Paul Biran and Octav Cornea — Quantum Structures for Lagrangian Submanifolds](https://arxiv.org/pdf/0708.4221v1). arXiv:0708.4221, 2007.
- [Lev Buhovsky — The Maslov class of Lagrangian tori and quantum products in Floer cohomology](https://doi.org/10.1142/S1793525310000240). J. Topol. Anal. 2 (2010), 57–75.
- [Yong-Geun Oh — Floer cohomology, spectral sequences, and the Maslov class of Lagrangian embeddings](https://academic.oup.com/imrn/article-abstract/1996/7/305/749666). IMRN 1996, no. 7, 305–346.
- [Laurent Lazzarini — Relative frames on J-holomorphic curves](https://doi.org/10.1007/s11784-010-0004-1). J. Fixed Point Theory Appl. 9 (2011), 213–256.
- [Urs Frauenfelder and Kai Zehmisch — Gromov compactness for holomorphic discs with totally real boundary conditions](https://arxiv.org/pdf/1403.6139v2). arXiv:1403.6139v2, 2015.
- [Joel Robbin and Dietmar Salamon — Asymptotic behaviour of holomorphic strips](https://ems.press/content/serial-article-files/17481). Ann. IHP Anal. Non Linéaire 18 (2001), 573–612.
- [Frol Zapolsky — The Lagrangian Floer–quantum–PSS package and canonical orientations in Floer theory](https://arxiv.org/pdf/1507.02253v2). arXiv:1507.02253v2, 2015.
