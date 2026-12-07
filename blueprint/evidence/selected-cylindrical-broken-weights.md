# Prescribed cross-block broken-end weights and disc-scale support

Status: accepted at exact proof source `9f7d01f222d062c9c1b00f3b84a7e595852b970e`, following [successful run 47800117891](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47800117891), independent native evidence review, and separate workflow/source/action/manuscript review. The unchanged `cross-block-equation--broken-end-weights` action is Formalized. The full `nonlinear-estimates` action remains Open. The [complete acceptance packet](selected-cylindrical-broken-weights.json) and [accepted project source closure](selected-cylindrical-broken-weights-project-source-closure.json) record the exact verification boundary.

## The paper-facing obligation

The manuscript's §3.1 uses the weighted boundary identity of the cross-block index-two moduli space. Its weights are restrictions of one common labelled evaluation, with the original inverse-circulation convention. The missing coefficient step is that an actual geometric breaking into two prescribed original strips has the sum of those strips' original integral classes and therefore the product of their weights.

The previous `NativeCylindricalProfileMassWeights` theorem already proved multiplication for supplied selected profiles, but retained their ordering and small complementary local mass as hypotheses. Merely discharging the energy-index and regularity hypotheses would leave that geometric identification unresolved.

## Stronger original-pair theorem

`NativeCylindricalSelectedBrokenWeights.eventually_polygonClass_eq_add_of_stripBrokenConverges` proves

\[
[w_n]=[u]+[v]\quad\text{for all sufficiently large }n.
\]

Here the same original full-index-two cylindrical sequence `w` converges to the same prescribed nonstationary pair `u`, `v` in `StripBrokenConverges`. This predicate contains separating translations, compact-open convergence on the closed strip, and convergence of the original physical energies. It contains no class-addition or coefficient identity. Both full original exterior chords and the full intermediate Hamiltonian chord remain fixed.

The generic theorem retains the known original-cylinder geometry, its exact section selection, energy-index identity, physical mass theorem, and all-strip regularity. The retained-member theorem constructs the geometry, energy-index and mass inputs for the actual incoming member. The selected-member theorem supplies regularity from that same original selection and stage parameter.

### Why class conservation is a conclusion

The proof uses the existing index-two exhaustive profile extraction and the existing prescribed-center capture theorem. The latter transfers small complementary local mass to the centers of the prescribed strips themselves. It does not replace them with independently selected strips.

The new physical-cut proof chooses radii tending to infinity and a strict subsequence. It retains uniform physical body convergence on those growing windows, convergence of their complete chord slices, and arbitrarily small local mass outside the windows. The confined whole-neck theorem then controls the complete exterior and middle necks. A compact-image relative homotopy, preserving both original brane labels and full end chords, gives the original integral-class sum.

This first yields a further subsequence. Applying the same argument to every subsequence gives the eventual identity on the entire original sequence: otherwise an infinite subsequence on which the class identity fails would itself have a further subsequence on which it holds.

The energy-index identity is not circular here. Its contract compares a source strip to an arbitrary same-ended matched chain using physical energy and full Fredholm indices; it does not assume limiting class conservation.

## Original exponents, quotient weights and retained selection

`retained_crossIncoming_polygonClass_of_stripBrokenConverges` attaches the generic theorem to `retainedData hQ W p s b`. It derives the compact image window, both closed Lagrangian embeddings, zero Hamiltonian, finite complete chords, original tangent transversality, the same selection's relative energy-index identity, and its physical mass theorem. Incoming stages satisfy exactly `edge ∉ s`, including the empty stage.

`retained_crossIncoming_original_exponents_of_stripBrokenConverges` applies the original integer edge-exponent map. `retained_crossIncoming_original_weights_of_stripBrokenConverges` then proves the product for the actual native quotient points under the original circulation character. The common labelled evaluation, transported lower character, upper trace character and inverse sign are unchanged.

`select_originalPacket_regularCylindricalMembers_brokenWeights` calls the original selector once and retains every one of its witnesses: cap, decay rate, positive weight, local family and parameter, regular end tuple, exact section-selection windows and one stage parameter for both profiles. It adds the class and quotient-weight laws for every prescribed geometric broken pair. It has no separate energy-index, bubble-mass, all-strip regularity, supplied-profile, center-order, complementary-mass, class-addition or weight-multiplication premise.

This is the coefficient law at actual prescribed geometric breakings. Classification of all compactified boundary points, collar construction, and the total off-diagonal matrix identity remain separate actions. The proof consumes completed profile/capture lemmas from the boundary work without editing its sources or claiming its full compactification action.

## The minimal-disc scale contribution

For the same published insertion cutoff χ and original oriented side coordinate ζ, define

\[
r_\varepsilon(\zeta)=\sqrt{\varepsilon^2+|\zeta|^2},\qquad
 a_\varepsilon(\zeta)=1-\frac{\chi(\zeta)}{1+r_\varepsilon(\zeta)}.
\]

For every positive scale, the source factor is smooth, positive and at most one. It equals one outside the same insertion region as the preglue. On the core it is `rε/(1+rε)`. The original coordinate insertion has one bound for `aε ‖D coordinateε‖`, chosen before either side, node and `0 < ε ≤ 1`.

At the node, the exact unscaled longitudinal derivative norm is `2/ε`. The proof therefore records the obstruction to using a uniform unscaled first-jet compactness argument. It does not assert that every possible unscaled nonlinear estimate is false.

The conformal source frame is `aε ∂s, aε ∂t`, with density `aε⁻²`. Its fourth-power target integrand satisfies

\[
(a_\varepsilon R)^4 a_\varepsilon^{-2}
=a_\varepsilon^2R^4\le R^4.
\]

This is an exact integrand comparison for any real weighted residual value. No unproved Sobolev norm equivalence is inferred from it.

`exists_scaled_physicalHorizontalDerivative_bound` composes the insertion estimate with the original attached disc and its original Hamiltonian flow. In the datum's own tame target norm, one constant before the node and scale bounds the complete Hamiltonian-corrected physical derivative. The two components are the original longitudinal derivative and the original time derivative minus the Hamiltonian vector field. `exists_scaled_compactified_firstJet_bound` attaches these bounds to the literal published native compactified preglue. A further theorem takes one common constant over any finite collection of original attached discs, without reselecting their representatives.

These physical first-jet statements concern the open strip, where the original Floer equation is defined. The coordinate bound covers the closed strip. No boundary derivative theorem for the physical map is silently substituted.

The `nonlinear-estimates` action remains Open. The actual completed nonlinear section, boundary-compatible frames and tubes, uniform Sobolev control, and quadratic remainder estimate are still required. The inverse, correction and collar statements also remain separate.

## Manuscript correspondence

No manuscript change is required by these statements. The common-evaluation convention in §3.1 is the one used by the new weight theorem. The paper's regularity discussion uses a fixed solution chart and does not assert a uniform unscaled first-jet bound for bubbling disc preglues. The explicit disc scale resolves an implementation obligation; it is not a counterexample to that fixed-chart assertion.

## Verification boundary

All nine implementation/audit sources passed fresh warning-as-error compilation in the successful run. The three exhaustive actual-origin audits cover 211 declarations across all six implementation modules, including 125 private declarations and all generated declarations. All 43 required public heads (37 theorems and six definitions) have their required kind, visibility and actual source owner; recursive axioms are limited to `propext`, `Classical.choice` and `Quot.sound`.

Independent review authenticated the evidence ZIP and all 7,930 manifest members, all 54 physical owned compiler outputs, all 3,045 project source/receipt/import bindings, and the 62 required recursive source replay certificates. The executed workflow tree and all 18 helper files were separately bound to their reviewed bytes. The exact final integration must preserve the accepted source closure and pass the read-only integration postflight.

Imported project and official external artifacts retain their documented producer and physical-verification boundary; not all external foundations were independently rebuilt. The complete process environment was not exported. The earlier failed run supplies only independently guarded successful dependency progress. Its partial success is not whole-packet acceptance.
