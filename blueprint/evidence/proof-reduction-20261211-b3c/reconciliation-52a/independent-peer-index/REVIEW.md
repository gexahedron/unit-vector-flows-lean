# Independent counter-review of PR #313: weighted one-map index comparison

Baseline: `955a0083379ff33fa7b0405ab27ae731784b13f3`.
Exact reviewed head: `3326f87a90d038e909c6ad5cd47c7e1cd615213c`.
Reviewer: `/root/referee_shared_coefficients`, independent of the branch author, its paper agent and its saved referees.

## Verdict

**PASS as an explicit mathematical proof-plan deduction.** The proposed comparison is an analytic equivalence of the actual completed weighted operators at the identical recovered solution. It does not infer a Fredholm index from scalar coefficient evaluation, coefficient PolygonClass addition, a zero-set homeomorphism, principal-symbol agreement or onto-ness alone. I found no missing independent geometric construction in this comparison.

This verdict covers the H composition/end recovered numerical indices and the full original fixed-K `continuation-maps--breaking-recovered-index-one` retirement. It does not referee the other cuts of PR #313, confer new Lean compilation/axiom acceptance, or discharge the original operator-equals-geometric-Maslov obligation. In particular, `cylindrical-comparison--actual-index-attachment` is **byte-for-byte unchanged and Open** at the reviewed head.

The saved proof is sufficient only in its actual explicit form: retain the compact readout, true feature jets, native end jets, original completed weight/trace planes, output-frame identities, noncentral derivative term and the same selected correction/packet. A shorthand appeal to chart invariance would omit substantive hypotheses which the saved proof currently supplies.

## 1. Independent source checks

I read exact Git objects, not a mutable checkout, and examined the relevant bodies/types in 29 production Lean files. Every one of these files is unchanged between the pinned baseline and head. Their Git blobs and SHA256 hashes are in `review.json`.

Independently recomputed author pins:

* H recovered-index ledger: 15/15 match the exact head.
* Fixed-K ledger: 31/32 entries match. All production Lean entries match. The sole mismatch is the manuscript: the historical ledger expects SHA256 `34ceba2d263a20e4005ca35cb354025e25a782ad561f73e370dd0f691c5fbcae`, while the final head's TeX has `882dcfa7faefe2ee319345896e46d9a380f9d1e8b4ebfaf018d551ab5209497c`. This is a historical final-prose pin, not a counterexample to the argument. Preserve that historical ledger and qualify its scope. Bind any subsequent merged manuscript separately in a new final application receipt; do not claim that all 32 are current-head matches.

No Lean build, VM, Git mutation, browser operation, external consultation or canonical edit was performed by this review. Private files in this directory are the only writes.

## 2. Why the actual change of frame is bounded

Fix one literal recovered solution `g` of the original datum, with its original full chords and original delta. Let S be the retained gluing tube, b its own original correction and xi its continuous physical coordinate. Let P be the actual native packet centered at that same g. In the fixed ambient embedding i define

```
ES(z) = D_v [i(S.tube(z,v))] at v=xi(z),
EP(z) = D_v [i(P.tube(z,v))] at v=0,
A(z)  = leftInv(EP(z)) ES(z),
B(z)  = leftInv(ES(z)) EP(z).
```

Both vertical maps are injective onto the *same* ambient image of `T_g(z) M`. Consequently A and B are pointwise inverse square matrices. `NativeSelectedContinuationSectionCoefficients.lean:154–183` proves the relevant chain-rule identity between the actual tube's vertical derivative and its inverse output frame; `inverse_matches_frame` in the same file makes the output identification explicit. This is not an arbitrary frame unrelated to the coordinate derivative.

Pointwise invertibility would be insufficient on the infinite strip. The required boundedness follows here without a new estimate:

* `ContinuationBreakingFrames/Interfaces.lean:119–152` retains a single smooth finite-dimensional readout, a compact feature set and vertical injectivity on its whole retained fibre ball. The background equals the true first feature jet at `:211–214`.
* Region membership gives a **strict uniform value margin** `||xi||_infinity < radius`, not merely a pointwise strict inequality. `ContinuationBreakingIndex/CoordinateJets.lean:64–73` proves precisely that margin from the original region.
* The same correction is in the smooth core, by `FramedSectionAt.core_of_native`, after the same-map smooth recovery. Thus its true physical derivative is available. `CoordinateJets.lean:99–114`, using `CoordinateJetsBound.lean:71–118`, derives a global bound for Dxi from compact vertical coercivity, bounded true feature derivatives and the actual physical first derivative of g. It does **not** infer a pointwise derivative bound from a W1,4 norm.
* `ContinuationEndJets/ConsumerFit.lean:116–126` extracts the needed physical first-jet bound from the full native end jets. The H theorem `NativeRelativeContinuationSectionMovingEndJets.lean:192–212` provides those jets for every native solution at its actual finite T and actual relative parameter, from the retained endpoint rate certificates, without the numerical index under review.
* The prescribed P reference retains its compact feature map, true bounded background, coefficient-domain inclusion and actual raw-frame/tube equations: `NativeRelativeContinuationSectionMovingReference.lean:124–169`. Compact and moving fixed-K production constructors supply the corresponding data, not a hypothesized arbitrary chart enrichment.

Smoothness on these compact feature/value sets bounds ES, EP, their smooth left inverses, and their first source derivatives. The product rule then bounds A, B and their first source derivatives. These constants may depend on the *fixed* g and neck. An exact index transfer at each g needs no estimate uniform over the neck ray. The uniform threshold comes separately from the original inverse and correction bounds.

This addresses the standard failure mode in which an unbounded gauge changes an effective exponential weight. No such unbounded gauge or weight recentering is used here.

## 3. Exact trace spaces, weight and full operator

The tangent equivalences in `Interfaces.lean:190–197` identify the trace planes of S with the actual physical brane tangents at g. The native packet's corresponding lower/upper tangent clauses identify the same physical tangents with its own planes. Hence A maps both original trace planes into the corresponding P planes, and B maps them back. For H, `MovingReferenceSelected.lean:177–198` retains the actual displaced moving lower trace and the original upper trace. The end-breaking comparison freezes the **actual** `tau0 + sigma_C`; it does not set sigma to zero. `MovingTube.lean:96–97` confirms that the relative postcomposition retains the same core.

`Native/StripAnalysis/FibrePartition.lean:36–61` has the precise bounded smooth plane-preserving fibre-map contract. `FibreGaugeIndex.lean:43–80` constructs inverse continuous linear maps on the original L4 targets and on the original weight-delta W1,4 completions. The raw jet transport includes

```
(h, ds h, dt h) ->
(A h, A ds h + (ds A) h, A dt h + (dt A) h).
```

This is the actual completed-domain map, not an informal identification of smooth sections. `BlockF2FibreFieldTransport.lean:36–63,65–105` verifies the product rule and closure transport. The scalar original growing weight commutes with A; its original center and exponent are retained.

For a noncentral gluing coordinate xi, the derivative contains

```
ds eta + G(z,xi) dt eta
  + [D_v G(z,xi) eta] dt xi + D_v Z(z,xi) eta.
```

`SpatialStripStateDerivative.lean:42–56` displays the corresponding weighted raw-slot formula, including the often-missed third displayed term involving `dt xi`. Its bounded coefficient follows from the preceding actual Dxi bound and compact coefficient bounds. The original residual offset remains in the nonlinear equation; it is not falsely set to zero at the preglue.

At this **genuine solution** both physical residuals are zero. Differentiate their literal physical residual identities at g, using the vertical-frame identity already checked. The varying output-frame derivative multiplies the zero physical residual. The source derivatives of A produce the full zeroth-order correction. This gives the pointwise raw-jet identity

```
MP(z)[stripFibreJetField A(z) j] = A(z)[MS(z) j]
```

for every j. The identity follows from the finite-dimensional pointwise coordinate germ; it does not assume a common nonlinear Banach inverse chart. `FibreGaugeConjugacy.lean:35–53` promotes exactly this identity to equality of the completed weighted operators:

```
LP compose a = t compose LS,
LP = t compose LS compose a.inverse.
```

Thus kernel dimension, closed range and cokernel dimension are preserved, as well as surjectivity. No decaying-defect premise from the separate compact-perturbation theorem is being silently omitted: this argument uses **exact** intertwining and actual equivalences.

## 4. Numerical indices, with the original quantifiers

The original smooth coefficient realization plus quadratic remainder estimate gives `||DF(b)-DF(0)|| <= 2L||b||` at the interior corrected point. Differentiability comes from the smooth section, not from the difference inequality alone. The same coherent correction's exponential norm bound gives one later threshold for the original finite configuration carrier. Taking a finite maximum of constants does not assert uniformity over an arbitrary varying Hilbert member.

* Composition: the original center derivative is an isomorphism on the **whole** original state source. Neumann inversion preserves this at its own small zero, giving numerical index 0. The comparison above gives index 0 and onto-ness for the prescribed original native state derivative at the identical g.
* H end breaking: the derivative restricted to `ker(lambda_R) x Real` remains an isomorphism. The full state-plus-actual-increment derivative therefore has one-dimensional kernel, is onto and has index 1. Removing one finite-dimensional real column gives a Fredholm state block of index 0. Its conjugate native state block also has index 0 at actual `tau0 + sigma_C`. The column need not vanish and its original frame/parameter contributions are not discarded.
* Fixed K breaking: the restriction to `ker(lambda_R)` remains an isomorphism. Choose v with lambda(v)=1 and set `k=v-Qc(Dc v)`. Then `Dc k=0`, lambda(k)=1, and every kernel vector equals its lambda value times k. The full state derivative is onto with one-dimensional kernel, hence Fredholm of index 1. There is **no** additional tau/sigma column in this fixed-K calculation. The comparison attaches index 1 to an actual realized native chart at g, exactly the original action's conclusion.

The original sliced/uniform inverse actions remain genuine prerequisites. The argument does not construct an inverse from regularity or from a class formula. Likewise the original geometric index-Maslov action remains necessary for its other original energy, class and compactness consumers.

## 5. Fixed-K full scope and selected witnesses

The source `NativeSelectedContinuationRegularityPaper.lean:63–82` enumerates exactly nine original constructors: ordinary, compactPhysical, compactFinal, ordinaryToIncoming, incomingToOrdinary, selectedCompact, ordinaryToSelectedIncoming, selectedIncomingToOrdinary, selectedMoving. `ContinuationBreakingFrames/Paper.lean:691–707` covers every constructor, every stored member and both breaking signs on the original weight/source, with true feature jets and full readout. `ContinuationSmoothRecovery/Paper.lean:133–149` and `ContinuationFiniteEnergy/Paper.lean:75–104` accept the **supplied** retained frame family, not a replacement default selection.

For compact branches the actual centered tuple comes from `NativeSelectedContinuationFredholmCompactChart.lean:77–129`; for moving branches from `...FredholmMovingChart.lean:87–150`. The bodies of `RegularityCompact.lean:92–174` and `RegularityMoving.lean:128–228` retain that *same* tuple through Fredholmness and native zero-homeomorphism construction. Keeping it enriched during the construction proves the existential centered-chart clause. Trying to enrich an arbitrary already erased chart witness would be invalid, but is not what the saved proof does.

The selected-compact branch uses **each original Q member's own** spectrum/rate certificate and entire physical chord: `RegularityCompactSelected.lean:77–104,140–151`. Its ordinary/selected incoming directions preserve their distinct end data at `:227–287`. The selected moving branch obtains its rates and chart from the same original packet at `RegularityMovingSelected.lean:258–288`. No same-height, ordinary, trine or independently selected substitute is introduced.

I also checked the actual final paper change. It replaces the prior geometric-class inference by the derivative/inverse/conjugacy calculation. Its terse `L2 A = A L1` uses the just-defined completed source and target multiplication maps; the saved proof supplies the full product-rule interpretation. The fixed-K and H numerical indices are distinct consequences of this one-map comparison, not a claim that the global Maslov attachment has been solved. The broader independent compact endpoint comparisons remain part of the unchanged Open strict endpoint-identification construction.

## 6. Graph and obligation preservation

Mechanically verified at the exact refs:

* The entire actual-index-attachment record is unchanged, with Open status.
* Strict end-complex identification, H integral coefficient-class addition, original parameter-sections, parameter-Fredholm and both H uniform-frame statements and assumptions are unchanged. Parameter-sections stays Open, including the actual native zero-atlas attachment.
* The only original direct consumer of fixed-K recovered-index-one is `cylindrical-comparison--identify-end-complexes`. After retirement, it directly retains **all three** original suppliers: preglue-error, nonlinear-remainder, sliced-inverse. The removed original contract is saved in `agents/fixed-k-index/contracts.json`.
* No Lean file changes between the reviewed baseline and head. This is pruning by explicit mathematical deductions, not a Formalized status promotion.

No new Open action is required by this audited argument. If a standalone generic statement is desired for implementation, it is the single assertion that the completed derivatives of two actual bounded-C1 weighted physical realizations at the same native zero are conjugate via their actual vertical-frame ratio. Its trace/weight/readout assumptions must remain explicit; it is already proved mathematically above, not a newly hidden construction goal.

## 7. Integration limits

Retain the explicit proof and its same-map source bindings. Do not replace it by “chart invariance,” onto-only transfer, the uncompiled draft readout modules, or an equality of enlarged coefficient and smaller graph-labelled Maslov classes. Keep original common finite-carrier thresholds, the actual sigma, and the same C, tube and native packet. Future Lean assembly still has to implement and audit these exact constructions; this review supplies no new compiler receipt.

Preserve the historical manuscript hash and bind the actual final integrated manuscript separately. This narrow audit finds no mathematical blocker to adopting the weighted one-map proof and its fixed-K net-minus-one Open consequence.
