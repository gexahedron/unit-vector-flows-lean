# Independent constructed identity-face contract review

Date: 2026-12-10. Reviewer: the claims-audit agent for claim #204.

**Verdict: mathematically coherent source-level construction for the original identity-face action; uncompiled.** No strict compilation receipt, compiled axiom-audit pass, merge approval, or full-action acceptance is asserted. The active blueprint action must remain Open until the required compiler and evidence gates are met.

## Immutable review scope and independence

The final integrated implementation was read at PR #205 head `99ae00ecf6872b896f9d9d12d65937608ecb4f66`, based on `30dfdad5fc88cc08436c3f1e4a98f24134aad287`. All nineteen implementation sources were fetched by this immutable commit. Their UTF-8 SHA256 hashes were independently recomputed and matched every entry of `public-inventory.json`.

This reviewer did not author the eight new producer/integration sources listed below. The earlier reference-readout/radius/moving and identity-native/germ/gauge sources were also independently inspected. This reviewer authored `CertifiedTransfer.lean`, `RetainedSelection.lean`, `CertifiedIdentity.lean`, and `RetainedIdentity.lean`; their mathematical review by the independent paper-audit agent is recorded in `source-review.md` and `source-review-addendum.md`. This document does not count self-review of those four files as independent review.

| New producer/integration source | Independently recomputed SHA256 |
| --- | --- |
| `CertifiedMovingIdentity.lean` | `0622e51f510256d4c1473ef8faa9de2b7754c967eecb90a1c9f77a88032f7e7e` |
| `ConstructedIdentity.lean` | `96609e66325bfd16cd505cbab82c9befc1cd02c49275632512edf473039c5c5f` |
| `IdentityCoefficientFeatures.lean` | `34717d2a790e7b884d3d8bdaf96b7ffde6e637b53d65e70826c8e2f281e14333` |
| `IdentityCoefficients.lean` | `c6b2ffb6d71250bd957e20f2a55705051c26d5ce8d4a10bdf1a811c45ee0ab65` |
| `IdentityConstruction.lean` | `e00d89e5da9295e66f937187b257db41260daf0203ccaf74029118bbd056ea54` |
| `IdentityNormalization.lean` | `18eb6d8814291f7abe935c0760670c3e4f0b9d60e2aa5cf4a7d81cbf89e53942` |
| `LevelConstructedIdentity.lean` | `a98be499b441a5e9b0529d2361d76c4d6363d95701f83041c2f68dbc026e2ccb` |
| `RetainedConstructedIdentity.lean` | `068ee41c71e08d761df090639761902057107f2ec903eb968174e29d21ee4ec5` |

The accompanying `constructed-contract-review-99ae.json` records all nineteen source hashes, Git blob SHAs, and the static manifest/inventory checks. Source changes after this head require a corresponding review update.

## Frozen original contract

The reviewed action is solely `continuation-analysis--identity-face-regularity`. Its statement concerns the actual joint continuation section at neck zero for every native solution, every ordered pair of complete chords, and every proper stage including the empty stage. The selected cylindrical member, its complete almost complex structure, stationary starting lower profile, and original positive weight must be retained. No nonstationarity or index restriction is permitted.

The five original prerequisites remain:

1. `cylindrical-test-curves--all-strip-regularity`;
2. `continuation-analysis--parameter-data`;
3. `continuation-analysis--parameter-sections`;
4. `continuation-analysis--common-weight`;
5. `cylindrical-test-curves--selected-comparison-endpoints`.

The statement, assumptions, and ordered prerequisite list at the frozen checkpoint agree with the subsequently fetched main blueprint (blob `860c33d3fe2fed48e4fc9ecb5a6188c68a306a2c`). No sixth prerequisite was added. In particular, the argument does not assume parameter Fredholmness or Fredholmness of an independently constructed target operator.

## Construction and mathematical checks

### The producer is now supplied

`IdentityCoefficientFeatures.lean` puts only the real neck into an extra finite readout feature. Its physical source derivative is zero. This is the correct source derivative: the neck is held fixed when differentiating in strip coordinates, while both relative Hilbert parameters remain external parameters of the Hamiltonian. The whole original finite source jet is retained.

`IdentityNormalization.lean` uses the existing sphere-product radial normalization on the ambient set where each sphere coordinate is nonzero. The planar coordinate is preserved, and normalization is a left inverse of the complete original inclusion. The temporary `Sum Bool D` index only implements that normalization; it does not replace the target or state coordinates.

`IdentityCoefficients.lean` applies the main fixed-readout coefficient theorem to this finite feature. The domain is invariant under the actual planar shear, so joint coefficient smoothness is obtained on the full declared parameter product. Native coefficient readback is asserted on the local neck interval around zero and on the entire radius of `Q.restrictedTube`. The bounded source clock is used only after the actual Hamiltonian and complex-structure tails identify its coefficients with those at the physical source point.

The native-matching proof was checked against the exact main interfaces `contDiffOn_parameterCoefficients` and `parameterCoefficients_match_native`. It includes the vertical derivative, both horizontal source derivatives, the original Hamiltonian vector field, and the full selected complex structure. It does not merely compare principal symbols. The only generic geometric input added to the producer is `form.IsNondegenerate`; the final level theorem discharges it with the existing native product symplectic theorem.

`IdentityConstruction.lean` constructs one pair of finite coefficients and defines one literal `spatialRelativeSection` from them. Its outputs include joint smoothness, the full actual moving residual readback, its original zero, the state derivative, and a joint derivative on state times the real/Hilbert parameter space. The coefficient provenance field identifies that same section with that same constructor. No independently chosen tube, new weight, surjectivity hypothesis, or target Fredholm hypothesis is used by this producer.

### Exact operator equality on the original completion

`CertifiedMovingIdentity.lean` applies the previously reviewed shrink comparison to `Q.restrictedTube`. This tube is a positive-radius restriction of the original `C.S`; it has the same weighted state space, value reader, physical tube, compact tube, and trace planes. Its maps and inverse frames agree with the original on the restricted region.

At zero neck, the actual relative datum is `ofStripData A`, and the entire relative gauge is the identity. The physical moving readback therefore becomes the original identity residual. The completed section germs agree by density of the common smooth core and continuity. Consequently the derivative of the actual identity slice is literally `C.linearization`, at the original weight.

The generic comparison does not assume target differentiability or target surjectivity. Those properties follow from equality of germs with the original certified section. The argument does not infer a closed range from dense image, invert the existing one-way chart-to-selection implication, or replace a weight by a smaller one.

### Joint-section regularity retains one function

`ConstructedIdentity.lean` combines the produced section with the exact derivative comparison. `RegularIdentityMovingSection` retains one `sectionMap` throughout its smoothness, physical residual, zero, coefficient provenance, and joint-derivative fields. Its state-derivative equality and surjectivity hold for every relative Hilbert parameter.

The state operator in the joint differential is first supplied by the actual main section theorem. The proof identifies it with `C.linearization` using the fixed-slice derivative and the proven operator equality. This explicitly preserves the state column of the joint derivative; the geometric neck derivative is not substituted for it.

### Arbitrary native solutions and retained selections

`RetainedProfileConstructedIdentity` quantifies over complete Hamiltonian chords and arbitrary native identity continuation strips with their constant starting lower and upper supports. Its proof passes `identityToStrip u` to the original cylindrical all-strip regularity. That conversion retains the complete map, both ordered endpoint paths, boundary conditions, smoothness, equation, and finite energy. It imposes no index or nonstationarity condition.

`LevelConstructedIdentityFaceRegularity` then extracts the original certificate `C` once and retains its exact weight certificate and onto linearization alongside the constructed identity section property. The original form's nondegeneracy and the retained datum's zero Hamiltonian are discharged in the implementation. They are not new action hypotheses.

The outgoing selected profile uses `S.outSelect s b`. The incoming selected profile uses `S.inSelect s hs b` exactly when `edge ∉ s`. The empty stage is allowed. The final packet theorem invokes the original packet/member selector once, retains the complete original tuple, and appends the constructed identity property for those same witnesses and stage parameters. Its positive weight is the same `δ` throughout.

The generic constructed property is universal in the supplied test window, direction, comparison families, their two retained member parameters, and the relative parameter. Thus it can be instantiated with the already selected comparison pair and parameters, using the original buffered window and the matching starting profile. No new continuation-map selection is performed. The stationary-track identities at neck zero belong to the unchanged parameter-data input.

## Precise section-choice boundary

This contribution constructs the actual identity-neighborhood joint section on the cylindrical certificate's prescribed reference. This supplies the producer that was explicitly missing from the second source checkpoint.

It does not prove that an independently preselected chart from another constructor is this chart. The reviewed latest PR #173 head, `cdce14e4c799e9612f29cf095e6f989f68a40e2d`, still chooses its own reference in the active `MovingAttachment` producer. Its supplied-reference producer remains research outside its active manifest. No theorem from that research is imported here, and no arbitrary-reference chart comparison is silently assumed.

Downstream use must retain the concrete section supplied here at the identity face, or supply an actual chart comparison if a different reference has already been fixed. This is the explicit witness discipline of the constructive proof. The contribution does not claim completion of the separate global parameter-sections action, its arbitrary finite-neck atlas, or its full native-zero recovery obligations.

## Manifest, audit, and peer isolation

The one-action contribution manifest lists exactly nineteen implementation roots and the one audit root. A separate comment-aware source inventory found exactly 104 required public heads: 77 theorems, 23 definitions, two structures, and their two constructors. Every source-declared head matches the name, original module, and declaration kind in both `public-inventory.json` and the audit's required array. No head, origin, or definition expansion was missing or extra.

The audit directly imports all nineteen origins publicly and with `import all`. It checks actual module ownership, public export, declaration kind, closed elaborated types, complete type rendering, and expanded bodies for all 23 definitions. The two constructor types expose all fields of the record contracts. Its actual-origin pass enumerates private and compiler-generated declarations as well and recursively rejects axioms outside `propext`, `Classical.choice`, and `Quot.sound`. These are checks present in source; they have not yet produced accepted compiler evidence.

The reviewed PR has 26 changed paths. Its Lean changes are exactly the nineteen owned implementation files and their audit, all under `JainFirst/Unconditional/RelativeIdentityRegularity/`. The remaining changes are the unique contribution manifest and owned validation documents. No peer source, manuscript, blueprint record, prerequisite list, frozen layout, or build-policy file is changed.

## Paper fidelity and disposition

The [paper's comparison passage](https://github.com/gexahedron/unit-vector-flows-lean/blob/99ae00ecf6872b896f9d9d12d65937608ecb4f66/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex) states that the round-trip boundary is stationary and the relative Hamiltonian vanishes at zero neck, while the selected comparison parameters remain fixed. It also retains the entire selected almost complex structure, including the possibly nonsplit central region, and differentiates the Hamiltonian in source coordinates with the neck fixed. The inspected construction follows those statements. No manuscript amendment is indicated.

No mathematical defect or undisclosed analytic hypothesis was found in the reviewed producer and integration sources. The constructive identity-face argument now has a concrete same-reference section producer and an all-native selected consumer. Full acceptance still requires fresh compilation of the exact owned roots, the compiled exhaustive audit, and review of the resulting evidence. Until then the action remains Open.
