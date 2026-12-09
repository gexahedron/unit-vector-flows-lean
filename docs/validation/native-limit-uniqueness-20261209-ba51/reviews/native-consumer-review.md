# Independent contract review: actual nativeConv consumer and paper families

Reviewer: /root/paper_audit. This is a source-level mathematical/type-contract review of parent-authored Consumer and FamilyConsumers against the literal existing Gluing.nativeConv and FibreConvergence APIs. It does not assert compilation or recursive-axiom acceptance. The reviewer-authored disc source-lift helpers have a separate independent review by /root/claims_audit.

## Exact reviewed sources

- `JainFirst/Unconditional/NativeLimitUniqueness/Consumer.lean`: SHA256 `f06ce93a3341d50297cac920e303e96090811a83e74ffd403dd29e3d9b20d43e`.
- `JainFirst/Unconditional/NativeLimitUniqueness/FamilyConsumers.lean`: SHA256 `99f3afc055b9c0cea704e0f3758e208c1128c31a42669ae05247e5cd1d4386e1`.
- `JainFirst/Unconditional/Gluing/CollarAcceptance.lean`: SHA256 `35d2917f6fd279dd8cfe390fed5d8527a94f6352127e2739827509db30ab1767`.
- `JainFirst/Unconditional/Extraction/FaceAssembly.lean`: SHA256 `0c68f3d55fcb2619606f2f2f9f89f0ab4caeae08618cde9700fa0aba4c134d27`.
- `JainFirst/Unconditional/DiscFaceBuildings/Main.lean`: SHA256 `4af884d41fd9bb48406023717ce533725b13400f8e996f0b544c51717e3ca3b9`.

## Finding

No substantive contract weakening or mathematical gap was found. The new consumer closes the specific source-lift distinction identified in the earlier endpoint-only review: nativeConv may choose two different configuration sequences, and this proof compares both supplied sequences through their pointwise equality in the original moduli quotient.

## Literal consumer mapping

CollarAcceptance.nativeConv is the existential of an actual configuration sequence u, its pointwise quotient equality to the supplied one-dimensional moduli sequence seq, and FullConverges of u to the assigned original full building. Consumer.nativeConv_unique destructs both such existentials independently. The equality hpoint(n) is exactly hu(n) followed by the inverse of hu′(n), so it concerns the same input seq and does not assume the lifts coincide. It then invokes assembled_unary_fullConverges_unique_lifts on those actual u and u′.

The conclusion has precisely the fourth conjunct of Gluing.FibreConvergence: for every original seq, c, c′, nativeConv seq c and nativeConv seq c′ imply c=c′. No extraction, quotient-lift invariance of arbitrary FullBuilding convergence, Hausdorffness, or preexisting limit-uniqueness premise is supplied. This establishes only that uniqueness conjunct; face finiteness, Lindelöfness, interior identity, class energy bound, interior closure, and collars remain separate requirements.

## Exhaustive endpoint cases

| First target | Second target | Actual comparison |
| --- | --- | --- |
| Interior | Interior | U1 for two native lifts, then exact moduli equality |
| Interior | Positive broken | Transport second broken reading; U2 contradiction |
| Interior | Disc | Transport second disc reading; positive interior mass contradiction |
| Positive broken | Interior | The previous positive case with both supplied lifts reversed |
| Disc | Interior | The previous disc case with both supplied lifts reversed |
| Positive broken | Positive broken | Ordered U3 with complete intermediate chord and both native rigid quotients |
| Positive broken | Disc | Actual outer nonstationary profile against transported disc exhaustion |
| Disc | Positive broken | The previous mixed case with both supplied lifts reversed |
| Disc | Disc | Actual termwise source translation, same-side positive affine comparison, original marked quotient equality |

The sum-type splits expose all nine ordered cases. Reversed cases explicitly reverse hpoint, preserving the direction of actual source translation. The disc/disc branch obtains input=output from the actual stationary face before transporting the dependent chord fibre. It identifies the original face values, then the original class-stratified subtype, rather than a coarser energy or Maslov quotient.

## No Nonempty loophole

UnaryNativeLimitUniqueness has no caller-supplied Nonempty FullBuilding premise. The given infinite moduli sequence itself supplies a real point seq(0); its existing positive-arity interiorBuilding is an actual witness of nonemptiness. The proof introduces exactly that instance. Empty one-dimensional carriers simply admit no such sequence. The direct API corollary has the ambient instance needed to express assembledFaceBuildings, but is obtained from the closed contract. Moreover, the positive-arity branch is explicitly rewritten by interiorMap_of_pos, so the arbitrary arity-zero fallback is never used. Proof irrelevance identifies the instance proofs without introducing a target choice.

## Exact paper-family geometry

FamilyConsumers.stage_nativeConv_uniqueness uses P.data(s), the original Stage.geometry G φ P s, its original boundary structure/Maslov data, and the original stage_inputs and componentStable proofs. Its direct theorem explicitly names assembledFaceBuildings with the published stageDiscFaceBuilding G φ P s. That published assignment is definitionally discFaceBuilding with the same stage_inputs. The result is quantified over every stage s, including the empty stage; the base result is exactly that specialization.

The trine theorem similarly retains the supplied family F and Hilbert parameter aL, F.data(aL), the original Trine.geometry, globalTrine/globalEquators full Hamiltonian chord fibre, and the published trineDiscFaceBuilding F aL. Both family proofs discharge the compact physical-mass interface, symplectic form, finite-dimensional embedding/immersion, two-point charts, component stability, native disc inputs and positive Maslov-two area from the original concrete geometry. No new analytic assumption is added to either closed family contract.

Every public direct theorem retains arbitrary complete input/output Hamiltonian chords, the original one-dimensional moduli sequence, and the full NativeInterface.RelativeClass B used by the original StableCompactification carrier. Neither source sequence nor target is replaced by a coarser invariant.

## Remaining acceptance boundary

The mathematics and source interfaces fit the intended paper boundary list and the actual nativeConv uniqueness consumer. No manuscript correction is indicated by this extension. Compilation of all native adapters and these consumers, actual-origin exhaustive auditing, recursive-axiom validation, and exact final-source build evidence remain necessary before the action can be marked accepted. This result still does not assert uniqueness of arbitrary full buildings outside the designated canonical range, nor complete compactification/extraction/collar acceptance.

## Section-hypothesis and convention documentation refresh

Reviewed the targeted `include` commands in Assembly and Consumer: the physical mass, symplectic/embedding/chart, distinct-label and (only where used) monotone-area inputs are the same intended generic premises already described above. These commands retain proof-only section hypotheses in the actual declarations under Lean’s module semantics; they introduce no new mathematical assumption in the closed stage/base/trine contracts. The interior-versus-face exclusion correctly does not gain an unused area premise. The FamilyConsumers documentation now explicitly records paper x→y as native input=y/output=x for the same map and oriented class. Existing stage/trine transpose and boundary-class bridges justify this convention; no manuscript correction is needed.

## Family dependency reduction

Independently compared the latest Main and FamilyConsumers proof changes with the published DiscNativeConvergence.Families.stage_area and trine_area. The four inline case proofs are exactly those published proofs: the graph-vertex and graph-stage native Maslov-area identities for the two Option cases, and the original trine native boundary-area identity for each Bool case. The unnecessary broad Families import is replaced by the direct accepted geometry/area/chart imports. No theorem statement, retained P/F datum, full chord, relative-class stratum, designated building assignment or closed-contract premise changes. No new module or public theorem is introduced; the contribution remains 28 implementation origins and 114 required public heads. Source/native consumer compilation remains a separate gate.
