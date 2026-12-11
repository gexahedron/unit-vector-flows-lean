# Independent review: direct equation and finite-energy consumer use

Reviewer: `/root/disc_consequence_referee`. Date: 2026-12-10. Scope: the eight-cut candidate on baseline `1d8a17ec916043f8c7684540c8d99a6339b47725`, with 763 actions and status counts 615 Formalized / 138 Open / 10 Conditional. This is a source/contract review and an independent prerequisite simulation. No canonical graph, source, layout or builder was edited or invoked; no compiler, models, agents, copies or jobs were used.

**Verdict: APPROVE the source-level inlining and the minimal rewires below.** Neither finite original energy nor the physical equation is omitted. At the two earlier consumers their already checked implications can be applied directly to the same C/smooth states; no additional geometric statement or native family has to be proved. The two Conditional application records remain active and unchanged, with the original finite-energy result explicitly used at native nonstationary quotient formation in disc injectivity.

## Exact minimal direct prerequisites

Subject to the unchanged transitive prerequisites already present in this candidate:

| Consumer | Direct `needs` |
|---|---|
| `collar-coverage--disc-class-addition` | `face-pregluing--disc-coherent-smooth-recovery` |
| `collar-coverage--disc-physical-jets` | `face-pregluing--disc-coherent-physical-equation` |
| `collar-coverage--disc-injectivity` | `collar-coverage--disc-class-addition`, `collar-coverage--disc-physical-jets`, `face-pregluing--disc-coherent-finite-energy` |

The smooth-recovery action already has the same C and physical-coefficient realization as inputs. Its ancestors already retain the original W, StageWeight/positive delta, complete carriers, frame/value control and original disc-face-index construction. The physical-equation action already has C and that same smooth recovery as prerequisites. Thus the table does not remove any unfinished analytic hypothesis or original class-neighborhood input.

## Actual checked source implications

### Physical equation from the same C and physical smoothness

For an ordinary stage, use `DiscPhysicalEquation.ordinary_regional_zero_equation` at `JainFirst/Unconditional/DiscPhysicalEquation/Ordinary.lean:43`. Its premises are exactly:

- the same retained W and original StageWeight;
- an arbitrary ordinary stage s, including the empty stage;
- the original face, fixed node, positive scale and original measured state d;
- d in the actual region, the actual measured equation equal to zero;
- closed-strip smoothness of that literal physical map.

It returns the original `stripResidual (P.data s)` equal to zero pointwise on the open strip. It assumes no native Strip, coordinate smoothness, energy result, replacement state or independent physical-map readback. Its proof derives coordinate smoothness and the weak-to-physical equation internally.

This is the exact pointwise theorem used by `DiscPhysicalEquation.Consumer.original_ordinary_correction_maps_equation` at `Consumer.lean:45`. That higher wrapper quantifies over all stages with one supplied scale, whereas the blueprint C is per datum. Calling the pointwise theorem avoids assuming that an all-stage family at a common scale has already been bundled. If the higher wrapper is preferred, the finitely many original stage scale ranges can be restricted to their common minimum without changing C, but that extra packaging is unnecessary.

For local S, `DiscPhysicalEquation.localS_regional_zero_equation` at `Trine.lean:38` uses the same W, full chord, side, original face, node, scale, region and measured zero. Its equation conclusion is for that identical map. `Consumer.original_trine_correction_maps_equation` at line 71 is its family wrapper. No new smoothness or energy assumption is needed for this implication; retaining the original smooth-recovery prerequisite in the graph preserves the common native construction.

### Finite original energy from that same map

`DiscFiniteEnergy.ordinaryFamily_finiteEnergy` at `JainFirst/Unconditional/DiscFiniteEnergy/Consumer.lean:48` is explicitly **per ordinary stage and supplied datum**. It accepts the same W, StageWeight, stage, supplied scale, fixed node assignment, and original state family, with regionality, physical smoothness and the original physical equation. It returns integrability of the original `stripDensity (P.data s)` for every face and scale in that same family.

`DiscFiniteEnergy.OrdinaryStateFamily` at `Family.lean:66` contains only the supplied measured states in their exact W sources. It neither assumes nor selects finite energy or a native Strip. Hence the family view of C is obtained by projection/forgetting, with no choice of new zeros.

For local S, `trineFamily_finiteEnergy` at `Consumer.lean:77` uses the same original state family, scale, fixed nodes, regionality and zeros, with the original positive height below pi. It returns finite original strip energy on the identical maps. Its `TrineStateFamily` is the analogous unchanged supplied-state view (`Family.lean:72`).

Thus at class addition one can first apply the physical-equation theorem directly to C's smooth regional zeros, then the finite-energy theorem, then the already reviewed `Strip.mk` constructor and smoothing/class-neighborhood deductions. At physical jets the physical-equation application remains an explicit graph prerequisite, so only the checked finite-energy implication is applied directly.

These implications introduce no threshold beyond C's original supplied scale range. Any common small threshold used by subsequent smoothing/class surgery remains the earlier finite-carrier minimum. They do not prove the still Open smooth-recovery or C-existence statements.

## Same native object and the later explicit finite-energy input

At each face/scale, all these calls preserve W, C, original positive weight, full chords, attaching node, representative and literal continuous tube map. Native membership uses exactly that map, its original ends/branes, supplied smoothness, pointwise equation and finite-energy proof. All fields of `Floer.Strip` after its map are propositions. Therefore using a directly instantiated proof earlier and the explicit finite-energy application later cannot select a different native strip or alter its class; proof irrelevance or `Strip` map extensionality identifies the records.

At disc injectivity the original nonstationary translation quotient requires an actual finite-energy native strip. The finite-energy application is therefore an explicit legitimate input there, and was already its ancestor before the rewire. This is not a new unrelated input added merely to retain an unused statement. Both the equation and finite-energy records retain their original Conditional status and exact original contract. No generic source theorem is promoted or replaced by an interface assumption.

## Independent graph simulation

My own `check_direct_consumer_rewire.py` reads the current candidate and simulates only the three changes in the table; it does not invoke an author migration, builder or layout engine. `direct-consumer-rewire.json` records PASS:

- all 763 actions and every status are unchanged;
- both Conditional records are complete-record identical;
- every prior Open prerequisite of **every** node remains a prerequisite;
- the only removed ancestor relations are the two checked application results at class addition, and the checked finite-energy application result at physical jets;
- their C/smooth/coefficient/value/frame/class-index prerequisites all remain;
- the graph is a DAG and exactly the target prerequisite closure;
- finite energy is directly retained at disc injectivity.

There is no reason to preserve the obsolete direct arrows to those checked application records at the two upstream consumers when their exact source implications are used directly. No mathematical claim is weakened, and no new Open task is needed. This source-level dependency account is independent of the motivation from frozen-panel ordering; no layout change or hidden-edge device is part of it.

## Existing evidence binding and implementation notes

The physical-equation original-contract acceptance is `blueprint/evidence/disc-physical-equation-1da18/contract-acceptance.json`, accepted original producer run 48289869307 and receiver run 48293923493. I verified all seven of its recorded owned source hashes against the current files, including the pointwise and family consumer modules.

The finite-energy authority is `blueprint/evidence/disc-finite-energy-400c/verification.json`, proof commit `6175012ae6b01fb52804d20e94477d6dfb6109e8`. The current Consumer, Family and OrdinaryEnergy files are byte-identical to that proof commit. The neighboring `direct-consumer-source-bindings.json` records these checks. This is existing-source reuse, not a fresh compiler or exhaustive-origin acceptance.

For the revised class-addition source review, cite the pointwise ordinary/local-S equation heads and both finite-energy family heads, with the same-C regional-zero and physical-smoothness hypotheses stated explicitly. At physical jets cite the direct finite-energy family heads. Keep the two original Conditional nodes and their evidence unchanged. Update the revised consumers' source-review digests and evidence wording so that the source application is explicit; do not describe an already checked implication as a new missing equation/energy estimate.
