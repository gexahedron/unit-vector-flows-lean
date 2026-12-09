# Original-contract and audit-source review at 51e49d24

Date: 2026-12-09  
Reviewer: paper_review.  
Exact reviewed head: `51e49d24ecccd52574698a52f4e85145214fe64a`  
Exact reviewed tree: `5abc929e706cf91993bdd70e8271b887e76384a9`  
Original implementation reference: `a85dae74dca74188be2acc09288f8dc205b528cc`.

## Source-review verdict and independence

The published source remains faithful to the original finite-energy action and its manuscript role. No mathematical mismatch or concrete Paper/Audit source defect was identified. No manuscript amendment is indicated by this contribution.

This is the original-contract and source-audit review before inspection of a successful run's complete raw types, contract bodies and provenance. The scoped run assigned to this head is `48325027182/1`; this document asserts no successful compiler or receiver result.

Authorship disclosure: paper_review authored the original FramedEnergy, Compact and Moving implementations. Those files and the subsequent fixes were independently reviewed by gap_review. This report independently reviews the parent-authored Paper/Audit assembly and gap_review's Preglue components, verifies all published repairs against the original contracts, and records the existing cross-review coverage. Final acceptance must include the actual successful raw outputs.

## Exact current source inventory

| File under `JainFirst/Unconditional/ContinuationFiniteEnergy/` | SHA256 |
| --- | --- |
| `FramedEnergy.lean` | `334778ff209113dd6d306f4b5a15df666db894a7d616b75f2aa04494e978a4e2` |
| `PreglueLp.lean` | `76e8fc9b30d574361fb1e4ed0c919831bc0f296b4493ac48fda8ea07ec7edf6e` |
| `PreglueComponents.lean` | `ddaf47bdc4c058bac26b15c406b035fe35d3eb950967baf7c664811613558774` |
| `Compact.lean` | `2d44b4330bbd8e37fd7972d57c77d300b8d62e653f1f2a921114d9a7cb4189fa` |
| `Moving.lean` | `4201a64293f6a958095d80bb407d95c1a3e3ada085cf6ea14dd1af1c5cde805f` |
| `Paper.lean` | `695807494c2e6006923b63d31ae59aab023561c6feaecf1aec3711496666ad71` |
| `Audit.lean` | `b24bb57dde9a77f8f915be8e80ca18f7b011903943c8ec461e65be1389088d79` |

These hashes were independently recomputed from immutable GitHub source at the reviewed head.

The current exporter is `b863fb6da4f79149a83525fe50590b1d8aa392eec0ea49999849ba6afb06e73f`. The activated scoped workflow remains `495f705a292596ac96228977745b593c63961497bfc7822881ec3fd38092b125`. The separately reviewed frozen local verifier remains `f4676a9f94a130f27e01475ce3cd4bf315f008f14737ad35f5f8aa3781258561`. Its eventual current specification must pin this head/tree, run and source inventory.

## Every source change since the original implementation

The immutable GitHub comparison from a85 to this head lists exactly four modified Lean files. PreglueComponents, Paper and Audit are byte-identical to their original versions. The remaining additions are scoped build/evidence controls and saved diagnostic evidence.

| File | Repair | Mathematical effect |
| --- | --- | --- |
| FramedEnergy | One-command omission of unused `FiniteDimensional ℝ Amb` from the longitudinal helper | Removes an unused helper assumption. Both energy theorems retain their original hypotheses and proofs. |
| PreglueLp | One-command omission of unused `NormedSpace ℝ A` from exterior agreement; explicit `Function.comp_def` in the positive-tail simplification | The norm/measure lemma needs no scalar action. The positive tail still uses the literal original shift by `-R`. |
| Compact | Introduce through `hR`, reduce the fixed `let S`, then introduce the actual state | Corrects introduction order. The contract, retained frame, region, equation and conclusion are unchanged. |
| Moving | Spell out the exact model and target in section-variable declarations; use the same fixed-`S` reduction in both wrapper branches | Resolves notation hygiene while retaining the complex plane, both designated sphere factors, the complete remaining sphere product and original direction. |

No repair changes a physical map, density, equation, weight, frame, threshold, radius, boundary track, phase or endpoint. No repair disables warnings or changes the common fresh-build/audit gates. Each repair responds to saved authenticated compiler diagnostics and has been cross-reviewed.

## Original action and its three prerequisites

The original action remains:

> For the coherent continuation correction family already chosen by the preceding construction, every allowed breaking and admitted neck has integrable original continuation energy density along its literal restored corrected map.

The original `needs` remain exactly:

1. `continuation-maps--breaking-coherent-corrections`
2. `continuation-maps--breaking-smooth-recovery`
3. `continuation-maps--breaking-physical-equation`

The blueprint statement and dependencies are unchanged in the reviewed branch. Its source file `blueprint/milestones.json` has SHA256 `a5d308abdced5779e468df1a83e0fa9bf18c9fd724f8b85ef1b95fd888aa5a5f`.

The application to that same coherent family uses exactly the information those prerequisites provide. Its selected correction lies in the original coordinate region; smooth recovery gives closed-strip smoothness of that literal map; physical-equation recovery gives the original pointwise equation of the same continuation datum. The regional energy theorem then applies directly to the selected correction.

The energy property is proved for every supplied retained frame family and every state in its full original region. This stronger quantification covers a chosen coherent refinement without choosing a new family, inverse, zero, phase or threshold. There is no need to manufacture a second coherent-family record merely to apply a universally quantified result.

The contribution does not construct the coherent zeros or prove their smoothness or equation. Those prerequisites retain their mathematical role in the full Jain proof.

## Analytic implication and absence of circular energy premises

The proof passes through actual longitudinal L2 estimates:

1. Original rate suppliers and complete chord-limit theorems yield end jets for the genuine component strips and the actual outer chord paths.
2. The literal preglue equals those components on its two exterior regions, with the original longitudinal shifts. The finite middle region is controlled by smoothness and compactness.
3. At the same positive weight, the original completed correction and its first derivative give the longitudinal L2 estimate for the actual physical map. Its coordinate smoothness is derived from physical smoothness through the same retained tube/readout.
4. The original physical equation and original exact-end continuation datum convert that estimate into integrability of `continuationDensity` on `Floer.openStrip`.

The preglue is allowed to be off shell. No equation for it, desired-map finite energy, desired-map native-strip membership or replacement solution-centered chart is introduced.

The generic finite-energy theorem obtains a smooth ambient normalization from the actual embedding. The compact and moving consumers discharge the preglue L2 estimate internally from the original rates, levels and collars. The final paper theorem has no extra center-energy, target-energy or target-compactness premise.

## All nine original paper families

`PaperFiniteEnergy` and `paperFiniteEnergy` were checked against the existing `RetainedPaperFrames`, `PaperRateSuppliers` and `PaperLimitLevelsComplete` case splits.

| Original constructor | Energy consumer |
| --- | --- |
| ordinary | Same member's compact retained frames |
| compactPhysical | Same member's compact retained frames |
| compactFinal | Same member's compact retained frames and final endpoints |
| ordinaryToIncoming | Same ordered compact endpoint data |
| incomingToOrdinary | Same reverse ordered compact endpoint data |
| selectedCompact | Same selected pair and compact member |
| ordinaryToSelectedIncoming | Same ordinary/selected ordered endpoints |
| selectedIncomingToOrdinary | Same selected/ordinary ordered endpoints |
| selectedMoving | Same moving member, full target, buffered window and arbitrary `forward` |

Both signs of breaking are quantified by each consumer. The original rate supplier is intentionally independent of the family member; the limit-level theorem is specialized to the very same member `b` or `c`. Compact exact collars come from that member's original family. Moving exact collars use its original moving lower track, fixed upper brane, original direction and stored collar clauses.

The arbitrary supplied `T` is retained throughout. `retainedPaperFiniteEnergy` is a corollary for the already named original frame choice. Neither theorem chooses new geometric witnesses to make the energy statement easier.

## Manuscript correspondence

The reviewed manuscript is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, SHA256 `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`.

Section 3 uses the Hamiltonian convention and continuation equation
`u_s + J_{s,t}(u_t - X_H) = 0`, then discusses the continuation energy identity, end behavior and energy control in continuation families. The formalized density/equation are the original repository versions of this same setup.

The present action supplies finite energy of corrected glued maps at that analytic step. Uniform fixed-index energy bounds, energy convergence/additivity, compactified moduli-space boundaries and chain-map identities remain distinct statements. The finite-energy implication is consistent with the paper's analytic argument and does not replace those stronger conclusions with a weaker assertion.

## Paper and Audit source inspection

No specific elaboration defect was found in the unchanged Paper source. In particular, its dependent nine-case match agrees with the existing frame/rate/limit-level definitions; there is no missing member argument to the rate suppliers; the moving arguments preserve the original buffered window and direction; and the captured-parameter declarations that caused Moving's earlier error are spelled explicitly in Paper's section context.

The unchanged Audit directly publicly imports and import-all loads all six implementation modules. It checks every required public head's actual module and declaration kind, renders complete public types and the three contract bodies, rejects open expressions and omission markers, and scans every actual-origin declaration including private/generated declarations. Recursive axioms are restricted to `propext`, `Classical.choice`, and `Quot.sound`.

The expected public inventory remains 24 heads: 21 theorems and three definitions in six origins. Its proof-type and contract-body rendering and actual-origin scan must still be confirmed in the real successful Audit log. Source inspection does not substitute for that execution.

## Required final raw review

After a successful producer, verify the artifact through the frozen scoped verifier with a newly reviewed specification for this exact head. Check the genuine run/attempt/artifact, actual PR merge and workflow source, complete current source/control snapshots, cache provenance, all seven fresh roots, owned facets/logs and stable inputs.

Then read the actual 24 complete public types and the three contract bodies against the original obligations above. Confirm the full actual-origin declaration/axiom rows and totals, not merely a successful build or a summary marker. Only that combined evidence supports the final action-status decision.

No proof source or manuscript was edited during this review.
