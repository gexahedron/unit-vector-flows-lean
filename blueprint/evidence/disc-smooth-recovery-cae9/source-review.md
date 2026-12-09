# Independent original-contract and manuscript source review

Action: `face-pregluing--disc-coherent-smooth-recovery`.

Reviewer: independent `correction_bound_audit` subagent, 9 December 2026.

**Result: the reviewed mathematical source and public contract pass this source review. Fresh compiler, executable axiom-audit, and original-artifact acceptance are pending. This document does not accept or promote the blueprint action.**

The reviewer did not implement or edit any proof source. This review covers the files and hashes below, not any later revision. It was made by reading the actual public statements, proof bodies, relevant retained-W definitions, source/target transports, existing weak regularity engine, and manuscript. No compiler result is inferred from source inspection or from a checked-in `#print axioms` expectation.

## Original contract

The original action requires smoothness on the closed strip, both boundary lines included, of the literal tube maps of the same coherent disc correction family. The predecessor constructs that family; this action must not assume a native strip or unknown-solution smoothness, replace W, change its completion, or choose different zeros.

The contribution proves the stronger pointwise implication for **every** regional zero of the original measured W, at every positive scale. The two family consumers specialize that implication to arbitrarily supplied original state families using only their actual region and zero clauses. They do not construct a coherent family, claim uniqueness or continuity, or establish uniform inverse or correction estimates.

All ordinary stages are universally quantified, including the empty stage. The local-S consumer quantifies the original full chord carrier, both sides, and the original face fibre. Node assignments and state families are supplied once before specializing the scale. The states, equations and physical maps in the conclusion are literally the supplied ones.

The conclusion is `ContMDiffOn ... (stripMap (Q.map d)) Floer.closedStrip`, meaning smoothness on the uncompactified longitudinal strip R x [0,1]. It does not assert smoothness at the longitudinal endpoints of the compactified square. The same complete compactified endpoint paths are retained by the existing Q, and the ordinary core theorem also reads them back explicitly.

## New ordinary/base argument

1. `ordinary_full_coefficientDomain` derives the full existing fibre-ball coefficient domain from the native tube's own invertible vertical frame. The actual sphere-product inclusion has isometric, hence injective, tangent derivative. The established vertical derivative identity therefore makes the finite physical vertical derivative injective. The literal ambient tube identity gives membership in the original sphere-product normalization domain. No `PhysicalDomains` assumption or smaller radius is needed for this fixed-scale local regularity argument.
2. `ordinary_offShell_jet_smooth` uses the actual smooth geometric centre and its retained spatial transport. The centre is permitted to be off the Hamiltonian equation. Its smoothness is geometric data of the published preglue, not a smoothness assumption on the unknown correction. The closed-strip unique-differentiability theorem gives smoothness of its first-jet feature map, including the boundary lines.
3. `ordinary_native_pair_geometry` obtains smooth principal and zeroth-order coefficients on the same full tube ball and proves their equality to the actual paired Hamiltonian residual. The Hamiltonian equality is explicit; no zero-Hamiltonian or stationary replacement is used.
4. `ordinary_native_physicalReadout` retains the same feature map and literal physical tube formula. Its coordinate readout inverse follows from the actual vertical derivative and its Gram left inverse, rather than assuming regularity of the correction.
5. `ordinary_native_tube_zero_regular` converts the actual weighted weak paired equation to the original weak Cauchy--Riemann equation. It applies the existing `completedWeakZero_regular` theorem with both genuine embedded Lagrangian boundary branes and their half-dimension identities. That theorem separately derives interior and both boundary regularity, then the actual coordinate representative and classical residual.
6. `actual_ordinary_measured_zero_regular` uses exactly `Q.sourceEquiv.symm d`. The equation-zero equivalence gives native section zero, and `Q.native.weak_section` supplies the weak residual. The original boundary conditions come from `Q.map_original_boundary`. The plane equality and HEq transport only identify the same retained tube across its dependent plane-field type. They do not select a new chart or change the completed state.

`StageWeight G phi P delta` is an inherited selected-data requirement. It supplies positive delta (the weak engine needs only nonnegativity) and the original Hamiltonian identity through `retainedNativeDiscAxes_hamiltonian`. The latter explicitly treats the empty stage using the base axes; its nonempty-stage branch uses the actual ordinary height identity. No `stage != empty` or nonempty-dart premise occurs in the new recovery statements.

## Existing local-S contribution and public consumers

The local-S bootstrap is reused unchanged from `CompletedTrineFaceWMeasuredZeroRegularity.lean`, theorem `RetainedJointOriginalDiscW.actual_trine_measured_zero_regular`. Its prior author is credited in `Main.lean`. It retains the measured/native state, physical map, raw jets, both original branes and complete chord paths. Its proof invokes genuine weak elliptic regularity and assumes neither an inverse nor a smooth/native zero.

`Main.lean` projects physical smoothness from the ordinary and local-S regularity results. `Consumer.lean` proves the exact same-map consequences for supplied ordinary and trine families, and includes an explicit empty-stage instance. The adapter's `epsilon_C` may be arbitrary because its conclusion quantifies existing positive scales bounded by it. This is a stronger implication; no existence conclusion is obtained by taking a vacuous scale range.

The source derives additional coordinate-jet and equation facts while proving smoothness, but this contribution does not promote the separate physical-equation, finite-energy, correction-existence, or inverse actions.

## Exhaustive audit source and manifest

The contribution manifest names six implementation roots, including the unchanged local-S root, and one audit root: seven fresh roots in total. The audit's six actual implementation origins match those six roots exactly.

The audit source requires 14 public heads: 12 theorems and two definitions. Every source-declared public mathematical head of the new files, plus the required reused local-S theorem, is listed. It checks each required head's actual module of origin, public availability, nonprivate status, and declaration kind. It rejects repeated origins or required heads and requires direct public and import-all imports for each origin.

Every constant with one of those actual module origins is then enumerated from the nonexporting environment, including private and generated declarations. Each receives recursive `collectAxioms` checking; only `propext`, `Classical.choice`, and `Quot.sound` are allowed. The audit emits declaration rows, origin summaries, and an overall summary. The contribution's current direct imports have no omitted new implementation origin. No declaration count or successful audit execution is asserted in this source review.

## Manuscript and inverse issue

The manuscript uses the usual smooth Floer strips and boundary gluing. The reviewed contribution supplies the local weak-to-smooth passage for the actual retained formalized disc preglue tube; its conclusion does not require a change to the manuscript.

A separate, pre-existing checked-in source, `DiscSpliceCutoffLongNeckOrdinaryWInverseAudit.lean`, states failure of a uniform measured right-inverse bound for the particular unsubtracted norm of the current W on an existing ordinary face with nonempty dart type. Its own scope explicitly excludes any conclusion that the paper's geometric gluing theorem fails. The reviewer found no matching accepted evidence/coordination entry and no exact module entry in the two inspected recovered artifact inventories. It is therefore recorded here only as a **pre-existing source-level obstruction whose executable acceptance was not established in this review**.

That issue concerns uniform inverse estimates and the construction of corrections. It is not used by the reviewed smoothness proofs, which hold for every regional zero without asserting that such zeros exist. No manuscript edit or new verified obstruction claim follows from this review.

## Acceptance boundary

After the required fresh compiler, exhaustive audit and independent original-artifact checks succeed on these exact sources, the original action can be considered for **Conditional** acceptance on the unchanged coherent-correction-family predecessor. It must not be reported as unconditional correction construction, a native-strip existence theorem, or a uniform gluing theorem. Until those checks and the repository's acceptance review occur, the original action remains Open.

## Source revision review before hosted compilation

The reviewer re-read the full three ordinary implementation files after the local elaboration-oriented repairs. The new explicit import of `BlockF2TraceBound` exposes its existing private `uniqueDiffOn_closedStrip` proof through `import all`; it does not add a regularity premise. Omitting the unused `Fintype V` and `DecidableEq E` instances from the off-shell jet theorem changes neither its conclusion nor its proof of the required geometric smoothness. The explicit original brane/plane imports in `OrdinaryCore` retain the same ambient and boundary geometry.

The local plane transport in `Ordinary` now first abstracts both plane fields and their equality. Equality induction produces a tube with the target plane type together with `HEq` to the original tube and literal equality of their compact-tube maps. Composing that equality with the existing W tube identification and then applying `NativeOrdinaryTubeZeroRegularity.of_heq` recovers regularity of the original tube. No new tube is selected geometrically, no state is changed, and no new assumption is added to the public theorem.

These are source-reviewed repairs only. Local compiler processes were terminated without producing usable proof diagnostics; an earlier hosted draft and any subsequent hosted revision must be distinguished by exact source hashes. This review makes no successful compilation claim for either revision. The fingerprints below identify the latest re-reviewed draft. Later proof changes require another source review before artifact acceptance.

## Reviewed source fingerprints

| File | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/DiscSmoothRecovery/OrdinaryGeometry.lean` | `9efb11e55d52268c30bae80ac5601369d477cf8aea293ef5fe3c59623e1410d8` |
| `JainFirst/Unconditional/DiscSmoothRecovery/OrdinaryCore.lean` | `0ab26f769482ba498b68e0b9629e5baa7e983953513ebdd8e4cc71a6be4e29b0` |
| `JainFirst/Unconditional/DiscSmoothRecovery/Ordinary.lean` | `d470f133a1a2000f1ed540604719b32f80a2e4c68a85bc82317c188dbbe2429d` |
| `JainFirst/Unconditional/DiscNonlinear/CompletedTrineFaceWMeasuredZeroRegularity.lean` | `d10e52b075c55867dddc870ccc67db2579749e8337ebaf17624c6a1bd7991e77` |
| `JainFirst/Unconditional/DiscSmoothRecovery/Main.lean` | `b65f22b05682c410fa97e58832085cb225663617043d0c25419dcd21f07e5da9` |
| `JainFirst/Unconditional/DiscSmoothRecovery/Consumer.lean` | `55b198dac940a184ca7f9d2f19474174f306f0846b71d608339465502298e319` |
| `JainFirst/Unconditional/DiscSmoothRecovery/Audit.lean` | `62f1292f0d1a3bb97086e0294d892a5203544931d377e0ef7302987372c6f166` |
| `ci/lean/contributions/disc-smooth-recovery-20261209-cae9.json` | `b4345af163dd71ab5b4813b42dc30592f91d212f1d58a51ae1c6ec257126c1fb` |
| `blueprint/evidence/disc-smooth-recovery-cae9/original-action.json` | `54ac92d1b7a86148900c5bc6cf0e414993574888fd10f82d46fc774db84ae5d6` |
