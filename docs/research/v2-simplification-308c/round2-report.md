# V2 simplification, round 2: reduce the work before reducing the tracker

**Date:** 9 December 2026. **Audited main:** `14389c1bebb71335e2ad8bbecb51409c475c9fc8`.
**Coordination:** [issue 161](https://github.com/gexahedron/unit-vector-flows-lean/issues/161).
**Status:** revised mathematical route, implemented adapters under validation, and an unapplied dependency proposal. This document does not assert completion of the geometric proof or of its Lean formalization.

## 1. The earlier Open count increased for a real reason

The user's objection was correct. The first proposed reduction was not yet evidence that less formalization remained. It removed many already-proved records and introduced new adapters, while broadening some comparison obligations. Describing the smaller total graph as a large reduction in unfinished work would have been misleading.

The complete first proposal is preserved in `blueprint-migration.json`; it was never applied to the active graph. Its arithmetic was:

| First proposal | Open records |
| --- | ---: |
| Original audited baseline | 174 |
| Remove 29 records, of which only three were Open | −3 |
| Add 21 records, all conservatively Open | +21 |
| Proposed result | **192** |

The other 26 retirements were 25 Proved records and one Conditional record. Even provisionally crediting twelve replacements to existing constructions or new algebra did not establish a net decrease in unfinished work. The initial coefficient proposal also introduced two genuine native adapters that were easy to overlook behind the existing localization algebra.

Round 2 keeps the original generic coefficient field, uses native carriers directly, removes a redundant compact-family construction, and implements the small remaining adapters. The accounting against the newer audited main is:

| Round 2 state | Total | Proved | Open | Conditional |
| --- | ---: | ---: | ---: | ---: |
| Active graph at the audited main | 791 | 608 | **172** | 11 |
| Revised proposal, with all eleven replacement records still Open | 779 | 589 | **180** | 10 |
| Hypothetical result after separate acceptance of all eight implemented replacements | 779 | 597 | **172** | 10 |

The last row is a conditional calculation, not an accepted status report. Eight replacement statements have source implementations; three still require geometric constructions. Fresh compiler checks, exhaustive axiom audits, and original-contract review are prerequisites to crediting those implementations. **The active graph has not been changed to the 180-Open proposal.** An intermediate count of 171 after acceptance omitted the independent outgoing-family attachment identified during review; it is superseded by this table.

The difference between the older 174-Open baseline and the newer 172-Open main is peer work, not a saving from this simplification. In particular, disc-slice preglue closeness became Proved, and breaking physical jets became Conditional with its original prerequisites retained.

The revised closure retires 23 original records: 19 Proved, three Open, and one Conditional. It restores six original proved generic-field records that the first proposal unnecessarily displaced. The three retired Open records are:

- `ordinary-low-dimensional-compactification--base-index-two-breaking`;
- `pair-square`;
- `pair-square--curved-identity`.

The last two are a parent and child in the same boundary construction. They are two tracker records, not two independent analytic problems removed.

The mathematical value of the route must therefore be assessed mainly by the **scope of the geometry it removes**. Even after all eight source candidates pass acceptance, the number of Open records would equal the current number. The proposal does not establish a numerical reduction in unfinished actions, and the extra compact comparison work must be weighed against the narrower ordinary-stage geometry.

## 2. The principal reduction: do not construct homology at every graph stage

For a linear count operator (d), use the explicit property

\[
\ker d\subseteq\operatorname{im}d.
\]

It says that every vector sent to zero is itself the image of another vector. When (d^2=0), this is the usual vanishing of homology. The inclusion still makes sense without square-zero, and that weaker statement is all the graph induction consumes.

At the initial vertex-product stage, the operator is zero on a nonzero vector space, so the inclusion fails. For a disjoint pair, the chord space is zero, so it holds. The proof transfers the inclusion backwards through the edge replacements and obtains a contradiction. This is the reason ordinary stages need not all be promoted to chain complexes.

For a triangular operator

\[
C(u,w)=(d_Uu+aw,d_Ww),\qquad d_Ua+ad_W=0,
\]

the elementary implication needed by the edge argument follows by choosing primitives in the two components. It does not use (d_U^2=0), (d_W^2=0), or (C^2=0). The source also proves the other two-of-three directions at this algebraic level.

Changing data still needs real geometric information. If

\[
Di=id,\qquad dp=pD,\qquad 1=pi+dh+hd,
\]

then the inclusion for (D) implies the inclusion for (d): for (dx=0), choose (Dy=ix), and compute (d(py+hx)=x). This requires only one of the two possible composition homotopies, but **two intertwining maps alone are insufficient**.

The endpoint witness retains the original `StageCounts`, including their complete finite strip carriers, original exponents and weights, and final-Hamiltonian condition. The auxiliary operators in `RetractedEdgeComparison` are generic algebraic data: the remaining geometric producer must instantiate them with the actual selected incoming and outgoing operators and counted comparisons. The algebra does not itself construct that native attachment. The generic final implication is already supplied by `jainFirstConjecture_of_retractedGenericFiniteCountWitnesses` in `RetractedFiniteStageCountEndpoint.lean`.

The four directions consumed by the proposed comparison remain explicit. In the source certificate, let (S,T) be the ordinary sphere and torus operators, (U,W) the auxiliary incoming sphere and torus operators, (O) the auxiliary outgoing operator, and (C) the triangular operator. `ChainRetract A B` transfers the property from (B) to (A). The exact required certificates are:

| Source certificate | Direction of the kernel–image implication |
| --- | --- |
| `ChainRetract U S` | (S\Rightarrow U) |
| `ChainRetract O S` | (S\Rightarrow O) |
| `ChainRetract C O` | (O\Rightarrow C) |
| `ChainRetract T W` | (W\Rightarrow T) |

The triangular implication combines the properties for (C,U) to obtain the one for (W). The chosen data may be independent. No equality of independently selected perturbations is assumed for free. `ChainRetract` is the existing Lean name; the report and paper use its displayed operator identities without imposing square-zero.

### Which analytic work actually narrows

The proposal restricts the ordinary self-ended index-two boundary calculation to one local vertex datum and one diagonal entry. Cross-block identities and the continuation identities still require their own regularity, energy, compactness, breaking and gluing statements. Their relevant low-dimensional spaces exclude disc bubbles by index, so they do not need collars for the excluded disc faces.

The first proposal identified 38 Open ordinary boundary/gluing records whose domains could be narrowed. On the newer main, 37 of them remain Open; the peer-proved disc-preglue-closeness record is preserved verbatim. The proposal also broadens 73 Open homotopy records to include compact fixed-boundary comparisons as well as the existing moving comparisons, with additional endpoint and analytic attachments recorded separately. Those 73 are **a cost**, not 73 reductions or an exhaustive inventory of added scope. Shared generic proofs may cover the two cases, but each native specialization must be supplied with the same retained weights, endpoints and operators. The accompanying accounting and independent review preserve this distinction; no percentage or person-hour saving is asserted.

## 3. Remove the unnecessary coefficient detour

The original repository already constructs a characteristic-two rational-function field with independent variables, the nowhere-zero circulation, and the incident field involutions used at vertices. Keeping this construction avoids new geometry-to-coefficient interfaces.

For cycles (C_j), write

\[
K=\mathbf F_2(U_0,\ldots,U_{m-1}),\qquad
f_e=\sum_{j:e\in C_j}U_j.
\]

At a vertex, the existing graph argument supplies (w) with

\[
f_1(w)=0,\qquad f_2(w)=f_3(w)=1.
\]

The substitution (U_j\mapsto U_j+w_jf_1) is involutive, fixes (f_1), and exchanges (f_2,f_3). It extends to the original fraction field. The relevant existing implementations are `GenericCirculation` and `GenericGraphCirculation`.

The universal localization and the one-variable rational circulation were legitimate alternative algebraic ideas. They are unnecessary for the shortest remaining formalization. Their mandatory use would require attaching the native field-valued geometry to a fraction field and descending the exact finite counts before specialization. Existing abstract localization theorems do not discharge those native adapters.

Consequently nine additions from the first proposal are removed: four rational-circulation records, three universal-coefficient construction records, the fraction-field adapter, and the finite-coefficient descent. The optional source and its compiler history are preserved; the completed eight-module hosted run also verifies those optional roots. Nothing is counted as newly proved merely because it has been removed from the selected route.

## 4. One local diagonal suffices on the actual native four-chord carrier

The new native adapter uses the original `Bool × Bool` chord indexing. It does not pass through an abstract `Fin 4` matrix and does not change the coefficient field. Its geometric inputs are the complete isolated-strip fibres, actual native labelled classes, original coefficient units, and the single diagonal identity

\[
(D^2)_{x_0,x_0}=0.
\]

Here (x_0=C_+(0)=(1,\xi,\xi^2)), with \(\xi=e^{2\pi i/3}\). The source check identifies this exact ordered chord with the native index `(false,false)`, not merely a symmetry-related chord.

In the orbit basis (x_0,Px_0,\rho x_0,P\rho x_0), antipodal cancellation leaves four possible entries:

\[
Dx_0=aPx_0,\quad D(Px_0)=bx_0,\quad
D(\rho x_0)=cP\rho x_0,\quad D(P\rho x_0)=d\rho x_0.
\]

The chosen diagonal says (ba=0). The factor swap gives (b=\beta\sigma(a)), with \(\beta\) a unit and \(\sigma\) injective. Hence (a=b=0). Reversal gives (d=\gamma a) and (c=\eta b), so all four entries vanish.

The Lean implementation derives these support, swap and reversal facts from the original native producers. They are not new caller-supplied matrix assumptions. This supplies two proposed native algebraic attachments after acceptance. **It does not construct the diagonal identity itself.** That identity still needs the complete local broken-strip and Maslov-two-disc boundary calculation.

Source, audit, manifest and original-contract note are published separately in [PR 175](https://github.com/gexahedron/unit-vector-flows-lean/pull/175), initial head `ae6f8e832e3da98ed303e1b5f614bc92126a03e5`.

## 5. Supply the small geometric adapters without enlarging their claims

### Original autonomous continuation weights

The ordinary identity was already available as `stageContinuationWeight_toContinuation`. The new minimal module supplies the remaining natural weight on the actual auxiliary native end, with its original negative exponent convention, and identifies it with the original end-matrix coefficient on the represented translation orbit. Both native ends are included, including the outgoing `true` end. It also proves stationary weight one without assuming the Hamiltonian chord is a constant path.

The continuation weight is defined by the exact original global end evaluation of the continuation's signed labelled polygon class. Future counted maps must use this weight or prove agreement with it. An arbitrary independently defined continuation weight is not certified by the adapter.

The minimal core has eight public declarations: six theorems and two definitions. Three wrappers around already-proved block gauge identities were removed from the core and preserved as explicitly unchecked optional research. Their only purpose was to rewrite existing identities; they added imports without supplying new geometry.

This work is [PR 176](https://github.com/gexahedron/unit-vector-flows-lean/pull/176), initial head `c99fab0c7ac2a21653b6554b9134e0090fd8e96f`.

### Normalize the stationary attaching node

Longitudinal translation moves the attaching node to zero while retaining the same disc, mark, boundary side and insertion scale. The implementation proves equality of the actual preglue maps, transfer of pointwise closeness, equality in the original strip quotient, and preservation of the original labelled class and coefficient.

For the already constructed two-component disc-face building, the reparametrization uses the identity vertex permutation and identity disc automorphism. The stationary root remains the root. This does not rely on arbitrary rerooting, and it does not extract an arbitrary compactified building into that face carrier.

The nine-theorem core retains the actual `Face` carrier. A short existing coordinate calculation is specialized locally to avoid importing unrelated ordinary-stage surgery. An optional application wrapper is archived. These import reductions reduce verification cost without weakening the geometric statement.

These are coordinate identities. They assert no weighted Sobolev norm invariance, no uniform inverse estimate and no gluing theorem. This work is [PR 177](https://github.com/gexahedron/unit-vector-flows-lean/pull/177), initial head `5615d6149bb1f6f5fc926b5993195b289508a226`.

### Do not add a task for existing compact candidate data

Given the actual required fixed-boundary forward and reverse families `Qf`, `Qr` and selected members `bf`, `br`, `NativeRelativeContinuationCompactRelative.selectedCompactRelativeData Qf Qr bf br` already gives the compact round-trip candidate with the required zero-neck identity, collars, selected forward/reverse windows, boundary structures and middle convergence. Its existing successful evidence is recorded at run `47782169343`, attempt 1; the reviewed source hashes match the current files. Applying it to a finite selected list is not a new analytic existence theorem.

The proposed `compact-retract-data` wrapper is therefore removed. This existing construction does **not** supply the forward and reverse families from no hypotheses, make their moduli regular, or count a homotopy. The actual outgoing `true` end has a Hamiltonian-image upper support. Its required family, time-dependent pullback where used, and retained operator attachment remain explicit parts of the unfinished compact comparison. The existing ordinary-to-selected-incoming constructor is not an outgoing-end constructor.

## 6. The genuinely unfinished comparisons

Three added obligations remain without implementations in the reduced route:

1. **The actual outgoing compact-family attachment.** At the outgoing index `(insert e s, true)`, construct the exact time-dependent Hamiltonian transport taking both boundary supports to the required fixed pair; attach its actual chords, classes and transported data to the fixed-boundary family and regular-selection machinery. The existing incoming constructor covers `false` ends and does not provide this theorem.
2. **Compact endpoint regularity on the retained realization.** Match the exact endpoint operator, exponential weight, source/target spaces, boundary conditions and selected endpoint datum. An abstract onto operator or a different completion is not enough.
3. **The counted compact one-sided retract.** Choose the required regular relative family and establish its finite weighted intertwining and homotopy identities, with the originally selected forward and reverse comparisons at the separated limit.

These are in addition to the retained ordinary and moving analytical obligations and the local diagonal boundary theorem. The algebra does not prove their existence.

The outgoing attachment has a concrete reuse plan. Existing smooth pullback-family and compatibility theorems supply the time-dependent complex structure; the clocked-square theorem supplies its full-chord endpoint gauge once boundary-disc evaluations match; and `surjective_stripJetOperator_iff_of_fibreGauge` supplies the abstract surjectivity transport. What remains is the exact prescribed-isotopy datum, residual/chord/strip transport, bounded first-jet maps on the retained spaces, and attachment to the accepted selected-family cases. These foundations need not be formalized again, but the native interfaces do. The detailed source-pinned mapping is in the comparison and local-geometry notes.

Several more aggressive shortcuts were examined and rejected:

- Choosing all ordinary and auxiliary data literally equal conflicts with the protected split base datum, the zero-Hamiltonian final datum, and the current auxiliary common-height/selector setup. Rebuilding those interfaces is additional work.
- A fixed-Hamiltonian continuation may be triangular with identity diagonal in an action ordering, giving a finite inverse. The actual selected families perturb the Hamiltonian in the interior, so the required monotonicity and thin-diagonal assertion are not available. Replacing selection by a J-only construction would introduce new analytical work.
- Decreasing the local height perturbation does not exclude the relevant disc bubble: the equal-ended index-two energy is exactly the minimal disc energy, independently of that small parameter.
- A forward local gluing map is insufficient for the boundary parity argument. One must identify all nearby ends, or prove an appropriate local degree statement. Counting one constructed branch does not exclude another branch approaching the same boundary point.
- Normalizing the node does not repair the recorded failure of a uniform inverse bound in an unrenormalized ordinary disc norm. That obstruction concerns a specific analytic interface, not a refutation of the geometric theorem. A compatible native estimate remains necessary.
- General bubble-tree machinery is unnecessary for this local critical-energy case, but the repository already has that reduction to smooth breaking or one stationary disc concentration. It is not a new saving from this audit.

## 7. Other repositories: actual results and adapter costs

The search examined theorem hypotheses and implementation files, not project headlines. No dependency pins were changed. Absence of a direct `sorry` was not treated as an exhaustive recursive axiom audit.

| Repository and inspected revision | Useful material | Suitability for the remaining work |
| --- | --- | --- |
| [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/a76c352bdc18d47c5e5c740c18f398d1015b675f), newer upstream | Actual linear strip gluing, nonlinear cylinder gluing, fixed-neck kernel parametrization and stabilizers | A useful generic linear theorem allows fixed Lagrangian boundary conditions. It still needs the target's weighted variable-boundary realization, operator comparison and phase-slice adapters. The core cutoff/Neumann mechanism already exists locally. No current Open action is retired by importing it. |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers/tree/49b5d41e2a5d1ccbb67c171160a8a5edeb37b275) | Real annular neck estimates and interior removable-singularity theorems; same Lean 4.36 and mathlib revision | A marked boundary disc attached to a Hamiltonian strip requires a boundary/half-neck adaptation, native class and energy readback, and collar coverage. Its Jain object is a conjecture proposition assumed by downstream implications. |
| [t4v1/damian_formalizare](https://github.com/t4v1/damian_formalizare/tree/545ebb1a7d4c55299b1f59787a7ff0d4d703af27) | Genuine Fredholm foundations and finite-count algebra | The Chapter 11 chain-map and homotopy conclusions take the decisive geometric count identities as hypotheses. Importing them would retain the hard work and add adapters; Lean 4.34.1 also differs. |
| [FormalCommons/symplectic-geometry](https://github.com/FormalCommons/symplectic-geometry/tree/d8fb4c2591136bdc28fd1bf8c2dbd8753a86b993) | Symplectic, Lagrangian and Maslov foundations | No matching native monotone strip/cobordism count package was found. Lean 4.37.0-rc1, mathlib and TauCeti upgrades would be required without an identified action-closing theorem. |
| [bwuebben/donaldson-atiyah-floer](https://github.com/bwuebben/donaldson-atiyah-floer/tree/f691135514c97fa36fe8f72faab7f0d9fa5497fd) | Mathematical manuscripts | The inspected tree has no Lean files; it is not a formalized Floer implementation to import. |

The strongest new upstream candidate is [`exists_forall_ge_exists_rightInverse_jetOperator_gluedCoeff`](https://github.com/TauCetiProject/TauCeti/blob/a76c352bdc18d47c5e5c740c18f398d1015b675f/TauCeti/Analysis/Sobolev/Strip/Glued/Basic.lean). It gives a glued inverse bounded by (4(\|Q_1\|+\|Q_2\|)) for matching coefficient fields and supplied component inverses on a translation- and cutoff-invariant jet closure. Unlike a periodic-cylinder-only result, its domain can encode fixed Lagrangian boundary planes. The target's boundary planes vary along the strip; flattening, weighting and phase constraints must still be matched. The target already has `StripGluingOperator.norm_strip_splice_error_le`, `StripGluingInverse.eventually_exists_uniform_rightInverse_of_splice` and `StripGluingAnalytic.eventually_exists_unique_stripEquation_zero_of_capping`.

Smith's homogeneous-family paper identifies the ordered triangle as its (N=3) example, so it improves attribution and terminology. Its relevant self-Floer/B-field result over complex coefficients is not the characteristic-two weighted pair calculation used here. Schmäschke's clean-intersection construction assumes minimal Maslov period at least three in the cited setup; the current local pair has period two. Neither is adopted as a direct replacement. See the detailed local-geometry note for the hypotheses and rejected doubling/quilt alternatives.

## 8. Manuscript revision and conventions

The revised abstract and introduction describe the actual weaker operator argument. They keep the original generic field and explain why the initial product fails the kernel–image condition. The vertex section proves the single-diagonal cancellation in the orbit basis. The final proof explicitly invokes both conservation and the constructed field involution.

| Term or convention | Decision |
| --- | --- |
| Differential, chain complex, acyclicity | Use only when square-zero is available. The stage argument uses “strip-count operator” and the explicit kernel–image inclusion. |
| Chain homotopy | Display the operator homotopy identity; do not imply that all stages have already been made chain complexes. |
| Weighted Lagrangian / disc weight | Introduce the precise relative-homology character. Do not silently identify it with a rank-one local system when sphere weights can be nontrivial. |
| Triangle Lagrangian | Specify ordered equilateral triples and cite Smith's homogeneous family. It is distinct from the Chiang Lagrangian in \(\mathbf{CP}^3\). |
| Two-ended / elementary cobordism | Describe the actual three-ended cobordism, with two negative ends and one positive end. Biran–Cornea's “elementary” has a different end-count meaning. |
| Closed/open labelled class | Define the mapping-cone boundary and explain which classes lie in its kernel. These are introduced terms, not undeclared synonyms for ordinary relative homology. |
| Hamiltonian sign | Paper: \(\iota_X\omega=-dH\). Native TauCeti: \(\iota_X\omega=dH\). Paper \(+\varepsilon x\) and native \(-\varepsilon x\) therefore describe the same physical vector field and rotation. |
| Matrix order | The native `input` is the positive end; the paper uses negative-to-positive arrows. The existing transpose identification preserves the actual counts, vanishing, and the same diagonal of the square. |

The direct conjugacy of symmetry-related linearized operators replaces the manuscript's isolated-orbit detour for preservation of index and surjectivity. It does not delete quotient/slice geometry still needed for moduli dimensions and collars. The same-weight source/target identifications and target sign in the reversal are retained explicitly.

The proposed revised manuscript is preserved in `manuscript/s2_flows_bridgeless_graphs.tex` and `.pdf`; adoption of this route is separate from changing the active tracker. The final PDF is 54 pages. It was rebuilt until references and citations stabilized; the final log has no unresolved citations/references, multiply-defined labels, or overfull boxes. Every page was inspected in overview, with full-size checks of the abstract, introduction, revised diagonal argument, final proof and bibliography. The final reference is kept on one page. No page-count reduction is used as evidence of less formalization work.

## 9. Validation and durable publication

The main research checkpoint `3028b54266ca95cc3b4d7a08a6e5acc3b6dddb7e` preserved the full first proposal and earlier compiler receipts without canceling the running original contribution check. The three native adapters have independent PRs and uniquely scoped manifests.

The successful earlier hosted run `48349980820`, attempt 1, job `148473160118`, checked six unchanged implementation roots and the older six-origin audit at tested merge `ccfe90e482975bc5d0c93e4e0d3ae5d4be410bf3`. Its audit reported 96 originating declarations. That evidence does not certify the optional rational roots or the newer eight-origin audit. The original eight-root run subsequently completed successfully, as described below.

The completed eight-module [run `48352296043`](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48352296043), job `148481773777`, then freshly checked all eight implementation roots and the strengthened audit at actual tested merge `93b58d22d318874db2b5f31f0f68dcb401e8adef`. Its fresh audit reports **116 originating declarations and all 36 required public heads**. For every owned source and audit, the planned source hash equals the actual tested merge, public source head `bb021c49785c5666027b1675ad60deb9ff882394`, and current source. The complete job log, source snapshots, extracted plan and four-way bindings are preserved locally. Public source bindings and the selected audit result are in `evidence/public/hosted-eight-roots.json` and `hosted-eight-audit-excerpt.txt`, with links to the original CI run. The 2.17 GB binary checkpoint was not downloaded or independently rehashed; this is observed hosted success with source and audit review, not a reconstructed local checkpoint. It does not construct any of the remaining geometric witnesses.

The first fresh local native-diagonal attempt qualified all 1,494 inherited project modules against original successful receipts, exact source/configuration/input hashes, and all six output facets. The new implementation process then exited 247 without a Lean diagnostic or output artifacts; the audit root was blocked. This is a failed check, not a passed theorem and not a diagnosed source error. Resource pressure is a possible explanation, not a proven cause. The failed-run receipt and qualified inputs are preserved. A hosted scoped check was started independently.

The compact-weight local attempt qualified its smaller closure, then stalled in the first of seven missing existing dependencies without a Lean diagnostic or output. The parent attempt was deliberately interrupted after approximately twenty minutes; neither owned root was reached. Its raw child receipt reports 247, the interrupted parent session 130, and all 10,642 bound files remained unchanged. This supplies no compiler acceptance. The node-normalization source has been independently reviewed; its fresh check is hosted. All new acceptance statements depend on the actual results, which are recorded in the per-contribution evidence and publication status rather than inferred from source inspection.

Automatic publication review rejected uploading a raw GitHub Actions runner log because it contained operational and authentication-permission metadata. The public packet therefore contains normalized source/validation records and a selected mathematical audit excerpt, with that metadata omitted. Complete raw evidence remains local and at the original CI runs; it is not repackaged into a public archive.

No common checker, axiom policy, package pin or frozen tracker position was weakened. Existing peer records remain intact. Permission to publish and merge is already supplied; the remaining gates are mathematical and compiler evidence, not another request for permission.

## 10. Decision

Retain the original coefficient field; retain the weaker operator argument; use the actual native one-diagonal calculation; reuse existing compact candidate data after supplying its actual inputs; finish the small adapters under the original acceptance rules. Keep all three genuine compact comparison obligations and the complete local boundary theorem explicit. Apply the dependency pruning only with accepted replacements and the same selected witnesses throughout.

This is a defensible reduction in the required strength of the proof. It is not yet a demonstrated large reduction in total formalization time, and the repository's Open count is not presented as though that work had already been completed.
