# Design decision for neck-continuous gluing data (consult 024)

Tracked copies of the decision, its request, the two surveys and the statement referee report cited by the blueprint records of the Claude stage-gluing lane (the `research/` folder is not tracked). Sources are named above each document.


---

## Decision: consult 024, reply of GPT Astra 6

Source: `research/agents/weight_actions/coherent/consult-024-reply.md`

**1. Re-choose `retainedFrames` once, after proving the stronger existence theorem.**

Keep `RetainedFrames` and the published theorem signatures unchanged. Choose `retainedFrames` from `ExistsNeckContinuousRetainedFrames`, and prove `NeckContinuousFrames` for that exact selected object. Do not introduce a second frame family for the continuity-dependent work.

This preserves one referent for “the retained uniformly framed family” across the estimates, right inverses, corrections and recovery results. A second family would require explicit new applications throughout that chain; the old results would not automatically concern it. The audited use-site facts make the coordinated re-choice substantially cleaner. The relevant definition is [Frames/Main.lean:90](JainFirst/Unconditional/StageGluing/Frames/Main.lean:90).

The re-choice is a change of selected witness across revisions, **not an assertion that the old and new witnesses are equal**. Within the new revision, every consumer must use the newly selected `retainedFrames`.

Do not reopen an existing Formalized action merely because its unchanged proof is rebuilt against this definition. Its conclusion has not been strengthened. However, retain that status for the new revision only after the stronger existence proof, re-choice, selected-object continuity theorem and complete rebuild have succeeded—including the 21 modules outside this lane. Until then, the existing publication remains evidence about the existing definition.

Add one Open action:

> **B0 — `strip-gluing--stage-neck-continuous-frames`:** For every ordinary-stage member, its original weight, every stage including the base stage, and every matching pair, the selected `retainedFrames` satisfies the frozen `NeckContinuousFrames` predicate.

Its content is exactly the [frozen interface](JainFirst/Unconditional/StageGluing/Frames/NeckContinuity/Interfaces.lean:98): continuity of the ambient preglue, transport matrices and alignments, and uniform continuity in the neck parameter of the true first strip jet. It does not assert continuity of the literal chart-coordinate trace planes.

B0 uses the explicit uniform-frame construction, literal preglue construction and selected-weight decay. Its consumers are B and the parameter-dependent equation and phase-slice constructions below. Do not add a backwards arrow from B0 to the existing uniform-frame action: that would confuse the stronger property with the construction it refines.

After successful integration, add this evidence sentence to each affected Formalized record:

> “The selected `retainedFrames` is now chosen from the neck-continuous existence theorem. This statement and its proof are unchanged and have been rechecked against that choice; continuity of the selected frames is recorded separately in B0. No continuity of the pointwise selected right inverses or corrections is asserted.”

Put the rebuild receipt and affected-module inventory in evidence metadata, not in new mathematical actions or the blueprint header.

**2. Restate B using the twist; preserve the existing section charts.**

The twisted formulation is the right statement. It supplies coordinate identifications of the actual retained sources without rebuilding the section-chart infrastructure. Removing chart dependence at its source would require a much larger replacement and transfer argument without improving the mathematical conclusion needed here.

Fix a pair and write \(W=\mathrm{retainedFrames}\), \(P_R\) for its literal restored trace planes, and \(A_R(q)\) for its ambient fibre reader. B should say:

> On a produced ray \([N,\infty)\), choose once, for every neck \(R\), a fibre isometry \(\Theta_R\), acting per dart and constant in the strip variables. The ambient readers \(A_R(q)\Theta_R\) are continuous in \(R\), as specified by `ambient_continuous`. Put \(P_R^\sharp=\Theta_R^{-1}P_R\). At every base neck \(a\), construct a `ContinuousWeightedSourceGaugeFamily` for \(P^\sharp\) on a neighbourhood of \(a\) in that ray, with identity at \(a\) and all six forward/inverse coefficient and first-derivative fields continuous in their bounded-function norms.

Thus the actual source isomorphism is
\[
I_{a,R}=\Theta_R\,g^\sharp_{a,R}\,\Theta_a^{-1}:
W^{1,4}_\delta(P_a)\longrightarrow W^{1,4}_\delta(P_R).
\]

This accepts the substance of [the twisted candidate](research/agents/stage_gluing/neck_continuity/scratch/B0aPackages.lean:280). If the interface uses an isometry of the entire product fibre, the construction should explicitly identify it with the product of the per-dart orthogonal maps.

Three qualifications belong in the statement or its precise interpretation:

- The same \(\Theta_R\) is retained for every base-neck neighbourhood and every later consumer.
- Continuity is measured in the twisted coordinates and through the actual ambient readers. Neither \(\Theta_R\) nor \(I_{a,R}\) is claimed continuous in the discontinuous literal model-coordinate trivialization.
- For the complete finite broken-pair carrier, take a common later threshold and restrict these same families to it. Do not reselect their witnesses.

The proposed formula
\[
\Theta_R=\iota_{x_R}^{-1}\Pi_R^{\,T}\iota_c
\]
makes the ambient reader \(T_R(q)\Pi_R^{\,T}\iota_c\). B0 then supplies the ambient continuity and the stronger uniform frame/jet control used in the projector proof. The pointwise `ambient_continuous` clause alone should not be advertised as a proof of those stronger uniform estimates.

The real inputs of B are B0, the existing generic projector/gauge machinery, and the original carrier-finiteness results for the common threshold. **Remove `strip-gluing--stage-completed-correction` as B’s prerequisite.** Corrections are not needed to identify these source spaces.

The twist must also appear in Q3’s equation and correction continuity statements. If \(U_R\) and \(V_R\) denote its induced source and target isometries, use
\[
F_R^\sharp=V_R^{-1}F_RU_R,\qquad
Q_R^\sharp=U_R^{-1}Q_RV_R,\qquad
x_R^\sharp=U_R^{-1}x_R,
\]
and then use \(g^\sharp_{a,R}\) to express varying sources in a fixed local source space. Conjugate the actual coefficients, derivative operators and offset consistently. An orientation-reversing \(\Theta_R\) is a real isometry; it must not silently be treated as complex-linear.

The constant twists preserve the original weighted norms and introduce no strip-derivative terms. The variable gauges have their proved local bounds. Local continuity does **not** by itself establish a uniform bound for all gauges on the whole infinite ray. The separate collar Sobolev-realization action must still attach the original physical frames and frozen norm.

**3. Construct a new coherent correction family, and split A into injectivity and local fullness.**

Keep `allStageCorrectionFamily` as the published pointwise correction family. Construct a separately named coherent family over the **same newly retained frames**, original data, weight, broken-pair representatives and full carrier.

Do not replace the published pointwise correction definitions. The coherent family cannot inherit `AllStageCorrectionFamily`: its [`proper` field](JainFirst/Unconditional/StageGluing/Recovery/Family.lean:131) requires equality with the old per-neck correction choices. That equality is neither available nor needed by the existential collar interface.

Select the new family once, before proving its downstream properties. Its defining construction should provide common constants and a common threshold, right inverses in the prescribed two-phase slices, and Newton zeros satisfying `IsCorrection`, with neck continuity in B’s twisted source coordinates. Enlarging thresholds means restricting this same family.

The construction needs explicit Open prerequisites:

- **Parameter continuity of the restored equation:** the actual twisted equation, including its nonzero offset, has the continuity needed for the parameter-dependent contraction argument.
- **Physical phase-compatible slices:** construct the two component phases translated to the two component positions, and establish their compatibility with the actual restored-chart coordinates.
- **Uniform invertibility on those slices:** prove that the derivative restricted to the two-phase slice has a uniformly bounded inverse. This is where the uniform transversality of the phase conditions to the two kernel directions must be established.

These are mathematical obligations, not consequences of the existence of arbitrary bounded right inverses. The published completed correction can supply uniformly bounded seed inverses; projection to a proved transverse slice must establish the new inverse’s properties. The parameter-continuity argument must concern those slice inverses and their zeros.

This follows the manuscript’s [physical phase construction](paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex:2793). It also respects the distinction in [Oh, §15.5](for_jain1/Oh_Symplectic_topology_and_Floer_homology_Vol2.pdf) between fixed-point uniqueness, gluing injectivity and neighbourhood surjectivity. Those latter conclusions are additional work.

For the coherent family \(C\), retain the literal physical map
\[
g_{b,R}=(W_b.\mathrm{restored}\ R).\mathrm{nativeChart.map}(C.x_{b,R}).
\]
Reapply the six recovery properties separately to these exact zeros:

1. smooth physical recovery;
2. the original physical equation;
3. finite original energy;
4. original integral-class addition;
5. eventual exact total-energy addition, which supplies the energy limit;
6. physical-jet convergence with the original shifts, along the whole sequence.

The reusable supplied-zero theorems justify this route. Nevertheless, `Recovery.recoveryProperties` is typed for `AllStageCorrectionFamily`; it cannot simply be applied to the new family. Use the supplied-zero results or an additive general wrapper that does not require `proper`.

Also record separately:

- eventual nonstationarity of these recoveries;
- index two for these recoveries when the two components have index one;
- continuity of their literal physical maps in the original compact-open topology.

The published proper-stage index-two theorem has a reusable supplied-zero precursor, but its final retained-choice statement does not automatically transfer. Its base-stage analogue must also be attached; a proper-stage theorem does not cover \(P(\varnothing)\).

Restate **`gluing-uniqueness` as injectivity alone**:

> For each required broken pair, on a sufficiently late ray, equality of the original translation classes of the coherent recoveries at \(R\) and \(R'\) implies \(R=R'\).

Use the physical phases to construct a translation-invariant neck readout and prove its calibration on the selected glued maps. For example, with consistently normalized component positions,
\[
\nu([g_{b,R}])
=\tfrac12\bigl(\operatorname{pos}_v(g_{b,R})-\operatorname{pos}_u(g_{b,R})\bigr)=R.
\]
The calibration is an obligation in this proof. Small correction size or convergence to the components does not establish it.

Add **`gluing-uniqueness--local-fullness`**:

> For every \(R>N\) and every open interval \(J\subset(N,\infty)\) containing \(R\), the classes of \(g_{b,r}\), \(r\in J\), contain a neighbourhood of \([g_{b,R}]\) in the original relevant native quotient.

Choose the native-quotient-chart route: continuity and injectivity, expressed in the actual one-dimensional native charts, give this local openness by the elementary one-dimensional form of invariance of domain. Its ordinary-stage inputs therefore include `mixed-regularity--native-quotient-coverage` and the coherent recoveries’ index-two attachment.

Use the **open ray** \((N,\infty)\). The scratch formulation requiring fullness at the endpoint of \([N,\infty)\) should be corrected; an injective half-ray generally does not have an open image at its finite endpoint.

Local fullness does not establish coverage of every sequence converging to the broken face. Keep `collar-coverage`, parameter/`FullConverges` equivalence, Sobolev realization and collar overlap coherence as separate actions.

The downstream collar construction must explicitly select \(C\). It must not continue to quantify over an arbitrary previously retained pointwise family while using different maps in its proof. From that selection onward, collars, classes, weights, convergence, overlap maps and boundary identities all use the same \(C\), its exact physical maps and restrictions of its thresholds.

**The local trine datum S requires the same coherent-family, injectivity and local-fullness work.** Its source-identification action is already proved, and it does not need the moving-chart twist. Neither fact supplies a coherent correction family. Reapply the local all-packet recovery, regularity/index, class/weight, energy and compact-escape results to its newly selected coherent packets. Retain the original datum, weight, rate and the original before-datum cap proof \(\delta<\kappa\); do not inherit an earlier family’s `native_recovery` field.

**Recording rule**

Use the following changes. Newly proposed construction/application nodes start Open.

- **Add B0** as specified in Q1. Inputs: `strip-gluing--stage-uniform-frames`, `strip-gluing--stage-preglue`, `mixed-regularity--selected-weight`. Its evidence references the explicit construction, not merely the old structure fields. No existing Formalized statement is reopened by the eventual verified re-choice.

- **Restate B**, retaining its current ID and Open status. Replace its literal-plane continuity reading with Q2’s twisted statement. Inputs: B0, `strip-compactness` and `ordinary-stage-data--chord-finiteness`, with the generic gauge theorems cited as implementation evidence. Remove its completed-correction input. Preserve its arrows to broken collars and Sobolev realizations.

- **Add the ordinary-stage construction chain**, with these IDs and conclusions:

  | ID | Single action |
  |---|---|
  | `gluing-smoothness--stage-twisted-equation-continuity` | Prove parameter continuity of the actual equation in the retained twisted coordinates. |
  | `gluing-uniqueness--stage-phase-slices` | Construct physical phase-compatible two-component slices. |
  | `uniform-right-inverse--stage-phase-slice` | Prove uniform bounded invertibility on those slices. |
  | `strip-gluing--stage-coherent-corrections` | Select one neck-continuous family of corrections in those slices. |
  | `gluing-smoothness--stage-coherent-native-continuity` | Prove continuity of that family’s exact physical maps. |

  Arrows: B0 and B → equation continuity and phase slices; phase slices and the completed correction’s uniform inverse supply → slice invertibility; equation continuity, slice invertibility, `nonlinear-estimates--proper-stage` and `preglue-error--proper-stage` → coherent corrections. Cite the proper- and base-stage inverse comparison results where the slice proof uses them. Coherent corrections, B0, B and exact smooth recovery → native continuity.

- **Add six coherent-family recovery application nodes**, one for each property listed above. Use IDs `strip-gluing--stage-coherent-smooth-recovery`, `--stage-coherent-physical-equation`, `--stage-coherent-finite-energy`, `--stage-coherent-class-addition`, and `gluing-convergence--stage-coherent-total-energy`, `--stage-coherent-physical-jets`. Each names the same \(C\). Replace the old family input with the coherent-family construction; preserve the relevant recovery, class and geometric prerequisites. Add separate `strip-gluing--stage-coherent-nonstationarity` and `local-index-gluing--stage-coherent-recovered-index-two` applications.

- **Preserve the six published pointwise recovery statements and their proofs.** Do not reopen or relabel them as coherent results. Once their active consumers are rewired, archive their original node records if they have no remaining role in the chosen proof. Apply the same rule to the old retained-choice index attachment. The new applications remain Open until checked, even though their supplied-zero engines are already proved.

- **Add the corresponding S construction and application actions**, using `trine` in place of `stage`; its equation-continuity action needs no `twisted` qualifier. Use the existing S source-identification action instead of B0/B. Reapply each required local property separately; retain the original cap proof and complete carrier.

- **Restate `gluing-uniqueness` as injectivity**, still Open. Its inputs are the coherent families, their physical phase normalization, exact native recovery and nonstationarity, and the convergence results used to establish the phase readout. **Add `gluing-uniqueness--local-fullness`**, with inputs injectivity, coherent native continuity, coherent index-two attachments, and actual native quotient coverage: `mixed-regularity--native-quotient-coverage` for P and the corresponding selected native quotient charts for S.

- **Rewire downstream consumers.** Both injectivity and local fullness feed `collar-coverage--broken-collar`. Its recovery/index/convergence inputs must be the coherent applications. Coherent energy and jet results feed `collar-coverage--parameter-full-convergence`; coherent class/weight results feed `pair-square--boundary-weight-identity`. Retain the separate coverage, Sobolev and overlap-coherence obligations on those same collars.

- **Reopen no unchanged published theorem merely for recompilation.** If an existing node is instead edited to assert a property of \(C\), it must be reopened until that application is verified. The recommended new-ID/archive approach avoids silently changing its proved statement. Never leave a Formalized node with an Open mathematical input.

**Prohibitions**

- **Q1:** No second frame family hidden behind “the retained family”; no old/new witness-equality claim; no partial rebuild presented as validation of the new selection.
- **Q2:** No continuity claim for the literal chart planes; no requirement that \(\Theta_R\) itself be continuous; no restriction to orientation-preserving twists; no twist omitted from equation, target or coefficient transport.
- **Q2:** No change of weight, norm or physical solution disguised as a gauge change; no global uniform gauge bound inferred from local continuity.
- **Q3:** No upgrade of arbitrary per-neck choices to coherent choices; no use of `IsCorrection` uniqueness as translation-quotient injectivity or fullness.
- **Q3:** No coherent family forced into the old `proper` field; no inherited recovery or index conclusions without application to its exact zeros.
- **Q3:** No endpoint-fullness claim on a closed ray, and no identification of local fullness with broken-face sequence coverage.
- **Throughout:** No bundles hiding independent unfinished conclusions, no independent re-selection for different properties, and no obsolete pointwise branch retained in the active graph solely because it was previously published.

No project files were changed and no Lean was written or rebuilt.


---

## Request of consult 024

Source: `research/agents/weight_actions/coherent/consult-024-request.md`

## Consult 024 — neck-continuous gluing data: three design decisions (6 Dec 2026)

You are asked to DECIDE three design questions for a Lean 4 formalization (project in the current directory; read-only).
Decide; do not write Lean. Give for each question: the decision, the reasons, the exact recording rule for the
blueprint (which actions are added, restated, reopened, which arrows), and prohibitions (what must not be done).
Project rules: `AGENTS.md` ("Blueprint nodes and pruning": one self-contained statement per action with its own honest
status; same selected witnesses throughout; a Formalized action has only Formalized inputs; follow the manuscript
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` and the standard literature it cites, no shortcut that adds
mathematical uncertainty).

### Background (all files exist; read what you need)

- Published today (main 74d386b): the completed stage correction with its base stage and six applications —
  `JainFirst/Unconditional/StageGluing/BaseCorrection/`, `JainFirst/Unconditional/StageGluing/Recovery/`
  (one retained all-stage correction family `allStageCorrectionFamily`: for every member of the finite carrier of
  broken pairs and every neck length R past a threshold, a right inverse and a zero of the restored completed
  equation of the retained framed preglue `(retainedFrames G φ hw u v).restored R hR`; the zeros are chosen
  separately for each R, with no continuity in R). Blueprint: `blueprint/milestones.json`.
- Next obstacles towards the broken-strip collars (`collar-coverage--broken-collar`): the Open actions
  **A** `gluing-uniqueness` and **B** `gluing-smoothness--proper-stage-spliced-source-identifications`.
- Survey of A and B: `research/agents/stage_gluing/uniqueness/PLAN.md` (verdict: neither is closable now; what the
  consumer `NativeEndGluingAcceptance` needs; manuscript and literature content; candidate statements typechecked in
  `research/agents/stage_gluing/uniqueness/scratch/GlsStatements.lean`).
- Architect's design for the missing object B0 (neck continuity of the retained frames):
  `research/agents/stage_gluing/neck_continuity/PLAN.md`; frozen statements
  `JainFirst/Unconditional/StageGluing/Frames/NeckContinuity/Interfaces.lean` (`NeckContinuousFrames`,
  `ExistsNeckContinuousRetainedFrames`); candidate twisted statement `TwistedStageSplicedSourceData` in
  `research/agents/stage_gluing/neck_continuity/scratch/B0aPackages.lean`.

### Facts established by the survey and the architect

1. `retainedFrames G φ hw u v` (`JainFirst/Unconditional/StageGluing/Frames/Main.lean:90`) is `Classical.choice` of a
   structure whose alignments are constrained only by membership and limit clauses. The explicit spliced
   construction behind the existence proof is continuous in the neck length R, but that is not retained. The
   additive proof that a neck-continuous retained family exists is in progress (no existing file changes).
2. Making the published family neck-continuous then needs ONE definition body to change
   (`retainedFrames := Classical.choose` of the new existence theorem). The architect checked all 204 use sites in 29
   files: every one uses only the structure's fields or holds for every `W`; no statement text changes; 64 modules
   must be rebuilt (sources unchanged), 21 of them in other lanes' folders.
3. Even for a neck-continuous family, the LITERAL trace planes `(W.restored R _).nativeChart.planes` cannot be shown
   continuous in R: they read the model fibre through Mathlib's stereographic chart at the moving base point of the
   transport, whose tangent basis is an arbitrary per-point choice (`stdOrthonormalBasis`, possibly orientation
   reversing). So action B as surveyed (C0 gauge families on the literal planes, as for the local trine datum S,
   whose planes use fixed charts) cannot be proved for ANY retained family. Proposed fix with no change of existing
   definitions: a per-neck constant fibre isometry Θ_R ∈ O(2) per dart (the "twist"), built from the chart
   differential at the base point and the splice alignment; the twisted ambient frame is continuous (from the map
   and matrix clauses), and the literal weighted sources are identified by Θ_b ∘ g♯ ∘ Θ_a⁻¹; the candidate statement
   carries an `ambient_continuous` clause so that the twist cannot hide a real jump.
4. Action A (`gluing-uniqueness`): the consumer needs, for ONE neck-continuous correction family, (iii) injectivity
   in the neck length modulo translation and (ii) every quotient point near a glued point is a glued point. The
   published family is not neck-continuous (right inverses and zeros are chosen per R), and uniqueness of the zero
   in `Q.range ∩ ball` (already in `IsCorrection`) is not the action. Proposed route, following the manuscript's
   phase slice (lines 2793–2825) and the cited literature (Oh, vol. II §15.5; McDuff–Salamon Thm 10.1.2 (v), §10.7):
   two phases translated by ∓R, a slice, right inverses with range in the slice, Newton zeros in the slice,
   continuity in R through B, a translation-invariant neck functional for injectivity, invariance of domain or the
   native quotient charts for local fullness. The new coherent family cannot be an `AllStageCorrectionFamily` (its
   `proper` field pins the published per-neck corrections), so the six recovery properties would be re-applied to it
   (they are proved for every right inverse and zero with the correction clause, and for every family).

### Questions

**Q1. Re-choosing `retainedFrames`.** Should the published definition be re-chosen as a neck-continuous member
(one definition body, statements unchanged, 64 modules rebuilt), or should a SECOND retained family be introduced
for the continuity-dependent actions, leaving the published one untouched? Consider the same-witness rule (the
uniform frames, right inverses, corrections and recovery actions all speak of "the retained uniformly framed
family"), other lanes' modules that mention `retainedFrames`, and how the blueprint records of the affected
Formalized actions should mention the change (reopen? a sentence of evidence? a new action "the retained frames are
continuous in the neck length" with which inputs and consumers?).

**Q2. Action B with the twist.** Is restating B through the per-neck fibre isometries Θ_R (with the
ambient-continuity clause) the right, honest statement for what the consumers need (`collar-coverage--broken-collar`,
`collar-coverage--sobolev-frame-realizations`: C0 identifications of the weighted splice sources along one neck ray,
one frozen norm), or should the chart dependence be removed at its source (e.g. generalized sections read in a fixed
ambient frame instead of the manifold chart), which would mean new section charts and re-proving published results
for them? Give the exact statement B should have, its inputs, and whether the twist must also appear in the
coefficient/continuity statements of the coherent correction family of Q3.

**Q3. Action A and the coherent family.** How should `gluing-uniqueness` be restated and split: which new actions
(coherent neck-continuous correction family; its recovery properties; injectivity; local fullness), with which
inputs (B, B0, `mixed-regularity--native-quotient-coverage`, …), and what happens to the six recovery actions
published for the per-neck family (do the downstream collars use the coherent family only, so that the published
family remains a pointwise existence statement, or must the published family be replaced by the coherent one — and
if so, are the published statements to be re-proved for it or restated)? State the same-witness rule for everything
downstream of the collars. Say also whether A must be closed for the local trine datum S in the same way.

Answer in plain technical English, numbered by question, with a final list "Recording rule" (actions to add /
restate / reopen, arrows) and "Prohibitions".


---

## Survey: gluing uniqueness and the moving splice sources (gls)

Source: `research/agents/weight_actions/coherent/uniqueness-survey-PLAN.md`

## Survey `gls` (5 Dec 2026, about 23:30 CET): `gluing-uniqueness` (A) and `gluing-smoothness--proper-stage-spliced-source-identifications` (B)

Read-only survey. Nothing under `JainFirst/` or `blueprint/` was changed; no git command that changes anything was run.
One scratch module, typechecked with `leanq.py check --agent gls` (exit 0):
`research/agents/stage_gluing/uniqueness/scratch/GlsStatements.lean` (candidate acceptance statements, no proofs;
logs `scratch/check1.log` (missing `open`), `scratch/check2.log` (clean)).

Records read from `origin/main` (29de8cf): A, B, their inputs, the consumers `collar-coverage--broken-collar`,
`collar-coverage--sobolev-frame-realizations`, `collar-coverage`, `collar-coverage--parameter-full-convergence`,
`collar-coverage--collar-coherence`, and `glued-solution`, `strip-gluing--native-finite-energy`,
`mixed-regularity--native-quotient-coverage`, `gluing-convergence--proper-stage-physical-jets`, `strip-compactness`,
`strip-gluing`, `gluing-smoothness--trine-spliced-source-identifications`, `nonlinear-estimates--corrected-right-inverse`,
the local-S collar inputs, and the pruned legacy records `gluing-uniqueness--{inverse-range-ball,fixed-neck-isolation,
chart-compatibility}`, `gluing-smoothness`, `gluing-smoothness--moving-spaces` (`blueprint/atomic/catalogue.json`).

### Verdicts (short)

* **A `gluing-uniqueness`: NOT closable now (blocked).** Its only meaningful Lean content (translation-quotient
  injectivity and "every quotient point near a glued point is a glued point", §A.2) is not derivable for the published
  retained family `allStageCorrectionFamily`: its right inverses (hence slices and zeros) are pointwise
  `Classical.choice`s in the neck length and its frames may jump in the neck length. The reading "uniqueness of the zero
  in `Q.range ∩ closedBall r`" is already the last clause of `IsCorrection` (and the pruned proved S node
  `gluing-uniqueness--inverse-range-ball`); it is not the action. A needs three objects that no node supplies: B
  (with its prerequisite B0 below), a coherent (neck-continuous) correction family, and a transversality / phase
  normalization statement between the neck and translation directions. The record's arrows are incomplete.
* **B `gluing-smoothness--proper-stage-spliced-source-identifications`: NOT closable on the current retained data
  (blocked by a missing object B0).** Any family of C⁰ source identifications in the local-S sense forces the retained
  trace planes `(W.restored R _).nativeChart.planes` to depend continuously on `R`; for `retainedFrames` (a
  `Classical.choice` of a structure whose transport/alignment fields carry no continuity in `R`) this is not provable.
  The explicit construction `Frames.Transport.splicedPreglueFrames` IS continuous in `R` (explicit formulas), so B0
  ("neck-continuous retained frames") is closable by this lane; after B0, B is a transcription of R53
  (closable, about 1.4–2.6k new lines, generic gauge machinery reused).

---

### A. `gluing-uniqueness` ("Prove translation-quotient gluing uniqueness")

#### A.1 Manuscript content

`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` does not prove gluing; it uses it as standard monotone
Floer theory:

* l.785–793: "The boundary of a one-dimensional strip moduli space gives `D² = (m₀(P)+m₀(Q)) id`. Indeed, its ends
  are broken strips and Maslov-two discs on either boundary; gluing multiplies their weights."
* l.826–830, 873–878: fixed-index energy bounds; "the compactified one-dimensional spaces give finite boundary
  identities".
* l.1239–1247: "compactify the one-dimensional moduli space of ordinary index-two strips … this compactification has
  only broken-strip boundary points"; l.1339–1344 "Breaking and gluing therefore give chain maps".
* l.2793–2825 (vertex section, isolated orbit criterion): the manuscript's own quotient device — a phase
  `Φ(u_b) = ℓ₀(b) = ∫ β(b)` with a compactly supported covector field `β`, `ℓ₀(∂ₛu) = 1`; "strict monotonicity and the
  intermediate value theorem give a unique small shift to the phase-zero slice, depending continuously on the map";
  translations in compact intervals away from 0 and large translations cannot identify two close maps; "the zeros with
  `ℓ₀(b)=0` map continuously and injectively to the translation quotient".

What "gluing uniqueness" means comes from the references attached to the legacy record
(`blueprint/atomic/before-math-references.json`: `oh-gluing`, `ms-right-inverse`; `ms-collar` for the collar):

* Oh, Vol. II, §15.5 (`for_jain1/Oh_Symplectic_topology_and_Floer_homology_Vol2.pdf`, printed pp. 129–140):
  Prop. 15.5.1 = uniqueness of the solution of the form `x₀ + Q(x₀)k`, `|k| ≤ 2ε` (our `IsCorrection` uniqueness);
  Thm 15.5.2 proves that `Glue` is a diffeomorphism onto its image and gives a boundary chart, in four steps:
  local injectivity (Prop. 15.5.7: "local injectivity of the pre-gluing map and the uniqueness of the fixed point"),
  properness (15.5.8), surjectivity onto a Gromov neighbourhood (15.5.9, which uses "the uniqueness part of
  Proposition 15.5.1"), global injectivity (15.5.10, again "by the uniqueness of the gluing construction").
  Exercise 15.5.11: compatibility of the charts.
* McDuff–Salamon, Thm 10.1.2 (v) (printed p. 372) and Cor. 10.1.4: every curve sufficiently close (after rescaling)
  to the pair is in the image of the gluing map; proof in §10.7 (needs the long-neck small-energy lemma 4.7.3).

So: "uniqueness of the same native glued solution modulo the specified reparametrizations" = the glued solutions are
unique up to longitudinal translation (and the neck parameter): a nearby genuine solution that is a translate of a
glued one at some neck is that glued one, and two necks never give the same translation class. Coverage of every
FullConverging sequence is the separate action `collar-coverage`.

#### A.2 What the consumer needs in Lean

Only consumer: `collar-coverage--broken-collar` (`NativeEndGluingAcceptance`, `NativeInterface/V2/Gluing.lean:36`,
which contains V1 `EndGluingAcceptance`, `NativeInterface/Boundary.lean:79`: a homeomorphism
`e : Ioo 0 ε ≃ₜ U`, `U` open in the native quotient, realized by native maps). Its record says explicitly:
"Open construction of coherent native correction choices and a homeomorphism … The pointwise exact-recovery and C0
source-identification theorems do not construct coherent packets, injectivity, openness or a collar", and
"If a family A is already supplied and retained, the collar must use exactly its packet physicalMaps; no continuity
upgrade of arbitrary pointwise choices is assumed. An existential selected-family construction may choose coherent
packets before retaining its family … A changed coherent packet family must be repackaged by reapplying the actual
all-C ancestor theorems."

The three candidate readings:

1. **(i) zero uniqueness in the chart** — `∀ y ∈ closedBall 0 r, y ∈ Q.range → sectionMap y = 0 → y = x`. Already the
   last conjunct of `IsCorrection` (`StageGluing/Correction/Interfaces.lean:63–78`), retained by
   `AllStageCorrectionFamily.isCorrection` (`Recovery/Family.lean:127`), and for S the pruned proved node
   `gluing-uniqueness--inverse-range-ball`. Not the action (and the title says "translation-quotient").
2. **(ii) uniqueness modulo reparametrization / local fullness** — every native quotient point sufficiently close to
   `[g_R]` is `[g_{R'}]` for some neck `R'`. Gives openness of the collar image.
3. **(iii) translation-quotient injectivity** — `[g_R] = [g_{R'}] ⇒ R = R'`.

The collar needs (ii) and (iii) **for the family it uses**, which must be continuous in `R` (coherent). Given
continuity, (ii) follows from (iii) and a 1-manifold structure near `[g_R]` (invariance of domain in dimension one;
the 1-manifold structure is `mixed-regularity--native-quotient-coverage` + recovered index two, or a chart-level
transcription of `NativeSelectedStageInverseTopology`), and global injectivity follows from local injectivity +
continuity + compact escape (the end is non-compact). Typechecked generic statements
(`scratch/GlsStatements.lean`):

```lean
def GlueQuotientInjective (N : ℝ) (g : ∀ R : ℝ, N ≤ R → {w : Floer.Strip A input output // w.Nonstationary}) : Prop :=
  ∀ (R R' : ℝ) (hR : N ≤ R) (hR' : N ≤ R'),
    stripPoint A input output (g R hR) = stripPoint A input output (g R' hR') → R = R'

def GlueQuotientLocallyFull (N : ℝ)
    (g : ∀ R : ℝ, N ≤ R → {w : Floer.Strip A input output // w.Nonstationary}) : Prop :=
  ∀ (R : ℝ) (hR : N ≤ R), ∀ᶠ q in 𝓝 (stripPoint A input output (g R hR)),
    ∃ (R' : ℝ) (hR' : N ≤ R'), q = stripPoint A input output (g R' hR')
```

Action A would be: for every required pair (S, and every member `b` of `AllStageBrokenConfigurations G φ P`) there is
`N` with both clauses for `g R := ⟨recovered strip at R, nonstationary⟩` of ONE coherent correction family.

**For the published family `allStageCorrectionFamily` neither (ii) nor (iii) is derivable.** At every `R` its right
inverse is an arbitrary `Q` with `‖Q‖ ≤ M` (`HasRightInverseLE`, `RightInverse/Interfaces.lean:150`, chosen in
`exists_correction_threshold`, `Correction/Main.lean:129`, and by `choose` in `nonempty_allStageCorrectionFamily`,
`Recovery/Family.lean:138`). The zero set of the chart near `0` is two-dimensional (index two, onto); tilting `Q.range`
within the norm bound moves the unique zero `x_R` inside that surface, so its translation class can move along an
interval of the one-dimensional end whose length is comparable to the change produced by a neck shift of order
`r·e^{-δR}` (the growing weight `e^{δ|s|}` puts the two components at weight `e^{δR}`). Arbitrary per-`R` choices can
therefore repeat a class at two necks (fails (iii)) and leave gaps (fails (ii)). This is the formal content of the
consumer's sentence "no continuity upgrade of arbitrary pointwise choices is assumed".

#### A.3 Inventory (what exists)

Published/unpublished by this lane:
* `IsCorrection`, `CorrectedAt`, `PairCorrection` — `StageGluing/Correction/Interfaces.lean:63, 82, 102`;
  `exists_correction_threshold` `Correction/Main.lean:129`; `retainedCorrection` :273; `correction_unique` :343.
* `CommonCorrection` `BaseCorrection/InterfacesBase.lean:193`, `StageCompletedCorrection` :218, carrier
  `AllStageBrokenConfigurations` :135; `stageCompletedCorrection` `BaseCorrection/Main.lean:54`.
* `AllStageCorrectionFamily` `Recovery/Family.lean:95` (fields `inverse`, `correction`, `isCorrection`, `proper`);
  `allStageCorrectionFamily` :167; `nativeStrip` :219; generic theorems for EVERY family: `pointwiseProperties`
  `Recovery/Main.lean:58`, `recoveryProperties` :68; pointwise engine for any `IsCorrection` zero
  `pointwise_of_isCorrection` `Recovery/Pointwise.lean:181`; class/energy/nonstationary necks
  `Recovery/Invariants.lean:123–265`; jets `Recovery/Jets.lean:108, 215`. (Folder being refactored; only statement
  shapes were used here.)
* Nonlinear estimate `RemainderEstimateAt` `Nonlinear/Interfaces.lean:116` (quadratic remainder ⇒ a corrected right
  inverse at the zero by Neumann series is a ~150-line lemma; no P node for it, S has
  `nonlinear-estimates--corrected-right-inverse`).
Other lanes (on main):
* Residual stability in the same slice: `RestoredStageCorrectionData.residual_stability`
  `Pairwise/NativeRestoredStageResidualStability.lean:55`, sequence forms :82, :105 (PaperLib campaign 0832b3d;
  frontier report classifies A as "useful-adapter … Native quotient uniqueness still requires the physical
  slice/reparametrization identification").
* Codex correction family `RestoredStageCorrectionData` `Pairwise/NativeRestoredStageCorrection.lean:66` (another
  pointwise family; not coherent either).
* Single-strip native quotient tools (centre = an actual strip, not a preglue): `exists_nativeNear_state`
  `Pairwise/NativeSelectedStageInverseCoverage.lean:132`, `exists_nativeNear_actual_zero` :241 (C⁰-close strips lift to
  regional zeros; no weighted smallness), `exists_nativeZeroTopology` `NativeSelectedStageInverseTopology.lean:85`
  (qualitative), `exists_nativeSelectedStage_actualWeightedInverse` `NativeSelectedStageActualWeightedInverse.lean:140`,
  `exists_selectedSection_nativeZeroHomeomorph` `NativeSelectedStageNativeRecovery.lean:117`,
  `exists_selectedStage_nativeForwardSlice` `NativeSelectedStageNativeSlice.lean:57`,
  `exists_properStage_observedChartAt_point` `NativeSelectedStageQuotientCoverage.lean:52`; observed-chart cocycles
  `Analysis/RegularQuotientTransitionCocycle.lean`, `Pairwise/NativeSelectedStageObservedCocycle.lean` (3b2dd8d).
* Untracked, paused lane `mixed-regularity--native-quotient-coverage`: `Pairwise/NativeSelectedStageNativeQuotientCoverage.lean:92, 213`,
  `Pairwise/NativeSelectedStageNearbyShiftOrbit.lean:70`, `Native/StripQuotientChartRetainedSlice.lean`,
  `Native/StripSlicedZeroCoordinates.lean`, `Analysis/{RegionalZeroActionCurve,RepresentedZeroQuotientRestriction,SmoothRegionalPhaseFixing}.lean`
  (read-only; state `research/agents/selected_stage_native_quotient_coverage/PAUSED_CHECKPOINT.json`).
* Local S: real-coordinate curve at each recovered strip `TrineSpatialGluingNativeCurve.lean:68, 96`,
  `TrineHeightGluingNativeCurve.lean:35, 64` ("does not assert … a collar parametrized by neck length");
  `eventually_zero_locallyUniqueInRange` `TrineHeightGluingSliceRegularity.lean:185`; local continuous right inverses
  near every base neck `exists_continuous_parameterRightInverse_ray`
  `TrineHeightGluingParameterLinearizationInverse.lean:158` ("new local choices … not identified with unrelated
  choices of inverses at neighboring necks"); separation witnesses `TrineHeightGluingSeparation.lean:86`. No S
  coherent family, no S injectivity: A is open for S too.
* Nothing in the repository proves surjectivity/uniqueness of gluing modulo translation for S or P (searched
  `JainFirst/Pairwise/*Gluing*`, `NativeRestored*`, `NativeSelectedStage*`).

#### A.4 Verdict for A: blocked

Missing objects (none owned by any node):
1. **B0 + B** (§B): to compare states of the charts at different necks.
2. **A coherent correction family** (continuous in `R` through B's identifications). The consumer's record puts its
   construction inside `collar-coverage--broken-collar`, but A must be stated for that same family, so it has to exist
   before A. Proposed new Open action (e.g. `strip-gluing--stage-coherent-corrections`, inputs: B,
   `strip-gluing--stage-completed-correction`, `uniform-right-inverse--proper-stage`,
   `nonlinear-estimates--proper-stage`; consumers: A, broken-collar).
3. **Transversality of the neck and translation directions**, uniform in `R` (Oh 15.5.7 "local injectivity of the
   pre-gluing map"; MS §10.6–10.7). No node.
4. For clause (ii): the 1-manifold structure near `[g_R]` (`mixed-regularity--native-quotient-coverage`, Open, paused)
   or a transcription of `exists_nativeNear_state` / `exists_nativeZeroTopology` to the restored preglue tube.

The record's needs (`glued-solution`, `strip-gluing--native-finite-energy`, three stage recoveries) only supply
existence/regularity of glued strips; A gets a bold "ready" border after the publication although it is not ready.
Missing arrows: B (and the S source action), the coherent-family action, the P corrected right inverse, and
native-quotient-coverage (or its replacement).

**Recommended route (follows the manuscript's own quotient device, l.2797–2824, with two phases; standard references
Oh 15.5.7–15.5.10).** Build the coherent family as the phase-normalized one, so that A becomes almost formal:
* P1 (≈800–1,500 lines, medium risk). Two phase functionals at the two components, translated by `∓R` and read in the
  retained transport (`Φ_u(y) = ∫ β(s+R,t)·y`, `ℓ(∂ₛu)=1`; same for `v`), slice `Z_R = ker Φ_u ∩ ker Φ_v`;
  approximate-kernel estimate: the 2×2 matrix of the phases on `ker D_R` is uniformly invertible (cut-off translation
  vectors `β∂ₛu(·+R)`, `β∂ₛv(·−R)` are approximate kernel elements; uses the URI patch comparisons
  `RightInverse/Retained/Comparison`); right inverse `Q^Z_R = Q_R − K_R ∘ Φ ∘ Q_R` with range `Z_R` and a uniform
  bound.
* P2 (≈200–400). Newton zeros `x^Z_R ∈ Z_R ∩ closedBall r` with `IsCorrection … Q^Z_R x^Z_R`
  (`Nonlinear.exists_zero_of_remainderEstimateAt` unchanged); re-apply `pointwise_of_isCorrection` and the
  class/energy/nonstationarity supplied-zero theorems (the new family is NOT an `AllStageCorrectionFamily`, whose field
  `proper` pins the retained correction).
* P3 (≈1,000–2,000, medium–high risk). Continuity of `R ↦ x^Z_R` through B's gauges: contraction with parameters
  (strong/pointwise continuity of the transported equation and of `Q^Z_R` suffices for the fixed point); needs the
  transported symbol and offset continuous in `R` (S template: `exists_continuous_parameterRightInverse_ray`).
* P4 = action A (≈800–1,500, medium risk). Intrinsic phase positions `pos_u(w)`, `pos_v(w)` of strips near the broken
  configuration (manuscript's monotone-shift/IVT argument twice) and the translation-invariant neck functional
  `f(w) = (pos_v(w) − pos_u(w))/2` on the quotient; `f(g^Z_R) = R` gives (iii) at once; (ii) by invariance of domain
  with the 1-manifold structure, or directly by phase-normalizing a nearby strip and using uniqueness in `Z_{R'}` (needs
  the chart-level lift and weighted smallness of nearby zeros at fixed `R`, a transcription of
  `NativeSelectedStageInverseCoverage`/`InverseTopology` to the preglue tube, ≈500–900).
Total for A beyond B0+B: ≈3,300–6,300 lines. A corollary connects the published family: each retained `x_R` is a
translate of some `g^Z_{R'}`.

Before any proof: user/referee decision on (a) restating A as "(ii)+(iii) for the coherent phase-normalized family",
(b) the new coherent-family action, (c) the missing arrows.

---

### B. `gluing-smoothness--proper-stage-spliced-source-identifications`

#### B.1 Manuscript content

Nothing specific: the manuscript does not discuss the neck dependence of the gluing (it relies on standard gluing,
§A.1). In the references: Oh 15.5.2 "a genuine right inverse … varies smoothly on the gluing parameters (u±, R)" and
the boundary chart `Glue_φ` (Thm 15.5.2 (2)); MS Thm 10.1.2 (i) smoothness in `R`, §10.6. The identifications are
needed to make sense of continuity of `R ↦ (source space at R)`, i.e. to (1) state and prove continuity of the
corrections and of the collar map in `R` (the homeomorphism `e` of broken-collar), (2) compare charts at different
necks (A, local injectivity), and (3) state the Sobolev realization of the collar maps in one frozen norm
(`collar-coverage--sobolev-frame-realizations`, second consumer, `SobolevRealization` `NativeInterface/V2/Sobolev.lean:79`).
C⁰ (not C∞) is what the record asks; it matches the local-S statement.

#### B.2 Lean statement the consumers need

Transcription of the proved local-S action (`TrineHeightGluingSplicedSourceData`,
`Pairwise/TrineHeightGluingSplicedSource.lean:50`; finite form `TrineHeightSourceGluingFiniteFamilyData` +
`exists_sourceData`, `TrineHeightGluingSplicedFinite.lean:38, 51`) to the retained P source
`StripW1p δ ((retainedFrames G φ hw u v).restored R _).nativeChart.planes 4`. Typechecked
(`scratch/GlsStatements.lean`):

```lean
structure StageSplicedSourceData (W : RetainedFrames G φ hw u v) where
  neck : ℝ
  start_le : W.frames.start ≤ neck
  gauges : ∀ a : Ici neck, ContinuousWeightedSourceGaugeFamily
    (fun b : Ici neck ↦ (W.restored b.val (start_le.trans b.property)).nativeChart.planes) a

def ProperStageSplicedSourceIdentifications (G) (φ) : Prop :=
  ∀ {axes εL F aL} (P : OrdinaryStageFamily G φ axes F aL) {δ} (hw : StageWeight G φ P δ)
    (s) (input middle output : mixedStageChord G (P.data s) s) (u v),
    Nonempty (StageSplicedSourceData (retainedFrames G φ hw u v))

def CommonSplicedSourceIdentifications (G) (φ) : Prop :=   -- one neck for the complete carrier
  ∀ … (OriginalLocalPacket …) (BaseModelWeightCap …) (δ < cap) (P) (hw),
    ∃ N, ∀ b : AllStageBrokenConfigurations G φ P,
      ∃ S : StageSplicedSourceData (retainedFrames G φ hw b.left.val b.right.val), S.neck ≤ N
```

`ContinuousWeightedSourceGaugeFamily` (`Pairwise/TrineSpatialGluingGaugeFamilyContinuous.lean:35`) is generic in the
fibre `V` and the plane family, so `sourceEquiv`, readback and operator-norm continuity of the ambient readers follow
as for S (`TrineHeightGluingSplicedSource.lean:78, 86, 95`).

#### B.3 Inventory

* Generic machinery (reusable as is): `ContinuousWeightedSourceGaugeFamily` and
  `projectionContinuousWeightedSourceGaugeFamily` `TrineSpatialGluingGaugeFamilyContinuous.lean:35, 65` (input: projector
  profiles `p, dp : α → Bool → ℝ →ᵇ End(V)`, continuous in the parameter, smooth in `s`, `dp = deriv p`, idempotent,
  `p v = v ↔ v ∈ planes`); `WeightedSourceGauge` `TrineSpatialGluingProjectionGaugeSource.lean:38`; jet fields and
  inverses `TrineSpatialGluingGaugeJet{Fields,Inverse,Operators}.lean`, `GaugeFamily{Formula,Profiles,Source,Operators}.lean`
  (≈1,700 lines).
* S-specific part that P must redo: `exists_splicedProjectionProfiles` `TrineHeightGluingSplicedProfiles.lean:54` and
  `TrineSpatialGluing{TraceProjection*,SplicedProfiles,SplicedProjection,SplicedCentral,SplicedAlignment}.lean`
  (≈1,100 lines). S planes `chordSplicedPlanes … I.left_alignment I.right_alignment B` use alignments FIXED in the neck.
* P planes: `RestoredPreglue.nativeChart` `Pairwise/OrdinaryStagePreglueEquation.lean:109` = chart of
  `CoefficientSection` `OrdinaryStagePreglueSection.lean:157` on the planes
  `mixedStageCompatibleCoreSpatialPlanes G φ axes m T` `MixedStageCompatibleCoreSpatialPlanes.lean:90` (brane tangent
  planes at the boundary points of the preglue, read in the edge frame of the transport `T`).
* Retained data: `RetainedFrames` `StageGluing/Frames/Retained.lean:53` (`restored_map`, `restored_transport`: matrices
  of the restored transport = `frames.transport R`), `retainedFrames := Classical.choice …` `Frames/Main.lean:90`;
  `PreglueFrameFamily` `Frames/Interfaces.lean:207`: `map`, `transport`, `leftAlign R` constrained only by
  `leftAlign_mem`, `rightAlign_eq`, `left_eq`/`right_eq` (`T_R(s) = Tu(s+R)·leftAlign R` for `s ≤ −1`), `leftAlign_tendsto`,
  `window_tendsto`, `jet_le` — no continuity in `R`. A `SphereStripTransport` (`Floer/V4/PairExistence/StripSphereTransport.lean:178`)
  only fixes `matrix q · u(mid) = u(q)`: the alignment is free up to a rotation about the midpoint value, per `R`.
* The explicit construction: `Frames/Transport/Main.lean:74` (`splicedPreglueFrames`): `map R` = the unique original
  preglue (`PhysicalPreglue` `Pairwise/OrdinaryStagePreglue.lean:104` pins `chordFlowChartPreglue … R` on the closed
  strip; base: `BasePregluePacket.map_formula` `OrdinaryStagePreglueBase.lean:213ff`), `transport R = splicedTransport`
  (`Transport/JetBound.lean:73`, explicit spliced frame `spliceFrame c f (U(q), Tu(q+R)Euᵀf, Tv(q−R)Evᵀf, β(q))·Π_R`),
  `leftAlign R = (endLeft Tu)ᵀ · (spliceDataAt … ).align c` (`Transport/Main.lean:101`, `Transport/Instance.lean:310`):
  all explicit in `R`. `retainedFrames` does NOT retain this construction (it chooses from
  `Nonempty (RetainedFrames …)`, `Frames/Main.lean:77`, via the existential `UniformPreglueFrames` `Frames/Interfaces.lean:283`).
* Downstream use of `retainedFrames`: URI `RetainedUniformRightInverse` `RightInverse/Retained/Interfaces.lean:118` (its
  docstring: "`retainedFrames` is a `Classical.choice`; only its record fields are available"), pair correction,
  completed correction, recovery — all stated for the literal `retainedFrames G φ hw u v`; as far as checked
  (URI docstring; `exists_correction_threshold` uses only `retainedInverse_and_estimate`; the recovery lemmas
  `retainedFrames_nativeStrip`, `tendsto_retainedTrial_…` take an arbitrary `W : RetainedFrames`) the proofs use record
  fields only, so adding fields and re-choosing should not break them (to be confirmed by the rebuild).
* S, for comparison: `chordSplicedPlanes` (`Floer/V4/PairExistence/SpatialChordSpliceCompatibility.lean:165`) is an
  explicit formula in the neck with alignments `eL, eR` fixed in `TrineHeightGluingInverseFamily`
  (`TrineHeightGluingInverse.lean:61`) — this is why the S action could be proved.

#### B.4 Verdict for B: blocked by B0; closable by this lane after B0

**Why blocked.** A `ContinuousWeightedSourceGaugeFamily P a₀` has `base_forward = 1` and a norm-continuous forward field
whose gauges map `P a₀` onto `P b`; hence `P b → P a₀` as `b → a₀`. So B implies continuity in `R` of the retained
planes, which depend on `frames.transport R` (through the edge frame) and are not determined continuously by the
fields of `RetainedFrames`. For the chosen `retainedFrames` the statement is unprovable (consistent with a family whose
`leftAlign R` jumps).

**B0 (missing object, proposed new Open action, e.g. `strip-gluing--stage-neck-continuous-frames`).** Strengthen the
frame family by neck-continuity clauses and re-choose `retainedFrames` from the strengthened structure:
* C⁰: `Continuous (fun R : Ici start ↦ frames.map R)` in `C(Square, Pt)` and, per dart,
  `Continuous (fun R : Ici start ↦ ((frames.transport R _).coords d).matrix)` in `C(Square, M₃)` (typechecked as
  `NeckContinuousFrames`, `scratch/GlsStatements.lean`);
* C¹-in-`s`: for every `R₀`, `ε > 0`, eventually for `R → R₀`, `sup_{z ∈ closedStrip}` of the difference of the first
  strip derivatives (ambient `ι ∘ stripMap (frames.map R)` and the transport matrices) is `≤ ε` (needed for the
  derivative profiles `dp`).
Proof from the explicit construction: the preglue is `u(s+R)` / `v(s−R)` off the window and an explicit chart blend
on it; translation is uniformly continuous in `R` uniformly in `s` because `u, v` and their first two derivatives have
limits at `±∞` (bounded jets: `FixedStripFrames`, `StripFrameJetBound` `Frames/Interfaces.lean:161, 173`); the spliced
frame and `Π_R` are explicit continuous expressions under the `Good` condition. Lean: add fields to
`PreglueFrameFamily` (or a structure extending it) and `RetainedFrames`; prove them in `Frames/Transport`; change
`UniformPreglueFrames` and `nonempty_retainedFrames`; rebuild the whole `StageGluing` chain (Frames, Nonlinear,
RightInverse, Correction, BaseCorrection, Recovery: statements unchanged, proofs use fields only). Size ≈1,100–2,200
new lines + a mechanical rebuild (≈30k lines) + referee. Risk medium (bookkeeping of the `if hR : start ≤ R` wrappers
and of the compactified-square topology at the ends). This changes the witness behind `retainedFrames` and hence the
object of the published Formalized actions (uniform frames, URI, pair/completed correction, the six recovery actions)
although their statements and proofs stay the same: a user/referee decision.
Alternative without re-choosing: generalize the URI/correction statements from `retainedFrames` to every
`W : RetainedFrames` and work on a new continuous `W` — more edits, same rebuild.

**B after B0 (closable).** Packages:
* B1 Profiles (≈1,200–2,200 lines, medium risk): for each pair, `p, dp : Ici start → Bool → ℝ →ᵇ End(Fibre)`,
  `Fibre = Dart E → EuclideanSpace ℝ (Fin 2)`: orthogonal projector onto
  `mixedStageCompatibleCoreSpatialPlanes G φ W.axes (core of frames.map R) (frames.transport R) side s`
  (the brane tangent projector at the boundary point, conjugated by the edge frame; vertex brane `G.vertexConstraint`
  on `false`, stage brane `edgeStage s` on `true`), smooth in `s`, `dp = deriv p`, sup-continuous in `R` from B0.
  Template: `exists_splicedProjectionProfiles` and the `TraceProjection*` modules (S, round trine planes).
* B2 Wrapper (≈200–400 lines, low risk): `StageSplicedSourceData` via `projectionContinuousWeightedSourceGaugeFamily`;
  `sourceEquiv`, readback, continuity corollaries; the common neck over the finite carrier from
  `finite_allStageBrokenConfigurations` (restriction of a gauge family from `Ici neck` to `Ici N`, ≈50 lines).
* Audit + referee.
Order: B0 → B1 → B2 (B1 can start on the C⁰/C¹ statements of B0 as hypotheses, then be instantiated).

Record honesty: B's only input `strip-gluing--stage-completed-correction` is not what B needs (B concerns source
spaces; the carrier for the common neck comes from the packet). The real missing input is B0. The local-S statement
says "The local-S construction is not the P application" — correct: S planes have neck-independent alignments, P
planes do not.

---

### 5. Overlap (checked 23:20 CET)

* `origin/main:blueprint/coordination.md`: no claim mentions `gluing-uniqueness`, the spliced-source actions,
  `broken-collar` or `collar-coverage`. Active claims: this lane (base correction + six recovery, in referee);
  Codex `cbf0f` (ordinary boundary coefficients `pair-square--boundary-weight-identity`, `--disc-boundary-weight`,
  `--curved-identity`; draft 63b5d6e on `origin/codex/paper-frontier-20261205-cbf0`, its evidence says "Reverse
  smoothing, uniqueness, collars and complete boundary coverage remain open" — no overlap); Codex `33b22` (base
  limiting conservation → `energy-equality`, `class-stabilization`; `origin/codex/base-limiting-conservation-20261205-33b22`);
  Codex `5fb234` (cylindrical aligned references); completed lanes only.
* `origin/codex/paper-native-gluing-20261205` (completed): pointwise `RestoredStageCorrectionData` family and
  finite assembly; states "coherent neck dependence, collars … remain separate". No overlap.
* PaperLib reuse campaign on main (9f0c7f2, 3b2dd8d, 0832b3d, 29de8cf): residual stability for retained corrections,
  observed native quotient chart cocycles; frontier report rows 8/9 (A "useful-adapter", B "native-construction").
  Supporting only; no claim.
* Shared checkout, untracked files of other sessions: the paused native-quotient-coverage lane (listed in §A.3; paused
  by explicit user request at 14:02 UTC, resume needs the user) — its single-strip phase fixing and nearby shift orbits
  are the one-strip analogue of P4, and its output is an input of broken-collar; `ProperStage*`,
  `NativeSelectedStagePhysicalMassBudget*`, `NativePhysical*Bubble*`, `ContinuationWeight/ZeroHamiltonianEnds*`
  (index-two bubbles, continuation) — unrelated.
* Nobody is doing A or B or any part of them (B0, coherent family, transversality).

### 6. Recommended order for this lane after the current publication

After the publication the Open actions with all inputs Formalized are: A, B, `mixed-regularity--native-quotient-coverage`
(paused lane), `energy-equality` (Codex 33b22 conservation inputs), `local-index-gluing--disc-face-index` (blocked:
no smoothing family), `pair-square--boundary-weight-identity`, `pair-square--disc-boundary-weight` (Codex cbf0f),
`cylindrical-test-curves--aligned-reference-cylinder` (Codex 5fb234). On the path to `collar-coverage--broken-collar`
and `strip-gluing` only A, B and native-quotient-coverage remain; A and B are not actually ready (above).

1. **B0, then B** (this lane owns `StageGluing/Frames`): propose the new Open action B0 with a referee, prove it from
   the explicit construction, re-choose `retainedFrames`, rebuild, then B1/B2. Unblocks B (Formalized),
   `collar-coverage--sobolev-frame-realizations` (one of its two Open-input families) and the coherent family.
   Total ≈2.5–4.8k new lines + rebuild. Needs the user's agreement to re-choose `retainedFrames`.
2. **Record decisions** (user/referee, before more proof): restate A as "(ii)+(iii) for one coherent
   phase-normalized family"; add the coherent-family action; fix A's and B's arrows.
3. **Coherent phase-normalized corrections (P1–P3), then A (P4)**: ≈3.3–6.3k lines, medium–high risk; the S part of
   A needs the same steps on the S data (S already has B and local continuous inverses).
4. Ask the user whether to resume the paused native-quotient-coverage lane (input of broken-collar, collar-coverage,
   collar-coherence, compactification); not this lane's.


---

## Plan: neck continuity of the retained frames

Source: `research/agents/weight_actions/coherent/neck-continuity-PLAN.md`

## B0: neck continuity of the retained frames (architect `b0a`, 6 Dec 2026)

Status: **statements frozen and strictly built. The existence theorem is not proved (planned, N1–N6).**
`retainedFrames` has not been redefined. No existing file was edited. No git command that changes
anything was run.

### 0. Verdict

1. **Design (confirmed, with one addition).** Keep `PreglueFrameFamily` and `RetainedFrames` as they
   are. Add a Prop-valued structure `NeckContinuousFrames W` with five clauses: `map`, `matrix`,
   `leftAlign`, `rightAlign` and `jet` (the C¹-in-(s,t) clause). Add the existence Prop
   `ExistsNeckContinuousRetainedFrames G φ`. Both are frozen and strictly built. The later change is
   one definition body in `Frames/Main.lean`.
2. **The redefinition is safe for the published statements.** All statements and proofs stay the
   same. There are 204 code occurrences of the term `retainedFrames`, in 29 files. Every one uses it
   only as a term, a record projection, or the `W` of a lemma that holds for every `W`. Nothing
   unfolds it or uses `Classical.choice_spec` on it. Only `Frames/Main.lean` changes. The rebuild
   covers 64 modules, about 30 minutes of serial compile.
3. **New obstruction, not in the survey.** Action B as the survey states it
   (`ContinuousWeightedSourceGaugeFamily` on the literal planes `(W.restored R _).nativeChart.planes`,
   which needs `base_forward = 1` and norm-continuous fields) **cannot be proved for any retained
   family, including the explicit spliced one.**
   - Those planes read the model fibre through the Mathlib chart frame of the unit sphere at the
     transport base point `U_R(½,½)`.
   - That chart is `stereographic' 2 (-x)`. Its orthonormal basis is `stdOrthonormalBasis` of `xᗮ`,
     a `Classical.choice`. Even its orientation is not determined.
   - The base point moves with the neck length `R`.
   - B0 is chart-free on purpose: it is about ambient positions and matrices. **B0 is sufficient for B
     after a constant fibre isometry `Θ_R ∈ O(2)^D` per neck (the "twist", §4).** B's frozen
     statement has to change to this twisted form. **This needs a user/referee decision before B1.**
4. **Proof plan.** Packages N1–N6, about 1.7–3.0k new lines plus an audit. The main risk is N5, the
   uniform convergence of the jets. The twist adds about 200–400 lines to B1.

### 1. Design decision and reasons

* Keep the structures and add a predicate rather than add fields to `PreglueFrameFamily` or
  `RetainedFrames`. Adding fields would change the type of every published statement's object, and
  every structure literal would need new arguments. With a predicate, the only edit to published code
  is the body of `retainedFrames`, plus one theorem `retainedFrames_neckContinuous`.
* **The clauses are ambient and chart-free.** They cover:
  - the literal preglue in `C(Square, Pt)`;
  - the transport matrices in `C(Square, M₃)`;
  - the two alignments in `M₃`;
  - the true first jet `mixedStageCompatibleCoreSpatialJetAt`: time, raw positions, matrices, and
    their within-derivatives in both strip directions.

  These are the quantities the existence proof can actually make continuous, and the ones every
  later consumer needs: the projector profiles `p` and `dp` of the trace planes, the jet background of
  the restored equation, and the coefficients.
* The neck set is the whole ray `[W.frames.start, ∞)`, with the subspace topology of ℝ.
  - `map` and `matrix` use the compact-open topology on the compact square. This is uniform in
    `(s, t)`, including both compactified ends.
  - `jet` is `TendstoUniformlyOn` on the whole closed strip at every base neck `R₀`, as `R → R₀`
    inside the ray.
  - Nothing is uniform in the pair: there is one predicate per pair, and the finite carrier is
    handled by B2.
* `leftAlign` and `rightAlign` follow from `matrix` together with `left_eq`/`right_eq`, or from
  `rightAlign_eq`. They are kept as fields because the URI and exterior patches consume the
  alignments directly, and they cost about 20 lines.
* `map` and `matrix` would follow from `jet` by density of the strip in the square. They are kept
  explicit because B1 needs them on the compact square, including the ends.

### 2. Frozen statements (verbatim)

File `JainFirst/Unconditional/StageGluing/Frames/NeckContinuity/Interfaces.lean`, namespace
`JainFirst.Unconditional.StageGluing.Frames.NeckContinuity`. Section variables are the implicit data of
`RetainedFrames` (`G φ axes₀ ε F aL P δ hw s input middle output u v`).

```lean
-- :64
abbrev NeckRay (W : RetainedFrames G φ hw u v) : Type := Ici W.frames.start
-- :68
abbrev neckCore (W : RetainedFrames G φ hw u v) (R : NeckRay W) : MixedStageCompatibleCoreMap G s :=
  FullPhysicalPreglue.core G ((W.frames.construction R.val R.property).physical G φ P)
-- :76
abbrev neckJet (W : RetainedFrames G φ hw u v) (R : NeckRay W) (z : ℝ × ℝ) :
    RoundGraphSpatialJetFeatures E :=
  mixedStageCompatibleCoreSpatialJetAt G W.axes (neckCore W R) (W.frames.transport R.val R.property) z
-- :98
structure NeckContinuousFrames (W : RetainedFrames G φ hw u v) : Prop where
  map : Continuous fun R : NeckRay W ↦ W.frames.map R.val
  matrix : ∀ d : Dart E,
    Continuous fun R : NeckRay W ↦ ((W.frames.transport R.val R.property).coords d).matrix
  leftAlign : ∀ d : Dart E, Continuous fun R : NeckRay W ↦ W.frames.leftAlign R.val d
  rightAlign : ∀ d : Dart E, Continuous fun R : NeckRay W ↦ W.frames.rightAlign R.val d
  jet : ∀ R₀ : NeckRay W,
    TendstoUniformlyOn (fun R : NeckRay W ↦ neckJet W R) (neckJet W R₀) (𝓝 R₀) Floer.closedStrip
-- :119
def ExistsNeckContinuousRetainedFrames {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
    ∃ W : RetainedFrames G φ hw u v, NeckContinuousFrames W
```

* Strict build: `leanq.py build … --agent b0a --memory-mb 8192`, exit 0, no output (`b0a_interfaces1.log`).
* Audit `NeckContinuity/InterfacesAudit.lean`: enforced three-axiom guards for `NeckContinuousFrames`,
  `ExistsNeckContinuousRetainedFrames` and `neckJet`. Strict build exit 0 (`b0a_audit1.log`). There are
  no theorems in `Interfaces.lean`.

### 3. Where the current existence proof loses continuity

The original construction is explicit. Continuity is lost in three places:

1. **`Frames/Transport/Main.lean:74–114` (`splicedPreglueFrames`) — the main loss.** It builds the
   explicit family and then exports only `Nonempty (PreglueFrameFamily …)`, through the Props
   `SplicedPreglueFrames` (`Frames/Interfaces.lean:265`) and `UniformPreglueFrames` (:283). After that:
   - `nonempty_retainedFrames_of_packages` (`Frames/Retained.lean:96–108`) re-extracts some `W`;
   - `retainedFrames := Classical.choice (nonempty_retainedFrames …)` (`Frames/Main.lean:90–98`) picks
     an arbitrary element of `RetainedFrames`.

   The fields of `RetainedFrames` leave a lot free:
   - `leftAlign R` is constrained only by `leftAlign_mem` and `leftAlign_tendsto`;
   - on the window `|s| ≤ 1` the transport is constrained only by `jet_le`, `window_tendsto` and being
     a rotation transport, so it is free up to a q-dependent rotation about `U_R(q)`.

   So the chosen family may jump in `R`.
2. **`Transport/Main.lean:84–86`: `mp R := (∃ m, OriginalConstruction … R m).choose`.** This is a
   per-neck choice of the literal preglue. It is harmless: the preglue is unique at every neck. At
   height stages `PhysicalPreglue` pins `stripMap m = chordFlowChartPreglue …`
   (`Pairwise/OrdinaryStagePreglue.lean:109`); at the base stage `BasePregluePacket.map_formula`
   (`Pairwise/OrdinaryStagePreglueBase.lean:227`) does. Both pin the map on the closed strip, and the
   strip is dense in the square. The missing piece is a lemma (N1). The `map` clause even holds for
   the **current** `retainedFrames` once N1 and N3 are proved.
3. **`Frames/Retained.lean:107`: `choose B … using hB`.** This is a per-neck choice of the restored
   preglue. It is harmless for B0, because what B0 and its consumers read is pinned:
   - the planes are pinned by `restored_map`, `restored_transport` (the matrices) and
     `UniformlyFramed.1` (auxiliary axes `= W.axes`);
   - the background is pinned on the closed strip by `background_eq`;
   - the offset is pinned a.e. by `offset_ae`;
   - the tube is pinned by `compactTube_eq` and `compactTube_pullback`.

   What remains free is the radius (`≥ W.radius`) and the domain `U`.

The explicit alignment `leftAlign R = (endLeft Tu)ᵀ · spherePairRotationMatrix (U_R(½,½)) c`
(`Transport/Main.lean:101–103`, `Transport/Splice.lean:122`) and the explicit matrix
`spliceFrame c f (U_R(q), Tu(lengthShift R q.1, q.2) Euᵀ f, Tv(lengthShift (-R) q.1, q.2) Evᵀ f, β(q.1)) · Π_R`
(`Splice.lean:117–125`) are continuous in `R`. Only the continuity lemmas are missing (N4). The tools
exist: `continuous_lengthShift` (jointly in shift and point, `Floer/CompactLengthShiftCore.lean:66`),
`contDiffOn_spliceFrame` on `spliceOpen` (`SpliceFunction.lean:76`), and `Good` gives
`blend·blend ≥ 1/4` and non-antipodal `U_R(½,½)` and `c`.

### 4. The chart frame: why the literal planes cannot be neck-continuous, and the twist

* `(W.restored R _).nativeChart.planes` is, by definition, `mixedStageCompatibleCoreSpatialPlanes G φ
  aux core T` (`OrdinaryStagePreglueSection.lean:273–275`).
* That is `branePlaneInFrame brane (edge point) (T.tangentFromModel q)`
  (`MixedStageCompatibleCoreSpatialPlanes.lean:78–90`).
* `tangentFromModel q` is the `mfderiv` of the rotation `T(q)` **at the base point `x = U(½,½)`**, read
  from the model fibre through `chartAt x` (`Floer/V4/PairExistence/StripProductTransport.lean:91–104`).
* Equivalently, in ambient terms (`mixedStageCompatibleCoreSpatialDirection_eq_native`,
  `MixedStageCompatibleCoreSpatialTube.lean:98`, and my scratch lemma below):
  `v ∈ planes ↔ T(q) · ι_x(v) ∈ T brane`, where `ι_x = mfderiv (↑) x : ℝ² → xᗮ`.
* Typechecked by `rfl` (`scratch/B0aChartFrame.lean`, `b0a_chartframe1.log`):
  ```lean
  theorem direction_eq_chartFrame (M) (x) (d) :
      mixedStageCompatibleCoreSpatialDirection G a u M x d =
        M d *ᵥ ofLp (mfderiv (𝓡 2) 𝓘(ℝ, Vec3) (fun y : UnitSphere ↦ (y : Vec3))
          (u.straightened a (stripTransportMidpoint, stripTransportMidpoint) d) (x d))
  ```
* In Mathlib:
  - `chartAt x = stereographic' n (-x)` (`Geometry/Manifold/Instances/Sphere.lean:336, 355`);
  - its basis is `OrthonormalBasis.fromOrthogonalSpanSingleton` (`InnerProductSpace/PiL2.lean:1143`);
  - that is `stdOrthonormalBasis`, a `Classical.choose` per subspace (`PiL2.lean:1058`).

  So `ι_x` is an isometry onto `xᗮ` with an **arbitrary basis, even an arbitrary orientation, for each
  line `ℝx`**. For the literal preglue, `x_R = U_R(½,½)` moves with `R`.
* The transports are in SO(3) (`SphereStripTransport.orthogonal`) and fix the base point, so they can
  absorb an SO(2) change of `ι` but not an orientation flip. Hence:
  - continuity of `R ↦ planes_R` in the model fibre cannot be proved, for any choice of retained
    frames;
  - a `ContinuousWeightedSourceGaugeFamily` of the literal planes forces that continuity (survey
    §B.4), so B as stated in `GlsStatements.lean` (`StageSplicedSourceData`) cannot be proved for any
    choice of retained frames.
* The same chart frame enters the compact tube direction and the coefficients `Gp` and `Fp`.
  Continuity in `R` of the restored equation in model coordinates (needed for action A's coherent
  family) has the same issue.
* Local S has no such issue: `chordSplicedPlanes` (`SpatialChordSpliceCompatibility.lean:165`) is built
  from fixed tubes and a fixed chart, so its neck dependence is pure translation.

**Fix (no change to any existing definition).** Twist by a constant fibre isometry per neck:

* Per dart `d`, set `Θ_{R,d} := ι_{x_R d}⁻¹ ∘ Π_{R,d}ᵀ ∘ ι_{c d}`. Here `c` is the straightened middle
  chord point and `Π_{R,d} = spherePairRotationMatrix (x_R d) (c d)` is the splice alignment of the
  construction. `Θ_{R,d}` is in O(2), possibly orientation-reversing, and constant in `(s, t)`.
* The twisted ambient frame is `T_R(q) Π_Rᵀ ι_c`. For the explicit family this is exactly
  `spliceFrame(c, f)(input_R q) · ι_c`.
* For an abstract `W` with `NeckContinuousFrames`, `Π_R` is computed from `W.frames.map`, so the
  twisted frame is continuous by `map` and `matrix`. It is defined once `x_R` is not antipodal to `c`,
  which holds for large `R` by the proved `uniformPreglueNeckControl`.
* The literal sources are then identified by `Θ_b ∘ g♯_{a→b} ∘ Θ_a⁻¹`, where `g♯` is a continuous
  gauge family of the twisted planes `(planes_b).comap Θ_b`. These maps are genuine isomorphisms of
  `StripW1p δ planes 4` and are isometric up to the gauges. They are C⁰ as read through the ambient
  frames, which do not depend on the chart. All estimates (URI bound, remainder constant, radius)
  transfer verbatim because `Θ` is an isometry.

Typechecked candidate (scratch, `scratch/B0aPackages.lean:280`):

```lean
structure TwistedStageSplicedSourceData (W : RetainedFrames G φ hw u v) where
  neck : ℝ
  start_le : W.frames.start ≤ neck
  twist : Ici neck → ((Dart E → EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))
  ambient_continuous : ∀ (q : ChordInterval × ChordInterval) (x : Dart E → EuclideanSpace ℝ (Fin 2)),
    Continuous fun b : Ici neck ↦ ambientFrame W ⟨b.val, start_le.trans b.property⟩ q (twist b x)
  gauges : ∀ a : Ici neck, ContinuousWeightedSourceGaugeFamily
    (fun b : Ici neck ↦ fun (side : Bool) (t : ℝ) ↦
      ((W.restored b.val (start_le.trans b.property)).nativeChart.planes side t).comap
        (twist b).toLinearEquiv.toLinearMap) a
```

Here `ambientFrame W R q x = mixedStageCompatibleCoreSpatialDirection G W.axes (neckCore W R)
((W.frames.transport R.val R.property).matrixMap q) x`. The `ambient_continuous` clause keeps the twist
honest: the twist cannot hide a jump of the geometry. **Decision needed:** restate B (record and Lean
statement) in this twisted form; the record text says "C0 identifications … actual curved full trace
planes". A's coherent family must likewise be continuous in twisted coordinates.

### 5. What B1 and B2 need from B0

* **B1 (projector profiles).** `projectionContinuousWeightedSourceGaugeFamily`
  (`Pairwise/TrineSpatialGluingGaugeFamilyContinuous.lean:65`) needs `p, dp : α → Bool → ℝ →ᵇ End(Fibre)`
  with `Continuous (fun a ↦ p a b)` and `Continuous (fun a ↦ dp a b)` (sup norm over `s ∈ ℝ`),
  `ContDiff ℝ ∞ (p a b)`, `dp = deriv p`, idempotent, and `p v = v ↔ v ∈ planes♯`. Take
  `p♯_R(side)(s)` to be the orthogonal projector onto `planes♯_R(side, s) =
  {x | T_R(q_s) Π_Rᵀ ι_c x ∈ T_{edge_R(side,s)} brane}`. Each B1 input comes from:

  | B1 input | Source |
  |---|---|
  | sup-continuity of `T_R` on the boundary lines | `matrix` (uniform on the square) |
  | sup-continuity of `Π_R`, `x_R = U_R(½,½)` and the edge points | `map`, plus continuity of straightening in the compact-open topology |
  | `dp`: sup-continuity of `∂_s T_R(q_s)` and `∂_s U_R(q_s)` on the lines `t = 0, 1` | `jet` (restricted to the boundary lines) |
  | smoothness in `s` | `matrixMap_smooth`, `straightened_smooth` (pointwise in `R`) |

  Extra B1 lemmas, not continuity:
  - planes pinning: `nativeChart.planes = mixedStageCompatibleCoreSpatialPlanes G φ W.axes (neckCore W R)
    (W.frames.transport R _)`, via `import all` of `OrdinaryStagePreglueSection` and
    `OrdinaryStagePreglueEquation`, `restored_map`, `restored_transport`, `UniformlyFramed.1`, and
    `SphereStripTransport` ext (its only data field is `matrix`);
  - `ι_x` is an isometry: Mathlib `hasFDerivAt_stereoInvFunAux` (`Sphere.lean:139`) plus the basis repr;
  - the `fderivWithin` jet slot along the boundary direction equals `deriv` of the restriction;
  - smoothness of the brane projector in the point.

  **Sufficient.**
* **B2 (wrapper and common neck).** `StageSplicedSourceData` (twisted) for `retainedFrames G φ hw
  b.left.val b.right.val` for every `b : AllStageBrokenConfigurations G φ P`
  (`BaseCorrection/InterfacesBase.lean:135`). B0 provides `retainedFrames_neckContinuous` for every
  pair. The neck of each pair comes from `uniformPreglueNeckControl` (non-antipodal base point). The
  common neck is the maximum over the finite carrier (`finite_allStageBrokenConfigurations`), followed
  by restricting the gauge families from `Ici neck` to `Ici N`. **Sufficient.**
* **Later (coherent corrections, action A).** Continuity of the background (from `jet`), of the
  twisted coefficients `Θ⁻¹ Gp(·, Θ ·)` (from `jet`, the twist, and smoothness of `Gp`/`Fp` on a compact
  domain), and of the offset. The offset is supported in `|s| ≤ 1`, because the residual vanishes for
  `|s| > 1` (last clause of `PhysicalPreglue`), so its continuity follows from `jet` on the window. No
  further B0 clause is foreseen, so the redefinition should be needed only once.

### 6. Proof packages (acceptance statements typechecked: `scratch/B0aPackages.lean`, `b0a_scratch4.log`)

All are Props in the scratch file (line numbers there). Future modules go in
`Frames/NeckContinuity/`. None of them may import `Frames.Main`, because `Main` will import their
assembly.

| Id | Statement (scratch line) | Content | Size | Risk |
|---|---|---|---|---|
| N1 | `OriginalConstructionUnique` (:49) | `OriginalConstruction … R m → … R m' → m = m'`. Cases height/base; both sides `EqOn` the same formula on the closed strip; density (`denseRange_stripParameter.equalizer`, as in `Native/StripAnalysis/AmbientWeightedTopology.lean:47`). | 80–150 | low |
| N2 | `SplicedFormula` (:83), `ExistsSplicedFormulaFamily` (:112) | Copy of the `splicedPreglueFrames` term, keeping the witness: for every `N₀` a family with `N₀ ≤ start`, `Good` on the whole ray, matrices `= splicedTransport` matrices, `leftAlign = endLeftᵀ · align`. | 150–250 | low |
| N3a | `LiteralPreglueJointlySmooth` (:170) | On `|s| ≤ 2` the raw straightened preglue is one jointly `C^∞` function of `(R, z)` from some `N` on. Height: chart blend `chordFlowChartPreglue`; base: `basePreglueFormula` (vertex assembly of the same blends). Check the local-S parameter-smoothness modules first (`TrineSpatialGluingSmoothParameterBackground.lean`, `TrineSpatialGluingParameterBackground.lean`); they handle the same `chordFlowChartPreglue`. | 250–500 | medium |
| N3 | `OriginalConstructionContinuous` (:61) | From `N₀` on, every ray of certificates is continuous in `C(Square, Pt)`. Exterior: `m q = u.map (lengthShift R q.1, q.2)` on `q.1 ≤ stripParameter (-1)` (and the right analogue), with joint continuity of `lengthShift`. Window: N3a. Glue on the closed cover of the square; `ContinuousMap.curry`. | 200–400 | medium |
| N4 | `SplicedMatricesContinuous` (:127) | From N2 and `map` continuity: continuity of straightening in `C(Square, ·)`, `spliceFrame` on `spliceOpen` (`Good`), `spherePairRotationMatrix` off the antipode (`Good`, second clause), `lengthShift`; `rightAlign` via `rightAlign_eq`. | 250–450 | low–medium |
| N5a | `FixedJetTranslationContinuous` (:188) | The true jet of a fixed straightened strip in a certified transport is uniformly continuous under `s`-translation: the value and derivative slots have limits at both ends. Raw `C¹` tail decay as in `Neck/HeightStrips.lean:44` (from `StageWeight`) and `Neck/BaseStrips.lean:44` (local strips); matrix tails from `SphereStripCertifiedTails` and `StripProductTransportTailC1`; pattern `exists_jetBackground_of_raw_tails` (`OrdinaryStagePreglueRawBackground.lean:51`). | 300–500 | medium–high |
| N5 | `SplicedJetsContinuous` (:145) | Cover the closed strip by `s < -1`, `|s| ≤ 2` and `s > 1`. Exteriors: the jet is the translated fixed jet times the alignment (`hasFDerivWithinAt_translate`, `Transport/Derivative.lean:40`; N5a; N4 for the alignments). Middle: joint `C¹` of the explicit formulas (N3a and `spliceFrame`) on a compact `(R, z)`-set, then Heine–Cantor; identify `fderivWithin` with the partial derivative (`uniqueDiffOn`). | 400–700 | medium–high |
| N6 | `Assembly` (:205) ⟹ `ExistsNeckContinuousRetainedFrames` | Axes (`exists_stageAxes`), fixed certified transports with jet bounds (`fixedStripFrames`), neck control (`uniformPreglueNeckControl`), N2 with `N₀` above all thresholds, restored preglues via `PreglueFrameFamily.exists_retained` (`Frames/Assembly.lean:120`) and `Sections.retainedFramedCoefficientSections`, then the clauses from N3–N5. | 100–180 | low |
| Audit | — | Three-axiom guards and `example`s for every package theorem. | 60–100 | — |

Total about 1.7–3.0k lines.

* **Order:** N1 ∥ N2 ∥ N3a ∥ N5a → N3, N4 → N5 → N6 → audit → statement referee → user decision →
  redefinition and rebuild.
* **Parallel agents:**
  - A: N1 + N2;
  - B: N3a, then N3;
  - C: N5a;
  - D: N4, then N5, after the N2/N3a statements are compiled;
  - N6 last.

### 7. The later one-definition change, use sites, rebuild

**Change (only `JainFirst/Unconditional/StageGluing/Frames/Main.lean`):**

* Imports (lines 3–6): add `public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Main`.
  That module contains N6 and `exists_retainedFrames_neckContinuous`, the instance of
  `ExistsNeckContinuousRetainedFrames G φ` at `hw u v`.
* Lines 88–98: replace the body `Classical.choice (nonempty_retainedFrames G φ hw u v)` by
  `Classical.choose (NeckContinuity.exists_retainedFrames_neckContinuous G φ hw u v)`. The signature
  and binders are unchanged. Optionally update the docstring.
* After line 98, add
  `theorem retainedFrames_neckContinuous … : NeckContinuity.NeckContinuousFrames (retainedFrames G φ hw u v) := Classical.choose_spec _`.
* Keep `nonempty_retainedFrames` (lines 77–86) unchanged; `MainAudit.lean:44–46` audits it.
* `Frames/MainAudit.lean`: add guards for the two new theorems. The existing guard for
  `retainedFrames` (:48) stays `[propext, Classical.choice, Quot.sound]` if N1–N6 use only these.

The shape is simulated and typechecked as `retainedFramesNew` and `retainedFramesNew_neckContinuous`
(`scratch/B0aPackages.lean:220, 229`). A field-only consumer (`exists_remainderEstimate`) compiles
unchanged on the new choice.

**Use sites (checked by reading and by `scratch/b0a_uses.py`; closure by `scratch/b0a_revdeps.py`).** There are 204 code
occurrences of the term `retainedFrames` in 29 files:

* this lane: `StageGluing/{Frames/Main, Frames/MainAudit, RightInverse/Interfaces,
  RightInverse/Retained/{Interfaces, Main, Assembly, Comparison/Main, Exterior/{Main, Onto, Geometry},
  Middle/Main}, Correction/{Interfaces, Main, Audit, ErrorTransfer},
  BaseCorrection/{Interfaces, InterfacesBase, Main, Assembly, PairCorrection, PairCorrectionAudit,
  ErrorTransfer, ErrorTransferAudit}, Recovery/{Interfaces, Family, Main, Pointwise, Invariants, Jets}}`;
* other lanes: `Pairwise/NativeRestoredStageCorrection` (9), `NativeRestoredStageCorrectionFinite` (1),
  `NativeSelectedStageChainFredholmRecovered` (2).

Every occurrence is one of:

* the term in a statement;
* a projection (`.frames.start`, `.restored R hR`, `.axes`, `.radius`, …);
* `let`/`set W := retainedFrames …` (e.g. `RightInverse/Retained/Middle/Main.lean:60`, whose `hWdef`
  is unused; `Exterior/Onto.lean:107, 125`; `NativeRestoredStageCorrection.lean:127`);
* an argument to lemmas quantified over every `W : RetainedFrames`.

There is:

* no `unfold`/`delta`/`simp`/`rw`/`dsimp` with `retainedFrames`;
* no `Classical.choice_spec`, `choose_spec` or `Nonempty.some` on it;
* no mention of `nonempty_retainedFrames` outside `Frames/Main.lean` and `MainAudit.lean`;
* no `import all JainFirst.Unconditional.StageGluing.Frames.Main` anywhere.

Since `Classical.choice` does not reduce, no defeq check can have depended on the old body.

**Impact:** no source change outside `Frames/Main.lean`, `MainAudit.lean` (new guards) and optional
docstrings. Stale wording to update at publication:
* `RightInverse/Retained/Interfaces.lean:25` ("`retainedFrames` is a `Classical.choice`");
* the module docstring of `Frames/Main.lean`;
* the evidence of `strip-gluing--stage-uniform-frames`.

The modules `NativeRestoredStage{Native,Class,Energy,EnergyAdd,Equation,Recovery}` and
`NativeBaseStagePreglue{Class,Energy}` have `retainedFrames_*` names but take an arbitrary `W`. They are
not in the closure and need no rebuild.

**Rebuild:** the reverse import closure of `Frames.Main` has 63 modules, all tracked, about 11.9k lines.
* 42 are in `StageGluing` (Frames/MainAudit, RightInverse/Retained, Correction, BaseCorrection, Recovery);
* 21 are other lanes' `Pairwise` modules: `NativeRestoredStage{Correction, CorrectionAudit,
  CorrectionFinite, Displacement, Convergence, ConvergenceAudit, ResidualStability,
  ResidualStabilityAudit}`, `NativeBaseStageRetained{Neck, Comparison, Exterior, ExteriorInverse,
  ExteriorInverseFredholm, ExteriorInverseGeometry, Inverse, InverseAudit, InverseSelection,
  InverseWeight, Audit}`, `NativeSelectedStageChainFredholm{Recovered, Audit}`.

That is **64 modules with `Frames.Main` itself**. The last successful build times add up to about
1,750 s (58 of 64 have receipts), so about 30–35 minutes serial. The new `NeckContinuity` proof modules
come on top. `rebuild_folder.py` covers only the `StageGluing` part; the 21 `Pairwise` modules need
their own ordered leanq builds by the coordinator. They are other lanes' files: their sources are
unchanged, but their artifacts are republished.

### 8. Risks

* **Chart frame (decided by the user/referee, not by proof).** B and A must be stated in twisted
  coordinates (§4). Without that decision B1 cannot be finished; with it, B1 grows by about 200–400
  lines (the isometry `ι_x`, the construction of `Θ`, `ambient_continuous`).
* **N5/N5a:** decay of the first derivatives of the fixed straightened strips and of their transports
  at both ends, for the height stages (from `StageWeight`) and the base stage (from local strips).
  Bookkeeping at `|s| = 1` is avoided by the overlapping cover.
* **N3a:** joint smoothness of the chart blend in the neck parameter. The blend must stay in the chart
  target, which is why each statement carries a threshold `N₀`; the base stage needs the vertex
  assembly.
* **Dependent types:** `W.frames.transport R hR` lives over the core of `construction R hR`.
  Statements use `R : Ici start` and proof irrelevance, and it typechecked.
* **Rebuild of other lanes' modules:** needs coordination, but their sources do not change.
* **Object change:** the uniform frames, URI, pair/completed correction and six recovery actions will
  refer to a different chosen family. Their statements and proofs are unchanged. The blueprint evidence
  needs a sentence; the coordinator decides that with the referee.

### 9. Verdict on the redefinition

**Safe.** After N1–N6 the only source change is the body of `retainedFrames` in `Frames/Main.lean`,
plus one import and one new theorem. Every published statement keeps its literal text, and every proof
compiles unchanged, because no proof depends on the definitional value of `retainedFrames`. The rebuild
of the 64 modules re-checks this. Nothing breaks.

What it does **not** do on its own: it does not make B as surveyed provable. B must be restated with
the chart-frame twist (§4). That is a user/referee decision to take before B1 starts, ideally before the
redefinition, so that any extra clause can go into the same rebuild. None is foreseen.

### 10. Files, builds, logs, resume

* `JainFirst/Unconditional/StageGluing/Frames/NeckContinuity/Interfaces.lean` (128 lines): strict build
  exit 0 (`b0a_interfaces1.log`, empty).
* `JainFirst/Unconditional/StageGluing/Frames/NeckContinuity/InterfacesAudit.lean` (26 lines): strict
  build exit 0 (`b0a_audit1.log`, empty).
* Scratch checks (`leanq.py check`), both exit 0:
  - `scratch/B0aPackages.lean`: `b0a_scratch1.log` (missing `open Matrix`), `b0a_scratch2.log`,
    `b0a_scratch3.log`, `b0a_scratch4.log` (final);
  - `scratch/B0aChartFrame.lean`: `b0a_chartframe1.log`.
* **Resume point:** the next step is the user/referee decision on the twisted B, then packages
  N1, N2, N3a and N5a in parallel (statements in `scratch/B0aPackages.lean`).

### 11. Follow-up (6 Dec, coordinator's requests): packages promoted, N6 assembled

All strict builds below were run with `leanq.py build … --agent b0a --memory-mb 8192` and exited 0 with
empty logs. None of these modules imports `Frames.Main`.

| Module | Lines | Content | Log |
|---|---|---|---|
| `Frames/NeckContinuity/Packages.lean` | 232 | the nine package statements (N1–N5a); the texts are byte-identical to `scratch/B0aPackages.lean` (checked by script); only the namespace changed, from `…NeckContinuity.Scratch` to `…NeckContinuity`, and each docstring gained a "consumed by" line; it imports only `NeckContinuity.Interfaces` and `Frames.Transport.Main` | `b0a_packages1.log` |
| `Frames/NeckContinuity/Assembly.lean` | 74 | **proved** `existsNeckContinuousRetainedFrames_of_packages (hN2 : ExistsSplicedFormulaFamily G φ) (hN3 : OriginalConstructionContinuous G φ) (hN4 : SplicedMatricesContinuous G φ) (hN5 : SplicedJetsContinuous G φ) : ExistsNeckContinuousRetainedFrames G φ`; the retained record is built here (see below) | `b0a_assembly1.log` |
| `Frames/NeckContinuity/Retained.lean` | 80 | `retainedFramesOf G φ hEx hw u v := Classical.choose (hEx hw u v)` (same binders as `retainedFrames`), `retainedFramesOf_neckContinuous` (its specification), `retainedFramesOf_remainderEstimate` (a record-field consumer, unchanged) | `b0a_retained1.log` |
| `Frames/NeckContinuity/AssemblyAudit.lean` | 78 | enforced three-axiom guards for the four declarations above; `example`s: N2–N5 ⟹ the frozen existence statement, and the planned theorem `retainedFrames_neckContinuous`, proved by the specification lemma for a simulated `retainedFramesSim` with the same binders | `b0a_assemblyaudit1.log` |

**How N6 builds the retained record.** All inputs below are already proved:

* `exists_stageAxes`;
* `fixedStripFrames` (twice: once for `u`, once for `v`);
* `uniformPreglueNeckControl`;
* the family of N2, started at `max N₃ N₅`;
* `PreglueFrameFamily.exists_retained` with `Sections.retainedFramedCoefficientSections`, then
  `choose`, as in `nonempty_retainedFrames_of_packages`.

The clauses then come from N3 (`map`, applied to `W.start`, `W.map`, `W.construction`), N4 (`matrix`,
`leftAlign`, `rightAlign`) and N5 (`jet`). **Nothing is left for N6.**

* **Remaining work:** the four package theorems N2–N5. N1 is consumed only inside N3, and N3a and N5a
  only inside N3 and N5.
* **Closing:** `existsNeckContinuousRetainedFrames G φ := existsNeckContinuousRetainedFrames_of_packages G φ
  N2 N3 N4 N5`.
* **The later change in `Frames/Main.lean`:**
  - body `retainedFramesOf G φ (NeckContinuity.existsNeckContinuousRetainedFrames G φ) hw u v`;
  - new theorem `retainedFrames_neckContinuous := retainedFramesOf_neckContinuous G φ _ hw u v`;
  - one import (the module that proves `existsNeckContinuousRetainedFrames`; it must import
    `Assembly.lean` and `Retained.lean` and must not import `Frames.Main`).

**No statement changed versus the scratch.** A naming note for whoever writes the closing: the
existence theorem is meant to be `existsNeckContinuousRetainedFrames`, the instance of the frozen Prop.
§7 calls the same object `exists_retainedFrames_neckContinuous`; either name works.

`Frames/NeckContinuity/Unique.lean` and `Spliced.lean` (N1 and N2) belong to the proof agents. I did
not touch them.


---

## Statement referee of the record change

Source: `research/agents/weight_actions/coherent/referee/REPORT.md`

## Statement referee `chref` — record change `edits_coherent.py` (consult 024), 6 Dec 2026

Draft: `research/agents/weight_actions/edits_coherent.py`, sha256 ff5a7d8973d4c568… (unchanged during the review).
Exact replacement texts: `research/agents/weight_actions/coherent/referee/chref_patch.py` — a patch module over the
draft (loads it, then changes NEW / EDITS / PRUNE / ANCHORS / CHANGE / REPORT / VERIFICATION). It is the exact text of
every H/M change below; the drafter folds it into the draft (or applies the draft through it).

### 1. Verdict

**Apply after the listed changes** (H1–H4 block; M1–M12 must be in the same edit). The P and S construction chains,
the six recovery applications, nonstationarity, B0, the twisted B, injectivity with its calibration obligation and
local fullness on the open ray follow the recording rule closely, and every Q1/Q2 prohibition is respected. Blocking:
two bundles of independent unfinished conclusions (the base-stage relative index inside the P index-two action; S and P
together in injectivity and in local fullness), an obsolete local-S pointwise branch kept on the collar "pending a
decision", and a collar record that still allows an arbitrary previously retained family A.

### 2. Mechanics

- Draft: `bcd/validate.py` passes (68 anchors): 606 actions, 1381 arrows, 489 Formalized / 113 Open / 4 Conditional
  (origin/main fdabf00: 586 / 1312 / 498-84-4; +29 new, −9 pruned). Dry run on an extraction of origin/main (git
  archive; NeckContinuity copied; referee placeholder): engine exit 0, `build.py --freeze` exit 0, 606 nodes, 1381
  arrows, 235 archived.
- Draft + `chref_patch.py`: validator passes (74 anchors): **607 actions, 1392 arrows, 486 / 117 / 4**; engine and
  build pass (607 nodes, 1392 arrows).
- Bookmarks retarget sensibly. With the draft, `fredholm`, `local-index-gluing`, `local-index-gluing--expected-index`
  still hold the old pointwise `local-index-gluing--trine-exact-recovery-index-two` beside the coherent P action; after
  H3 they hold the two coherent index actions.
- No cycle; every node reachable from the root; no Formalized node gets an Open input; no `pair-square--*` record is
  touched.
- B0 Open text vs. its later Formalized text (ncref): after M2 the statement is the same mathematical statement as
  `NeckContinuousFrames` with the ncref wording (every weight, compact-open topologies, pair quantifiers, "at every neck
  length, uniformly in the strip point", not-claimed list); inputs equal ncref's (uniform frames, preglue,
  selected weight; no arrow back). Only evidence and files change at formalization (L4). Note for that change: ncref's
  list of records to get the consult sentence includes `gluing-convergence--proper-stage-total-energy`,
  `--proper-stage-physical-jets`, `local-index-gluing--proper-stage-recovered-index-two`, which this change archives —
  skip them there (L5).

### 3. Action table

| Action | Kind | Ruling |
|---|---|---|
| `strip-gluing--stage-neck-continuous-frames` (B0) | new | keep; M2, M8 |
| `gluing-smoothness--stage-twisted-equation-continuity` | new | accept as drafted (inputs B0, B per the rule; F♯ = V⁻¹FU, derivative and offset conjugated; real isometry) |
| `gluing-uniqueness--stage-phase-slices` | new | accept with M5 (functionals, independence, dual-norm continuity through U_R and g♯) |
| `uniform-right-inverse--stage-phase-slice` | new | accept with M10 (+ input `strip-compactness--isolated-index-one`), L2 |
| `strip-gluing--stage-coherent-corrections` | new | accept; inputs exactly the rule's; L1 |
| `gluing-smoothness--stage-coherent-native-continuity` | new | accept |
| `strip-gluing--stage-coherent-smooth-recovery` | new | accept (L3) |
| `strip-gluing--stage-coherent-physical-equation` | new | accept |
| `strip-gluing--stage-coherent-finite-energy` | new | accept |
| `strip-gluing--stage-coherent-class-addition` | new | accept; M7 sentence |
| `gluing-convergence--stage-coherent-total-energy` | new | accept |
| `gluing-convergence--stage-coherent-physical-jets` | new | accept |
| `strip-gluing--stage-coherent-nonstationarity` | new | accept |
| `local-index-gluing--stage-coherent-recovered-index-two` | new | H1 (base relative index separate; Q5 object), M3 (+ smooth recovery) |
| `gluing-smoothness--trine-equation-continuity` | new | accept (no twist, as decided) |
| `gluing-uniqueness--trine-phase-slices` | new | accept with M5 (same precise form, fixed source coordinates) |
| `uniform-right-inverse--trine-phase-slice` | new | accept; seed = prescribed-height (ambiguity 2); M10 (+ `native-isolated-index-one`), L2 |
| `strip-gluing--trine-coherent-corrections` | new | accept; M9, M11 |
| `strip-gluing--trine-coherent-physical-equation` | new | accept (weak equation; order, ambiguity 3); M9 |
| `strip-gluing--trine-coherent-smooth-recovery` | new | accept; M9; L3 |
| `strip-gluing--trine-coherent-finite-energy` | new | accept; M9 |
| `strip-gluing--trine-coherent-class-addition` | new | M3 (+ smooth recovery), M7 sentence |
| `gluing-convergence--trine-coherent-total-energy` | new | M3 (+ smooth recovery) |
| `gluing-convergence--trine-coherent-physical-jets` | new | M3 (+ smooth recovery); C0 kept as engine input |
| `strip-gluing--trine-coherent-nonstationarity` | new | accept (own action, ambiguity 5) |
| `local-index-gluing--trine-coherent-recovered-index-two` | new | accept (cap proof retained) |
| `collar-coverage--trine-coherent-compact-escape` | new | accept as own action (ambiguity 4); M4 (no second nonstationarity conclusion) |
| `gluing-smoothness--trine-coherent-native-continuity` | new | accept |
| `gluing-uniqueness--local-fullness` | new | H2: ordinary stages only; inputs + `strip-compactness--isolated-index-one` |
| `gluing-smoothness--proper-stage-spliced-source-identifications` (B) | restated | accept with M1 (quantifier order; twist per member); inputs B0, strip-compactness, chord-finiteness, CC removed ✓ |
| `gluing-uniqueness` | restated | H2: ordinary-stage injectivity only |
| `collar-coverage--broken-collar` | rewired | H3, H4, M6, M7 |
| `collar-coverage--parameter-full-convergence` | rewired | accept |
| `gluing-convergence--proper-stage-total-energy` | pruned | prune ✓ (Formalized, Claude stage-gluing lane, 5 Dec; consumers collar, parameter → coherent total energy) |
| `gluing-convergence--proper-stage-physical-jets` | pruned | prune ✓ (same lane; collar, parameter → coherent jets) |
| `local-index-gluing--proper-stage-recovered-index-two` | pruned | prune ✓ (Formalized on the Codex native-chain-index evidence; the "old retained-choice index attachment" the rule names; collar → coherent index) |
| `strip-gluing--native-finite-energy` | pruned | prune ✓ (Formalized, native-recovery-index evidence; gluing-uniqueness, collar → coherent S finite energy; engine `correction_finiteEnergy` cited) |
| `glued-solution` | pruned | prune ✓ (gluing-uniqueness, collar, native-finite-energy → coherent S smooth recovery; engine `exists_nativeStrip` cited) |
| `glued-solution--weak-cr` | pruned | prune ✓ (glued-solution → coherent S weak equation; the `weak_equation` field cited) |
| `gluing-convergence--trine-exact-recovery-energy-addition` | pruned | prune ✓ (collar, parameter → coherent S energies) |
| `gluing-convergence--trine-exact-recovery-jets` | pruned | prune ✓ (collar, parameter → coherent S jets) |
| `collar-coverage--trine-exact-recovery-compact-escape` | pruned | prune ✓ (collar → coherent S escape) |
| `collar-coverage--trine-exact-recovery-real-coordinate` | kept by draft | **prune** (H3; successor `gluing-uniqueness--trine-local-fullness`) |
| `local-index-gluing--trine-exact-recovery-index-two` | kept by draft | **prune** (H3; only user real-coordinate; successor coherent S index) |
| `nonlinear-estimates--corrected-right-inverse` | kept by draft | **prune** (H3; no role) |
| `gluing-convergence--closed-window-c0` | kept by draft | keep active (engine input of coherent S jets and escape); **remove its arrow to the collar** (H3) |
| `local-index-gluing--base-stage` | added by referee | H1 |
| `strip-compactness--isolated-index-one` | added by referee | M10 |
| `gluing-uniqueness--trine-injectivity` | added by referee | H2 |
| `gluing-uniqueness--trine-local-fullness` | added by referee | H2 |

The nine draft prunings are required by the rule ("archive their original node records if they have no remaining role";
"no obsolete pointwise branch retained … solely because it was previously published"), not premature: the rule itself
says the new applications stay Open though their supplied-zero engines are proved. Nothing is lost: records, Lean and
evidence files stay; each S application names its engine theorem with file:line; `glued-solution--weak-zero` and C0
remain active as engines. Kept only by the owner's pair-square override (must be said in the record, M7):
`strip-gluing--stage-{smooth-recovery,physical-equation,finite-energy,class-addition}`,
`strip-gluing--trine-class-addition`, `strip-gluing--trine-native-weight-product`.

### 4. Prohibitions

| Prohibition | Draft |
|---|---|
| Q1 no second frame family | complies (P_DATA; B0 assumptions) |
| Q1 no old/new witness equality | complies |
| Q1 no partial rebuild as validation | complies in substance (B0 Open); stale "64 modules", "not refereed", "committed with this change" → M2, M8 |
| Q2 no continuity of literal chart planes | complies (B, B0, equation continuity) |
| Q2 no continuity requirement on Θ_R | complies |
| Q2 no orientation restriction | complies |
| Q2 twist in equation, target, coefficients | complies for the equation and the zeros; the phase-slice continuity was vague → M5 |
| Q2 no weight/norm/solution change as gauge | complies |
| Q2 no global gauge bound from local continuity | complies |
| Q3 no upgrade of per-neck choices | complies in the new actions; **violated in the collar assumptions** (A-quantifying sentences kept) → H4 |
| Q3 no IsCorrection uniqueness as injectivity/fullness | complies |
| Q3 no coherent family in the old `proper` field | complies |
| Q3 no inherited recovery/index conclusions | complies (OPEN_APP, APP_S); S packet sentence too optimistic → M9 |
| Q3 no endpoint fullness on a closed ray | complies (open ray) |
| Q3 local fullness ≠ broken-face coverage | complies |
| no bundles of independent unfinished conclusions | **violated**: base relative index inside P index two (H1); S and P in one injectivity and one fullness action (H2); nonstationarity twice in S escape (M4); index one of the representatives hidden in the slice inverse (M10) |
| no independent re-selection | complies (C, phases, twists selected once) |
| no obsolete pointwise branch kept because published | **violated**: S real coordinate, S exact index two, corrected Neumann inverse, C0→collar kept "pending a decision" (H3) |

### 5. Ambiguities and questions

1. S pointwise inputs on the collar: prune `collar-coverage--trine-exact-recovery-real-coordinate` (successor the S
   local fullness, which takes the one-dimensional chart route through the selected native quotient charts and the
   coherent index two, as the rule prescribes) and with it `local-index-gluing--trine-exact-recovery-index-two`
   (successor the coherent S index); prune `nonlinear-estimates--corrected-right-inverse` (a Neumann inverse at the
   earlier I-packets; regularity of every nonstationary S strip comes from `varying-vertex-data--same-weight-all-strip-onto`
   through the selected charts; P has no analogue); keep `gluing-convergence--closed-window-c0` active as an engine of
   the coherent S jets and escape but remove its direct arrow to the collar (the collar's convergence inputs are the
   coherent jets and energies). Add the coherent S index to the collar.
2. S slice-inverse seed: `uniform-right-inverse--prescribed-height` is right (it is the inverse supply, the analogue of
   the completed correction's role for P); `glued-solution--weak-zero` is a zero, not an inverse supply.
3. S order (weak equation → smooth recovery → finite energy): accept; it is the S proof (elliptic regularity from the
   weak equation) and mirrors the existing S chain. See L3.
4. S compact escape as its own action: required (the rule lists compact escape among the S reapplications).
5. S nonstationarity as its own action: required (single statement; injectivity uses it); then the escape action must
   not conclude nonstationarity again (M4).
6. No coherent S weight product: acceptable under the override only with an explicit record sentence (M7, in the collar
   evidence and in both coherent class actions), naming that `pair-square--boundary-weight-identity` is to be rewired to
   `strip-gluing--stage-coherent-class-addition` and to a coherent S weight product added with that rewiring. A coherent
   weight product cannot be added now: it would have no consumer.
7. P index two at the base stage: not one statement. The base-stage relative index identity is an independent unproved
   statement about all base strips; it is the new Open action `local-index-gluing--base-stage` (H1), input of the
   coherent P index two.
8. S packets: the slice bound generally exceeds I's bound, so C's packets are in general not packets of I; the
   all-packet theorems are re-applied (generalization over the inverse bound keeping I's splice/chart/planes/alignments,
   or re-proof), and that re-application is each application's content (M9).

Q1. Yes, the slices must be continuous in twisted coordinates; state it through two linearly independent functionals and
continuity of λ_R ∘ U_R ∘ g♯_{a,R} in the dual norm of W^{1,4}_δ(Θ_a⁻¹P_a) (M5); "compatibility" = the translated
phases of the physical map equal these functionals on the coordinate region.
Q2. Only the zeros. Continuity of the slice inverses (U_R⁻¹QV_R, carried by the gauges) is a proof step, said in the
assumptions (L1); no consumer needs it.
Q3. Yes: (i) is `ambient_continuous`, (ii) is `gauges` with `ContinuousWeightedSourceGaugeFamily`
(neighbourhood, identity at the base, six continuous fields) — but the statement's quantifier order must be fixed
(M1: N common to the carrier first, then a twist per member).
Q4. Split per datum (H2): `gluing-uniqueness` and `gluing-uniqueness--local-fullness` for the ordinary stages,
`gluing-uniqueness--trine-injectivity` and `gluing-uniqueness--trine-local-fullness` for S. Disjoint inputs,
independent proofs, possibly different statuses.
Q5. At ∅ the index at weight δ of the derivative of the realized base product section chart of
`mixed-regularity--base-stage` (`baseProductSectionChart`, NativeBaseStageSectionRealized.lean:56), the representatives'
indices being those of the same charts; at s ≠ ∅ the retained selected section (H1 text).

### 6. Required changes (exact texts in `chref_patch.py`)

**H1** P index two (edits_coherent.py:767–793): new Open `local-index-gluing--base-stage` (after
`local-index-gluing--proper-stage`, panel `compactness-stage-gluing`, needs `mixed-regularity--base-stage`,
`mixed-regularity--selected-weight`); statement: "For every member P of the class of ordinary-stage-data and the weight
δ retained by mixed-regularity--selected-weight, at the base stage ∅: for every source strip of P(∅) and every finite
nonempty matched chain of strips of P(∅) with the same full exterior chords, the Fredholm index at weight δ of the
derivative of the realized base product section chart of mixed-regularity--base-stage at the source strip, minus the
sum of those same indices along the chain, equals the native determinant Maslov number of the literal
source-minus-chain closed class." P index two: needs `[P_CC, P_SMOOTH, RELINDEX, local-index-gluing--base-stage,
SQUARE]`; statement with the Q5 index objects; the evidence sentence "… is part of this action" (779–782) replaced.

**H2** Split (edits_coherent.py:1141–1174, 1253–1290): `gluing-uniqueness` restated for P only (needs P_CC, P_PHASE,
P_SMOOTH, P_NONST, P_JETS); new `gluing-uniqueness--trine-injectivity` (needs S_CC, S_PHASE, S_SMOOTH, S_NONST,
S_JETS); `gluing-uniqueness--local-fullness` for P only (needs gluing-uniqueness, P_NATIVE, P_INDEX,
strip-compactness--isolated-index-one, PQUOT); new `gluing-uniqueness--trine-local-fullness` (needs S injectivity,
S_NATIVE, S_INDEX, SQUOT). Calibration obligation, open ray, not-coverage sentences kept in each.

**H3** Collar (1291–1304) and PRUNE (1327–1339): needs_remove += `collar-coverage--trine-exact-recovery-real-coordinate`,
`nonlinear-estimates--corrected-right-inverse`, `gluing-convergence--closed-window-c0`; needs_add += S injectivity,
S fullness, `local-index-gluing--trine-coherent-recovered-index-two`; PRUNE += real-coordinate (successor S fullness),
`local-index-gluing--trine-exact-recovery-index-two` (successor coherent S index), corrected-right-inverse (no
successor); the "kept pending a decision" sentence (1298–1299) removed.

**H4** Collar statement → "… realized by the exact physical maps of the one coherent correction family of Q
(strip-gluing--stage-coherent-corrections for an ordinary stage P(s), strip-gluing--trine-coherent-corrections for S)."
Assumptions: the sentences "Coherent correction choices must be constructed. If a family A is already supplied and
retained, … it is not an identification with an arbitrary earlier A." replaced by "The coherent correction families
are those constructed and selected once by strip-gluing--stage-coherent-corrections (every P(s)) and
strip-gluing--trine-coherent-corrections (S), without reselecting F,a,δ,rate or the original component maps; no
continuity upgrade of arbitrary pointwise choices is assumed, and no identification with an earlier pointwise family
(the published allStageCorrectionFamily or the earlier finite local-S family A) is made."; "If A is already retained, A
and its literal maps stay fixed." replaced by the same-witness sentence alone (the draft appends it after this
sentence, which contradicts it).

**M1** B statement (1190–1206): "There is a neck N, common to the complete finite carrier … and past the start of the
selected retained framed family W of the two representatives of every member (retainedFrames of
strip-gluing--stage-uniform-frames, neck-continuous by B0), such that for every member … there is a choice, made once
for every R ≥ N, of a fibre isometry Θ_R … (one for each member) …"; "(six bounded coefficient fields) … in the
bounded-function norm" (full text in the patch). The draft's "For every member … there are a neck N, common to the
whole carrier" has the quantifiers in the wrong order.

**M2** B0 (388–420): statement "every weight δ of P (StageWeight)"; add "nor about the restored tubes, radii,
coefficient sections, offsets or regions; the statement is per pair, and nothing is uniform in the pair"; evidence:
delete "and the uniqueness of its original construction originalConstructionUnique" (N1 is used by no package:
NeckContinuity/Assembly.lean:14, PreglueContinuous.lean:29) and its anchor; "(64 modules, 21 of them outside this
lane)" → "the complete rebuild of the reverse closure of Frames/Main.lean, recomputed right before the rebuild (67
modules when the neck-continuity referee reported …)"; "not refereed" → refereed by ncref.

**M3** Object arrows: P index two += P_SMOOTH; S class addition, S total energy, S jets += S_SMOOTH (their statements
are about the native recoveries; none had a path to the S smooth recovery).

**M4** S compact escape (1099–1120): needs `[S_CC, S_NONST, C0, S_FIBRES]`; conclusion "the class of the native
recovery of x_{b,ℓ} lies outside K", neck past that of the S nonstationarity; "Nonstationarity is derived." replaced.

**M5** Phase slices P (490–501) and S (847–856): explicit functionals λ^u_R, λ^v_R equal to the translated phases on
the coordinate region (shift as in the literal preglue), linearly independent, continuity of λ_R ∘ U_R ∘ g♯_{a,R} (P)
or λ_ℓ ∘ g_{a,ℓ} (S) in the dual norm of the fixed source at a.

**M6** Collar needs_add += P_NATIVE, S_NATIVE, P_NONST, S_NONST (the homeomorphism uses continuity; the classes are in
the quotient of nonstationary strips).

**M7** Sentences on the pair-square override: collar append_evidence (patch text), and in the assumptions of the P and
S coherent class additions.

**M8** Sequencing: apply this record change after, or in the same commit as, the commit of the re-choice of
`retainedFrames` with the NeckContinuity sources (ncref (b), M4, M5): the committed NeckContinuity docstrings already
say `retainedFrames` is chosen from the existence theorem, which is false on main before the re-choice, and P_DATA says
the frames are "re-chosen once". VERIFICATION (251–257), the module header (28–30) and the B0 evidence parenthesis
(402–403) are replaced (patch text). Re-run validate.py on the committed bytes.

**M9** S packet sentence (342–344) replaced; a separate wording for the S coherent corrections themselves.

**M10** New Open `strip-compactness--isolated-index-one` (after `strip-compactness--regular-quotient-isolation`, panel
`compactness-ordinary-limits`, needs `mixed-regularity`, `mixed-regularity--selected-fredholm`,
`mixed-regularity--selected-represented-quotient`, `mixed-regularity--base-stage`): an isolated nonstationary strip of
P(s), every stage, has index one at δ. Input of the P slice inverse (a two-dimensional kernel at the centre needs
index-one representatives; nothing in the graph gives "isolated ⇒ index one" for P(s); only the converse
`strip-compactness--regular-quotient-isolation`) and of the P local fullness (so the conditional index two covers every
member). S slice inverse += `native-isolated-index-one` (proved).

**M11** S coherent corrections: the threshold N lies past the start of the ray of the S source identifications.

**M12** CHANGE and REPORT strings: the new referee actions; twelve preserved actions.

**L1** P coherent corrections: slice-inverse continuity is a proof step (Q2) — in the patch.
**L2** `eventually_smoothSliceInverse` acts on Newton ranges at corrections, not on two-phase slices; the draft calls it
the "local-S analogue" (541–542) and "smooth slice inverses" (887–888) — in the patch.
**L3** A native `Strip` carries `equation` and `finiteEnergy` fields (Floer/StripCore.lean:64–85), so the smooth
recoveries' conclusion contains the physical equation and finite energy, and the arrows smooth → equation → energy invert
the Lean order (the strip is built from the three supplied-zero theorems). This mirrors the published records; leave
for a later cleanup.
**L4** B0 files at formalization: the package files (Spliced, PreglueContinuous, PreglueSmooth, Matrices, Jets,
FixedJets, Packages), not Unique.lean.
**L5** Integration of B0: skip the consult sentence for the three P records archived here.
**L6** P_DATA's base-model-cap hypothesis is not needed by B; harmless.
