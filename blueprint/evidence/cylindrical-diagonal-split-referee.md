# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: cylindrical-test-curves--diagonal-split-transfer

Source: `research/agents/weight_actions/cylenddata/referee6/REPORT.md`

## Referee report `dgref` (5 Dec 2026): the same-fibre split, the end frame transport and the diagonal split transfer

Transcribed by the coordinator from the referee's final message (the referee could not write outside its folder),
condensed, with every verdict and required change kept. The referee's own files are
`research/agents/cyl_end_data/diagonal/referee/dgref_Check.lean` and `dgref_check.log`.

### Verdict

- `cylindrical-test-curves--same-fibre-split` (new): the Lean is sound and not vacuous. The statement first
  proposed was not accurate (H1: it misdescribed the Fredholm hypothesis). May be recorded Formalized with H1, the
  arrow M2 and the evidence fix M3.
- `cylindrical-test-curves--end-frame-transport` (new): accurate; wording fixes only. May be recorded Formalized,
  with the arrow M4.
- `cylindrical-test-curves--diagonal-split-transfer`: staying Open is right. The appended evidence needs M5; the
  recorded statement is re-typed to the member form that is compiled (M6).

### Compiled check

`leanq check --agent dgref` passed strict (warnings as errors) with exit 0, no `sorry`, no warnings; the receipt
binds the `Diagonal.Main` artifact. 37 enforced guards, all `[propext, Classical.choice, Quot.sound]`.

- (a) Split: `dgref_split_unfolded` restates the split with every hypothesis as an explicit binder
  (`ProductNearFibre`, `UpperOverCrossing`, `ProductFrameFredholmAt`, `insertMap`, `cobordismFixedPlanarParam`
  unfolded; c = ⟨y₀, σ y₀⟩, `u.map q = ((c, (v.map q).1), (v.map q).2)`), proved from
  `Planes.splitDiagonalTransfer`. `dgref_split_cylinder`: `SplitDiagonalTransfer` at the cylinder's carrier types
  for every stage and end.
- (b) Transport: `dgref_transport_unfolded` restates `EndFrameTransport` with explicit binders.
  `dgref_transport_every_compact_strip`: `movedLowerEmbedding P` satisfies the identity for k₀ by definition, every
  compact final-frame strip is the image of a physical end strip (`Correspondence.exists_endStrip`), and regularity
  of the end strip gives regularity of the compact strip.
- Re-assembly (non-vacuity): `dgref_endsDiagonalTransfer` rebuilds `EndsDiagonalTransfer` from the two unfolded
  statements only, with every hypothesis of the split supplied by the correspondence and Fredholm packages. So in
  the intended use the hypotheses are met at all three crossings. Side observation: an audit example at
  one-dimensional carrier types was vacuous (a one-dimensional j₁ cannot be Lagrangian); replaced by the
  coordinator with the cylinder's carrier types before publication.
- (c) Seed: `dgref_seed` proves `CylindricalRegularity.DiagonalTransfer` with no hypothesis;
  `dgref_seed_every_b` is the unfolded "every b" form, with `EndDataRegular` as an explicit hypothesis.
- (d) Members: `dgref_member`: `MemberJointFredholm → MemberDiagonalTransfer`. `dgref_member_retained`: for any end
  family and any one choice of families over `memberSharedData`, `EndsJointFredholm` for those families alone gives
  the transfer; no `EndMembers`, `EndCollar`, `hEnd` or `hFinite`; of the end family only `Q.sameHamiltonian`.
- Guards on the lane's theorems: `Planes.splitDiagonalTransfer`, `Planes.sameFibreSplit`,
  `Compact.exists_compactCompanion`, `Compact.centreSymbol_sameFibre_ae`, `Planes.sameFibre_planes_blockReduction`,
  `Planes.productFrame_tracePlanes_mem_iff`, `splitDiagonalTransfer_of_sameFibreSplit`,
  `compact_surjective_of_actualStripStateRegular`, `exists_crossing_planarCap`,
  `Conjugacy.surjective_linearization_of_actualStripStateRegular`,
  `Stationary.actualStripStateRegular_of_surjective_linearization`, `Transport.endFrameTransport`,
  `Transport.chordFrameNormBound_of_sphereProduct`, `Transport.actualStripStateRegular_of_modelChange`,
  `Transport.compactData_stripResidual`, `ImageEnd.Transport.actualStripStateRegular_finalFrame_of_original_moved`,
  `Fredholm.seedJointFredholm`, `Fredholm.family_productFrameFredholm`, `Correspondence.seedCorrespondence`,
  `memberCorrespondence`, `endsCorrespondence_of_hamiltonian`, `upperOverCrossing`, `exists_fibre_correspondence`,
  `exists_endStrip`, `diagonalTransfer`, `memberDiagonalTransfer_of_jointFredholm`,
  `endsDiagonalTransfer_of_fredholm_correspondence`, `sameFibreSplit_stages`.

### Q1 — the Lean and the statements

**`SplitDiagonalTransfer` (`Diagonal/Interfaces.lean:179`)**, proved with no hypothesis
(`Planes/SameFibreSplit.lean:48`).

- Direction, strip, branes and weight are right: v regular ⇒ the same u regular, with the literal brane of the
  lower graph embedding and j₁, at the same δ. Weight range 0 < δ < −arctan m with m < 0; positivity is needed by
  the realization lemma.
- `ProductFrameFredholmAt` (:155) is a Fredholm property only: end readout jets of u at a rate r > 0, and for
  every frame of u with the common-form certificate and the matrix-profile certificate at the rate r a tube and a
  weighted section on that frame's trace planes, centred at u with zero value, whose linearization is Fredholm.
  Surjectivity is never assumed. It is satisfiable: `Fredholm.family_productFrameFredholm` proves it for every
  strip of every member of an admissible family over a zero-Hamiltonian baseline with transverse Lagrangian sides,
  finitely many chords and protected chords; `seedJointFredholm` for the seed. The proof uses it in one certified
  round product frame built from the jets.
- `UpperOverCrossing` (:144) is met by the cylinder's upper branes at all three crossings
  (`Correspondence.upperOverCrossing`; the torus crossing needs edge ∉ s).
- The proof chain is genuine: the compact companion, the symbol identity (both centre symbols computed by the same
  lemma), the block reduction, chart independence through
  `Conjugacy.surjective_linearization_of_actualStripStateRegular`, realization through
  `Stationary.actualStripStateRegular_of_surjective_linearization`. No hypothesis restates the conclusion.
- Discrepancies of the first proposed text: (H) "a weighted Fredholm section in every certified product frame" —
  the Lean asks for it in every frame with the two certificates at a rate r, not only product frames, and also asks
  for the end readout jets at that rate; the proposed text dropped the jets. (M) "j₁ that over c is the horizontal
  line through c times k₁" — the Lean says: for some ε > 0 the range of j₁ contains the horizontal segment of
  half-length ε through c times the range of k₁, and the part of the range of j₁ over c lies in the range of k₁.
  (L) k₀ is any smooth embedding (no Lagrangian condition, no compactness); the boundaries of u and v were left
  implicit; the product structure holds at every time on all of Z × compact factor.

**`EndFrameTransport` (`Interfaces.lean:268`)**, proved with no hypothesis (`Transport/Main.lean:138`): physical
end strip regular ⇒ compact final-frame image regular, at the same δ for every real δ; branes: the embedding
brane of k₀ = coordinates ∘ flow from 0 to 1 ∘ vertex parametrization, and the compact end brane; arbitrary P (the
norm bound comes from compactness). The hypotheses are satisfiable. The proposed statement matches; wording L3.

**`diagonalTransfer` (`Diagonal/Main.lean`)** proves the compiled `DiagonalTransfer`
(`CylindricalRegularity/Interfaces.lean:351`) with no hypothesis. That statement is an implication: for every
height with the end hypotheses and seed families, one cap β such that for 0 < δ < β, `EndDataRegular a δ` gives
regularity of the diagonal strips. `EndDataRegular` is not proved for the Cayley paths by any declaration; the
evidence must say so (M5).

**`memberDiagonalTransfer_of_jointFredholm`**: its only hypothesis is `MemberJointFredholm`. What remains for the
Open action is complete as stated: (i) the joint window over (p, b) of the retained families, (ii) that the
retained families lie on the buffered window over `memberSharedData` (or are proved equal to it). `EndMembers` and
the visits are not used by the transfer; the planar cap is proved and sits inside the transfer's own cap.
Consumer-side gap in an adjacent record: the retained weight must lie below that cap, and the statement of
`end-family-weight-cap` does not name the planar cap of the three crossings (L8).

### Q2 — status and node policy

Both generic statements may be their own Formalized actions, as `selection-conjugacy` was: each is exactly one
implication and neither mentions the cylinder families. `diagonal-split-transfer` stays Open: the retained families
do not exist and `all-strip-fredholm` is Open. Its statement is re-typed (M6): the earlier text duplicated the new
split action, was not what any Lean proves (the cylinder is split against the compact final-frame strip and only
regularity is transported from the end strip), omitted the joint Fredholm window and the cap order, and should use
the compiled tuple hypothesis.

### Q3 — arrows

- Split: input `selection-conjugacy` (the chart-independence step uses its generic theorem). The base theorems
  (planar invertibility, certified product frame, same-fibre symbol, binary carrier) are owned by no action. The
  realization lemma is a generic library lemma in a file of the Open `stationary-regularity`; it must not become an
  arrow and is named in the evidence.
- Transport: inputs `transverse-test-image--zero-h-final-frame` and `cylindrical-test-curves--compact-end-branes`
  (owner of the end-stage Lagrangian embedding from which the end brane and the compact end embedding are built).
  No arrow to `image-end-residual-regularity` (only its generic lemma is used).
- `diagonal-split-transfer` after the change: every input is used (`end-blocks--constant-projection`,
  `perturbation-end-readback`, `actual-brane-attachment`, `all-strip-fredholm`, `aligned-reference-cylinder`, the
  two new actions); nothing is missing; `end-data-regularity` and `end-family-weight-cap` are correctly not inputs.

### Q4 — required changes (all applied to `edits_cyldiagonal.py`)

- **H1.** New statement of the split with the exact Fredholm hypothesis (end readout jets at a rate r and, in
  every frame with the common-form and matrix-profile certificates at r, a centred weighted section with Fredholm
  linearization), the exact condition on j₁ and k₁, the boundaries of u and v, and k₀ any smooth embedding.
- **M1.** New assumptions of the split: each hypothesis named; the Fredholm property is not regularity; where it
  holds; the proof uses one certified round product frame; the hypotheses on j₁, k₁ hold at the three literal
  crossings.
- **M2.** Input of the split: `selection-conjugacy`.
- **M3.** Evidence of the split: the certified round product frame from the jets, chart independence as an
  instance of the generic theorem of `selection-conjugacy`, the realization lemma named as a library lemma, the
  discharge at the three crossings; files added; "C Fredholm gives Dc Fredholm, and, the planar block being
  invertible below the gap, Dc onto gives C onto".
- **M4.** Inputs of the transport: `transverse-test-image--zero-h-final-frame`, `compact-end-branes`.
- **M5.** Evidence of `diagonal-split-transfer`: the opening sentence replaced; the seed theorem described as an
  implication from `EndDataRegular`, which is not proved for the Cayley paths; the member implication and the
  one-choice form; what is not proved.
- **M6.** `diagonal-split-transfer` re-typed: title "Transfer end regularity to the diagonal strips of the
  members"; statement = the compiled member form (one cap after the families and before the parameters; for every
  weight below it and every parameter whose end equations are regular at that weight, every nonstationary
  equal-end strip of every member is regular, outgoing profile at every stage and incoming profile at the proper
  stages); assumptions sentence replaced (the cap is the minimum of the joint Fredholm window and the planar cap;
  an implication for every p and every b; selects nothing).
- **L1–L6.** THEOREMS extended; the referee check cited; wording of the transport statement; the satisfiability
  sentence in the transport evidence; the Fredholm hypothesis named in the change text and the note;
  `Packages.lean` added to the files of the Open action.
- **L7.** The two new nodes are prerequisites of `diagonal-split-transfer` and are placed above it.
- **L8.** `end-family-weight-cap` names the planar cap of the three crossings in its statement (applied in the
  same edit).

No change to the Lean statements or proofs is required.


---

## Survey: cylindrical-test-curves--diagonal-split-transfer

Source: `research/agents/weight_actions/cylenddata/diagonal-survey-PLAN.md`

## Survey plan — `cylindrical-test-curves--diagonal-split-transfer` (agent `dst`, 5 Dec 2026)

Brief: `research/agents/cyl_end_data/BRIEF_DIAGONAL_SURVEY.md`. Rules: `research/agents/weight_actions/RULES.md`.
Decisions applied: consults 021, 022, 023 (`blueprint/evidence/cylindrical-{regularity,end-regularity,retyping}-decision.md`)
and the referee rule of `blueprint/evidence/cylindrical-cross-regularity-referee.md` (general theorem as evidence; the
action over `F(p*, s)` stays Open until the families exist). Blueprint read at `origin/main` `e00c543`.

Compiled (strict `leanq`, agent `dst`; logs `dst_build_*.log` in this folder; receipts in
`research/agents/coordinator/checks/leanq-receipts.jsonl`), all under `JainFirst/Unconditional/CylindricalRegularity/Diagonal/`:

| file | content | build |
|---|---|---|
| `Interfaces.lean` (~500 lines) | statements only: general form, packages, family/member/seed forms | exit 0 |
| `Packages.lean` (~200) | four proved short packages | exit 0 |
| `Assembly.lean` (~230) | four checked assemblies (general, ends, member, seed) | exit 0 |
| `Audit.lean` (~60) | eight enforced three-axiom guards + an `example` | exit 0 |

Missing base artifacts built with `build_missing.py` (sources unchanged): `CobordismFixedBoundaryRetainedProductFrame`,
`StripBinaryProductCarrier`, `CobordismFixedBoundaryIncomingPlanarAngleCaps`, `CobordismFixedBoundarySameFibreSymbol`.
No `sorry`, no axiom, no git write, nothing written outside this folder and `Diagonal/`.

### 0. Collision check

No lane claims the action, `DiagonalTransfer` or `CylindricalRegularity/Diagonal` (coordination file, `current-work.json`,
untracked files). Adjacent: `ier` (image-end survey, now building `CylindricalEndData/ImageEnd/*`: the *input* end
regularity, other objects); `rtd` + the Codex cylinder refactor of consult 023 (the constructor the member form is
written against, §2.3). A **completed** Codex lane (commits `6d7747d`…`55056c5`, 4–5 Dec, no open claim) left a
2,825-line same-fibre stack in `JainFirst/Pairwise/` that is exactly the cylinder half of this action; reused read-only.

### 1. The action and what "corresponding" means

Record (Open): "For every nonstationary equal-end strip of a member (its planar projection is constant at a crossing on
the lower test graph), identify its realized weighted derivative with the direct sum of the planar scalar operator at
the two transverse boundary lines and the derivative of the corresponding strip of the selected end equation; for
weights below the planar gap, regularity of the end strip gives regularity of the cylindrical strip in a realized
chart." Needs: `end-blocks--constant-projection`, `--perturbation-end-readback`, `--actual-brane-attachment`,
`--all-strip-fredholm`, `--aligned-reference-cylinder`. Consumers: `--diagonal-regularity`, `end-blocks`.

* **The strips.** Member `A = F(p,s)(b)` on `CobordismFixedBoundaryAmbient (RD → S²)`; `u` a diagonal strip (equal
  planar ends, nonstationary): outgoing profile — every strip (all lie over the outgoing crossing,
  `outgoing_projection_eq_crossing`); incoming profile at proper stages — the strips with equal planar ends
  (`incoming_constant_projection`; the torus→antidiagonal carrier is empty). The crossing is
  `c_k = nativeCylindricalSelectedEndPoint W k = cobordismFixedPlanarParam σ y_k`, `k = 0` outgoing, `1` torus, `2`
  antidiagonal; end index `endIndex edge s k`.
* **Corresponding strip, which map, which final frame.** For the end equation `P := Q.data p (endIndex edge s k)`
  (height Hamiltonian, physical frame, vertex brane → `nativeTraceEndStageBrane … (endIndex edge s k)`), a strip `w` of
  `P` corresponds to `u` iff
  `u.map = insertMap c_k v.map` and `v.map q = coordinates edge (chordFlow P q.t 1 (w.map q))`,
  i.e. `u = (fibre insertion at c_k) ∘ (selected-edge coordinates) ∘ (final frame φ_{t→1}) (w)`. The final frame is
  `chordFinalFrameData P` (zero Hamiltonian, structure transported by `dφ_{t→1}`, lower brane moved by `φ_{0→1}`, upper
  fixed); in compact coordinates `compactData edge (chordFinalFrameData P)` = the `k`-th compact end of the member
  baseline (`endsCompactData`; at `p = 0` literally `actualCompactEnds`). Strip-level maps:
  `chordFinalFrameStrip`/`…StripHomeomorph` (`HamiltonianImageStripCarriers.lean:42,110`),
  `NativeCylindricalGraph.stripHomeomorph` (`NativeCylindricalGraphStrips.lean:102`), the fibre insertions
  `NativeCylindricalDiagonal.Fibre.{outgoing,incoming}StripHomeomorph` (`NativeCylindricalDiagonalFibreActual.lean:107,156`).
* **Weights.** The same `δ` on the cylinder, on the compact final frame and on the physical end strip: the gauge
  `Ψ_t = coordinates ∘ chordFlow P t 1` is `s`-independent with bounded inverse on `[0,1] × compact`, so it preserves
  both weighted completions; the fibre insertion adds only the planar block.
* **Planar scalar operator and its gap.** `∂ₛ + i∂ₜ` on `ℂ`-valued functions on `ℝ × [0,1]` with the constant lines
  `a(s,0) ∈ ℝ(1 + i m)` (tangent of the lower test graph at the crossing, `m = σ'(y_k) < 0`,
  `crossing_derivatives_neg`) and `a(s,1) ∈ ℝ` (the horizontal cylindrical end of the trace). Asymptotic spectrum
  `{−arctan m + kπ}`; gap `−arctan m = arctan |m| ∈ (0, π/2)`. Invertible on the weighted completions for
  `0 ≤ δ < −arctan m`: `isInvertible_incomingPlanarSlope_of_weight_lt`
  (`CobordismFixedBoundaryIncomingPlanarAngleCaps.lean:135`, proved, any `m < 0`). One cap for the three crossings:
  `exists_crossing_planarCap` (proved here).

### 2. Exact Lean statements (compiled, `Diagonal/Interfaces.lean`)

#### 2.1 General, reference-independent form (one strip) — `SplitDiagonalTransfer D`

For `D` finite (`RD` in the application), any boundaryless brane carriers `N₀, N₁, N₂`:

```
∀ (A : StripData (form D)) (hA : ∀ t x, A.hamiltonian (t,x) = 0)
  (Q : StripData (NativeCylindricalEdgeFirst.compactForm D)) (hQ : ∀ t x, Q.hamiltonian (t,x) = 0)
  {σ} (hσ : ContDiff ℝ ∞ σ) (y₀ m : ℝ) (hm : HasDerivAt σ m y₀) (hneg : m < 0)
  (Z : Set ℂ) (hZ : IsOpen Z) (hcZ : cobordismFixedPlanarParam σ y₀ ∈ Z) (hSplit : ProductNearFibre D A Q Z)
  (k₀ : SmoothEmbedding I₀ IK ∞ N₀ Compact) (j₁ : SmoothEmbedding I₁ (Model D) ∞ N₁ Target)
  (k₁ : SmoothEmbedding I₂ IK ∞ N₂ Compact) (hL₁ : Lagrangian j₁) (hK₁ : Lagrangian k₁)
  (hUpper : UpperOverCrossing D j₁ k₁ c)
  (hRange₀ : range (cobordismFixedBoundaryLowerEmbedding hσ k₀) = L₀) (hRange₁ : range j₁ = L₁)
  (u : Strip A input output) (v : Strip Q x y)     -- chords of v in range k₀, range k₁
  (huv : u.map = NativeCylindricalDiagonal.Fibre.insertMap c v.map) (δ), 0 < δ → δ < -arctan m →
  ProductFrameFredholmAt D A (cobordismFixedBoundaryLowerEmbedding hσ k₀) j₁ hRange₀ hRange₁ u δ →
  ActualStripStateRegular (brane k₀) (brane k₁) δ v →
  ActualStripStateRegular (brane (cobordismFixedBoundaryLowerEmbedding hσ k₀)) (brane j₁) δ u
```
with `c = cobordismFixedPlanarParam σ y₀`, `brane = cobordismFixedBoundary_embeddingBrane`, and
* `ProductNearFibre D A Q Z`: `∀ t, ∀ z ∈ Z, ∀ x v, A.J (t, ((z,x.1),x.2)) v = ((I·v.1.1, (Q.J(t,x)(v.1.2,v.2)).1), (Q.J(t,x)(v.1.2,v.2)).2)`;
* `UpperOverCrossing D j₁ k₁ c`: `(∃ ε>0, ∀ x ∈ (c.re−ε, c.re+ε), ∀ n, ((⟨x, c.im⟩, (k₁ n).1), (k₁ n).2) ∈ range j₁) ∧ ∀ y, ((c,y.1),y.2) ∈ range j₁ → y ∈ range k₁`;
* `ProductFrameFredholmAt …`: `∃ r>0`, end readout jets of `u` at rate `r`, and for every certified frame `F` of `u`
  (common-form and matrix-profile certificates) a compact tube and a weighted section `C` of `A` at `u` on the trace
  planes of `F` at `δ`, centred at `u`, `C.sectionMap 0 = 0`, `HasFDerivAt C.sectionMap C.linearization 0`,
  `C.linearization.IsFredholm` (the per-strip conclusion of `exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm`).

Hypotheses traced (shape → supplier):

| hypothesis | concluding shape / Lean (file:line) | blueprint action |
|---|---|---|
| `hA` | `ActualFamily.hamiltonian_zero` (`NativeCylindricalAdmissibleReadback.lean:114`); generic: `Family.sameHamiltonian` + `NativeCylindricalEdgeFirst.data` (rfl) | `--perturbation-end-readback` (re-typed, Open) |
| `hQ` | `compactData`/`chordFinalFrameData` (rfl) | `transverse-test-image--zero-h-final-frame` (Formalized) |
| `hSplit` | `ActualFamily.at_end_neighborhood` (`…AdmissibleReadback.lean:175`); generic: `Family.exterior_readback` (`NativeCylindricalAdmissibleFamily.lean:158`) + `NativeCylindricalEdgeFirst.data_at_end` (`NativeCylindricalEdgeFirstSplitData.lean:219`) | `--perturbation-end-readback` (re-typed) |
| lower brane, `hm`, `hneg` | `lowerEmbedding = cobordismFixedBoundaryLowerEmbedding hprofile (movedLowerEmbedding …)` (`CylindricalGraphBraneAttachmentLower.lean:102`); `crossing_derivatives_neg` (`NativeCylindricalTestConfiguration.lean:152`) | `--actual-brane-attachment`; `cylindrical-test-curves` |
| `hL₁`, `hK₁`, `hUpper` | `upperEmbedding_isLagrangian` (`CylindricalGraphBraneAttachmentUpper.lean:71`); `compactEndParam_isLagrangian` (`CylindricalGraphFredholmTangents.lean:187`); `horizontalEndEmbedding_mem_upper`, `selected_fibre_eq_compactEnd_range` (`CylindricalGraphFredholmEnds.lean:204,146`) | `--actual-brane-attachment`, `--compact-end-branes`, `--all-strip-fredholm` (supporting files); end-path independent |
| `huv` | constant projection (`NativeCylindricalAdmissibleEndGeometry.lean:79,126`) + fibre insertion homeomorphisms (`NativeCylindricalAdmissibleEndCounts.lean:121,223`) | `end-blocks--constant-projection` (re-typed, Open) |
| `ProductFrameFredholmAt` | `exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm` (`CobordismFixedBoundaryFamilyUniformWeightFredholm.lean:53`) | `--all-strip-fredholm` (re-typed joint `(p,b)`, Open) |
| `δ < −arctan m` | `exists_crossing_planarCap` (proved here) | goes into `--end-family-weight-cap` (Open) |
| regularity of `v` | `EndFrameTransport` (package T) from the end regularity | `--end-data-regularity` (Open) via T |

#### 2.2 Packages (statements compiled)

* **S `SameFibreSplit D`** — same hypotheses up to the regularity of `v`, plus a certified product frame `F = id ⊕ K`
  (`hFK`, `hMK`: the certificate of `exists_mixedStageCobordismRelativeCertifiedRoundProductFrame`), a compact tube `T`
  and a weighted section `C` of `A` at `u` on the trace planes of `F` at `0 ≤ δ < −arctan m`, centred with zero value and
  derivative: `∃ h₀ h₁ Tc (Dc : section of Q on the compact centre in K at δ)`, centred with zero value and derivative,
  with `C Fredholm → Dc Fredholm` and `Dc onto → C onto`.
* **T `EndFrameTransport`** — for any `P` on `Dart E → S²`, index `i`, strip `w` of `P` (vertex → end stage of `i`), any
  embedding `k₀` with `k₀ n = coordinates edge (chordFlow P 0 1 (vertexBraneParam G φ n))`, and a strip `v` of
  `compactData edge (chordFinalFrameData P)` (`range k₀` → `range (compactEndEmbedding … i)`) with
  `v.map q = coordinates edge (chordFlow P q.t 1 (w.map q))`: realized regularity of `w` (`graphBranes … vertex`,
  `nativeTraceEndStageBrane … i`) gives realized regularity of `v` (`brane k₀`, `brane (compactEndEmbedding … i)`), same `δ`.
* **FJ `EndsJointFredholm a ends Fam`** — one `η > 0` after the families, before `(p,b)`: every strip of every member,
  both profiles, has `ProductFrameFredholmAt` at every `0 < δ < η`. Forms: `MemberJointFredholm` (the re-typed
  `all-strip-fredholm`), `SeedJointFredholm`.
* **MC `EndsCorrespondence a ends Fam`** — every diagonal strip `u` of a member lies over a crossing `k` with slope one of
  the three crossing slopes, with `ProductNearFibre` for `endsCompactData (ends p) s k`, `UpperOverCrossing`, a compact
  strip `v` with `huv`, and a nonstationary end strip `w` of `ends p (endIndex edge s k)` with the moved-vertex identity and
  the pointwise correspondence. Forms: `MemberCorrespondence`, `SeedCorrespondence`.

#### 2.3 Family, member and seed forms

* `endsCompactData ends s k := compactData edge (chordFinalFrameData (ends (endIndex edge s k)))`;
  `endsSharedData a ends s scale := NativeCylindricalEdgeFirst.data RD (actualCompactLower_compatible …) (endsCompactData ends s) scale`.
  For `ends = P a` and `scale = R·Im(rot)` this **is** `actualSharedData` (definitional; checked by the seed assembly).
* `EndsRegular ends δ` (shape of `EndDataRegular`): every nonstationary strip of `ends (endIndex edge s k)`, every `s, k`,
  regular in a realized chart with the vertex brane and the end stage brane.
* `EndsDiagonalTransfer a ends Fam := Capped fun δ ↦ ∀ p, EndsRegular (ends p) δ → (outgoing, all stages) ∧ (incoming,
  proper stages)`, each: every `b`, every diagonal strip of `(Fam p s).data b` realized-regular with
  `lowerEmbedding … (P a (∅,false)) hprofile`, `upperEmbedding edge hR s`.
* **`MemberDiagonalTransfer`** (the action re-typed to the end family): `∀ a hEnd hFinite U (EndCollar) Q (EndMembers)
  (Fam : ∀ p s, Family RD W' (memberSharedData … a Q p s)), EndsDiagonalTransfer … a Q.data Fam`.
* **Seed instance**: `CylindricalRegularity.DiagonalTransfer` (compiled earlier, `Interfaces.lean:351` of
  `CylindricalRegularity`) with `ends = fun _ : Unit ↦ P a`.
* Constructor obligation (for `aligned-reference-cylinder`): the member baseline must be `endsSharedData a (Q.data p) s
  (R·Im rot)` or be proved equal to it (one lemma, `sphereHeightStripData (Q.data p i) a = Q.data p i` from `EndMembers`).

#### 2.4 Checked assemblies (`Diagonal/Assembly.lean`)

* `splitDiagonalTransfer_of_sameFibreSplit : SameFibreSplit D → SplitDiagonalTransfer D` (all types).
* `endsDiagonalTransfer_of_packages : (∀ s k, S at the carrier types) → T → EndsJointFredholm → EndsCorrespondence →
  EndsDiagonalTransfer`; cap `min η ε` (`ε` = planar cap).
* `memberDiagonalTransfer_of_packages : S → T → MemberJointFredholm → MemberCorrespondence → MemberDiagonalTransfer`.
* `diagonalTransfer_of_packages : S → T → SeedJointFredholm → SeedCorrespondence → DiagonalTransfer` (seed; "every `b`"
  gives the residual form).

### 3. Proof architecture, step by step

1. **Product frame.** `exists_mixedStageCobordismRelativeCertifiedRoundProductFrame` (`CobordismFixedBoundaryRetainedProductFrame.lean:85`):
   the certified round frame of `u` is `id_ℂ ⊕ K` with `K` a frame of the compact centre. *Generic, applies as is* (used in the assembly).
2. **Cylindrical section** in that frame at `δ`: hypothesis `ProductFrameFredholmAt` (the Fredholm action). *Generic theorem applies as is* for the seed; members need b8.
3. **Compact companion `Dc`** (package S1): compact tube `exists_retainedCompactComparisonTube`
   (`CobordismFixedBoundaryRetainedCompactComparison.lean:66`), bounded features `exists_cobordismFixedBoundary_boundedActualFeatures`
   (`CobordismFixedBoundaryActualTranslation.lean:64`; `K`'s matrix profile is the compact block of `F`'s), section
   `exists_cobordismFixedBoundary_actualSpatialSection` (`CobordismFixedBoundaryNativeSection.lean:70`) and
   `exists_reweight` (`CobordismFixedBoundaryReweightSection.lean:64`). *Re-use, ~150 lines.*
4. **Symbol identity** (package S2, **the hardest missing piece**): a.e. `C.centreSymbol z = reassoc ∘ ((∂ₛ+i∂ₜ) ⊕ Dc.centreSymbol z) ∘ reassoc⁻¹`.
   Both symbols via `centreSymbol_ae_of_strip` (`CobordismFixedBoundaryCentreReadout.lean:230`). Principal block:
   `nativeEndProductFrame_principal` (`CobordismFixedBoundaryNativeEndPrincipal.lean:89`). Zeroth-order block (planar part 0,
   compact part = `Dc`'s): `exists_ambientZerothResidual_hasFDerivAt_of_compact_plateau` and
   `ambientZerothResidual_hasFDerivAt_of_compact_frame_coefficient` (`CobordismFixedBoundaryRetainedCompactFrameTransport.lean:179,118`),
   `derivative_factor_of_centre_projection`, `tubeAmbientResidual_zero_of_actual_strip` (`CobordismFixedBoundaryResidualTangent.lean:74,97`),
   `centreSymbol_ae_of_matching_physical_tubes` (`CobordismFixedBoundaryPhysicalCentreComparison.lean:200`). These Codex
   lemmas are stated for `NativeCylindricalEdgeFirst.data D h₀ Q d` on `nativeCylindricalEndNeighborhood`; they must be
   **re-typed to a datum with `ProductNearFibre` on an open `Z`** (their only use of `data` is
   `NativeCylindricalSplit.data_at_end`; `constantPlaneProductTube_ambient_principal_at_time`,
   `CobordismFixedBoundarySameFibreResidualProduct.lean:106`, already takes a generic split hypothesis). *New proof
   assembling existing pieces, 250–500 lines, medium–high risk* (the Codex lane stopped exactly here; the identification of
   the compact tube's residual derivative `M` with `K.matrix ∘ (Dc zeroth coefficient)` is the delicate step).
5. **Planes** (package S3): `C`'s trace planes `= reassoc(stripBinaryPlanes (incomingPlanarSlopePlanes m) (Dc's trace planes))`:
   lower `cobordismFixedBoundary_lowerTracePlane_slope` (`CobordismFixedBoundaryIncomingTraceFactor.lean:67`); upper from
   `UpperOverCrossing` by `tangent_range_eq_of_local_range` (`CylindricalGraphFredholmTangents.lean:58`, as in
   `horizontalEnd_tangent_eq_upper`, `CylindricalGraphFredholmEnds.lean:242`) and `cobordismFixedBoundary_productTracePlane_at`,
   `cobordismFixedBoundary_tracePlane_diffeomorph` (`CobordismFixedBoundaryProductTracePlanes.lean:38,103`). *Re-type, 80–150 lines.*
6. **Block reduction** (S3): conjugate the jet operator by the reassociation (`stripFibreTransport`,
   `BlockF2FibreTransport.lean:109`; a `stripJetOperator` conjugation lemma modelled on `stripConstantPrincipal_fibreTransport`
   is missing, ~60 lines), then `sameFibreSymbol_surjective_of_compact` (`CobordismFixedBoundarySameFibreSymbol.lean:33`, proved:
   `Dc` onto ⇒ binary onto) and `isFredholm_compact_of_binary` (**proved here**: binary Fredholm ⇒ `Dc` Fredholm).
   *Generic, 100–180 lines with step 5.*
7. **Compact chart independence**: `compact_surjective_of_actualStripStateRegular` (**proved here**; the generic bridge
   `Conjugacy.surjective_linearization_of_actualStripStateRegular` on `M = Compact` with
   `norm_mfderiv_compactProductInclusion`, **proved here**): `v` realized-regular and `Dc` Fredholm ⇒ `Dc` onto.
8. **Realization**: `Stationary.actualStripStateRegular_of_surjective_linearization` (`Stationary/Realization.lean:70`):
   `C` onto ⇒ `u` realized-regular. *Generic, applies as is.*
9. **End frame transport** (package T): realized chart `c` of `w` ↦ chart of `v` with `map' b = Ψ ∘ c.map b`,
   `frame' = c.frame ∘ dΨ⁻¹`, same `sectionMap`, `region`, `core`, `planes`; clauses of `SectionRealized`
   (`NativeInterface/V2/Strips.lean:77`): supports (moved branes), `TubularChartRealization` (`V2/Tube.lean:32`, tube
   composed with `Ψ`), residual identity `stripResidual P' (Ψ ∘ m) = dΨ (stripResidual P m)` (the `hres` step inside
   `chordFromFinalMap_residual_eq_zero_iff`, `HamiltonianImageStripMaps.lean:176`, with `chordFromFinalMap_derivatives`
   `:125`; the coordinate change by `coordinateDiffeomorph`, `NativeCylindricalSelectedEdgeReindex.lean:109`), boundary
   tangents (`dΨ_0` maps `T(vertex)` to `T(k₀)`, `dΨ_1 = d coordinates` maps the end stage tangent to the compact end tangent),
   the variation derivative (chain rule), uniform two-sided norm bounds of `dΨ_t`, `t ∈ [0,1]`, in model norms (use the
   isometric inclusions `norm_mvfderiv_sphereProductInclusion` and compactness). *New generic statement, mechanical,
   500–900 lines, medium risk* (norm bounds; `graphBranes` is `@[no_expose]`, `Application.lean:150`, needs `import all`).
10. **Weight**: `min η ε` (`η` joint Fredholm window, `ε` planar cap, proved).

Is a proved module giving the planar invertibility? **Yes** (`isInvertible_incomingPlanarSlope_of_weight_lt`, any slope
`m < 0`; the outgoing slope is negative too). `EndSpectralRealization`/the stationary package are not needed for the
planar block; they enter only through FJ (end decay windows of the member families).

### 4. Packages: sizes, risks, parallelism

| pkg | statement | status / start (file:line) | size | risk | depends |
|---|---|---|---|---|---|
| B | `compact_surjective_of_actualStripStateRegular` | **proved** (`Packages.lean:181`) | — | — | — |
| W | `exists_crossing_planarCap` | **proved** (`Packages.lean:96`) | — | — | — |
| F | `isFredholm_compact_of_binary` | **proved** (`Packages.lean:58`) | — | — | — |
| N | `norm_mfderiv_compactProductInclusion` | **proved** (`Packages.lean:148`) | — | — | — |
| S1 | compact companion `Dc` (step 3) | start `…RetainedCompactComparison.lean:66`, `…ActualTranslation.lean:64`, `…NativeSection.lean:70`, `…ReweightSection.lean:64` | 120–200 | low–med | — |
| S2 | symbol identity (step 4), re-typing the Codex stack to `ProductNearFibre` | start `…CentreReadout.lean:230`, `…NativeEndPrincipal.lean:89`, `…RetainedCompactFrameTransport.lean:118,179`, `…NativeEndResidualTransport.lean:180`, `…SameFibreResidualProduct.lean:106` | 250–500 | **med–high (long pole)** | S1 (shape of `Dc`) |
| S3 | planes + reassociation conjugation + block reduction (steps 5–6) | start `…IncomingTraceFactor.lean:67`, `…FredholmTangents.lean:58`, `…ProductTracePlanes.lean:38,103`, `BlockF2FibreTransport.lean:109`, `…SameFibreSymbol.lean:33` | 150–250 | low–med | — |
| S | `SameFibreSplit` = S1+S2+S3 | assembly | 30–60 | low | S1–S3 |
| T | `EndFrameTransport` (step 9) | start `RelativeNativeStateRegularity.lean:32`, `V2/Strips.lean:77`, `V2/Tube.lean:32`, `HamiltonianImageStripMaps.lean:125,176`, `HamiltonianImageStripCarriers.lean:42` | 500–900 | med (norm bounds) | — |
| FJ-seed | `SeedJointFredholm` | `CobordismFixedBoundaryFamilyUniformWeightFredholm.lean:53`, discharge as `Stationary/Main.lean:160–238` | 80–150 | low | — |
| MC | `EndsCorrespondence` for ends with the height Hamiltonian (seed + members at once) | `…FamilyFreeRegion`/`exterior_readback` (`NativeCylindricalAdmissibleFamily.lean:158`), `data_at_end` (`…EdgeFirstSplitData.lean:219`), `NativeCylindricalDiagonalActual.lean:161,278`, `NativeCylindricalDiagonalFibreActual.lean:107,156`, `NativeCylindricalGraphStrips.lean:102`, `HamiltonianImageStripCarriers.lean:110,143`, `CylindricalGraphFredholmEnds.lean:146,165,204`, `NativeCylindricalEndsSimultaneousImage.lean:252` | 300–500 | low–med (dependent chord types) | — |
| FJ-member | `MemberJointFredholm` | = re-typed `all-strip-fredholm` (b8 of the audit, Open; generic theorem with parameter `(p,b)`, baseline `A(0,s)`, frozen set `K(s)` of `member-frozen-neighbourhoods`) + 30–60 lines | b8 | (b8) | constructor, b3, b5 |

Parallel waves (one Lean slot each): **now** S1 ‖ S3 ‖ T ‖ MC ‖ FJ-seed; then S2 (after S1's `Dc` contract), then S
(assembly). The seed instance `DiagonalTransfer` closes after S, T, FJ-seed, MC (`diagonalTransfer_of_packages`). The
member action `MemberDiagonalTransfer` closes after additionally `aligned-reference-cylinder` (member baseline =
`endsSharedData (Q.data p)`) and b8 (`memberDiagonalTransfer_of_packages`). Total new Lean ≈ 1,400–2,500 lines; no new
mathematics beyond what the manuscript states (planar ⊕ end splitting; gauge invariance of regularity).

### 5. Verdict

**A provable part; the general form is closable now (no obstruction of principle).** The general reference-independent
statement `SplitDiagonalTransfer` is reduced, by a checked assembly, to the single package `SameFibreSplit` (new proof
assembling the existing same-fibre stack: S1–S3); the end-side identification is the separate generic package
`EndFrameTransport`; four supporting packages are proved here (chart independence on the compact factor, compact
inclusion isometry, planar cap for the three crossings, Fredholm of the compact block). The action as recorded (over the
members `F(p*, s)`) stays **Open**: it needs, besides S and T, the member families (`aligned-reference-cylinder`), the joint
Fredholm window over `(p, b)` (re-typed `all-strip-fredholm`) and the member correspondence (plumbing). The seed instance
needs only S, T and the two seed plumbing packages.

Hardest missing piece: **S2**, the identification of the centre symbol of the cylindrical section in the certified product
frame with `(∂ₛ + i∂ₜ) ⊕` the centre symbol of a genuine compact section on the compact centre (the zeroth-order compact
coefficient), re-typed from `NativeCylindricalEdgeFirst.data` to any datum with the product structure near the fibre.
Longest: T (chart transport through the time-dependent final-frame gauge).

### 6. Open obligations (explicit)

1. `SameFibreSplit` (S1–S3). 2. `EndFrameTransport`. 3. `SeedJointFredholm`, `SeedCorrespondence` (plumbing, provable now).
4. `MemberJointFredholm` (re-typed `all-strip-fredholm`), `MemberCorrespondence` (plumbing), and the constructor equality
`member baseline = endsSharedData (Q.data p) s (R·Im rot)`. 5. For the consumers: the weight cap of
`end-family-weight-cap` must contain `min η ε` (planar cap of the three crossings) and the retained `δ` is chosen below it
before `p*` (consult 021 order).

### 7. Collision risks

* `CylindricalRegularity/Interfaces.lean` (seed `DiagonalTransfer`, `EndDataRegular`, `StripClass`, `Capped`) and
  `CylindricalEndData/Interfaces.lean` are imported: edits there require rebuilding `Diagonal/*`.
* The consult-023 refactor (Codex owner): it must keep `actualSharedData`, `actualCompactEnds`, `originalFinalData`,
  `actualCompactLower_compatible`, `ActualFamily`, `lowerEmbedding`, `upperEmbedding`, `compactEndEmbedding`,
  `movedLowerEmbedding` (seed API preserved per the decision); the seed assembly relies on
  `actualSharedData … s a c ≡ endsSharedData … a (P a) s c` **definitionally**.
* The Codex same-fibre stack (`JainFirst/Pairwise/CobordismFixedBoundary{SameFibre*,Retained*,…}`) is read-only here; S2
  re-types it in new files under `Diagonal/` (lane rule 5).

### 8. Design observations (for the coordinator; nothing changed)

* **Node policy.** The record bundles two independent generic statements: the cylinder split (S, general
  `SplitDiagonalTransfer`) and the end frame transport T (regularity is invariant under the final-frame gauge and the
  coordinate change; it does not mention the cylinder). By the single-statement rule T is its own action (like
  `selection-conjugacy`), consumed by `diagonal-split-transfer` (or by `diagonal-regularity`). Suggested record: "Transfer
  end regularity to the compact final frame: a strip of an end equation is regular in a realized chart iff its compact
  final-frame image is, at the same weight." Inputs: none beyond `transverse-test-image--zero-h-final-frame`.
* The proof of the member action uses `--end-family-weight-cap` only for the cap; the planar part of that cap is proved
  here. The needs arrow `--aligned-reference-cylinder` is genuine (member families). `--actual-brane-attachment` is used
  (brane shapes); `end-blocks--constant-projection` and `--perturbation-end-readback` are used (via MC). `--all-strip-fredholm`
  is used (FJ). No arrow from `--end-data-regularity` is needed: the transfer is an implication; the consumer
  `--diagonal-regularity` combines both.
* Nothing in the base modules looks wrong. One detail: `CobordismFixedBoundaryFullAmbientNorm.cobordismFixedBoundary_norm_prodAmbient`
  is private; a public version would avoid `import all` (used here).
