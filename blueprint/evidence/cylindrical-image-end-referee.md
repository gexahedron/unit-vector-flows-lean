# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: cylindrical-test-curves--image-end-residual-regularity

Source: `research/agents/weight_actions/cylenddata/referee4/REPORT.md`

## Referee report `ieref` (5 Dec 2026): image-end residual regularity and the image-end weight cap

Transcribed by the coordinator from the referee's final message (the referee could not write this file), with the
answers condensed and every verdict, required change and replacement text kept. The referee's own files are
`research/agents/cyl_end_data/image_end/referee/ieref_Check.lean` (274 lines) and `ieref_check.log`.

### Verdict

- `cylindrical-test-curves--image-end-residual-regularity` (Formalized): **ACCURATE WITH WORDING.** The Lean is
  what the proposed statement says, and it is not vacuous. Regularity is concluded in the original frame, for the
  same strip, with the literal branes and the same δ. The conjugated coefficient in the joint-centres package is
  sound.
- New `cylindrical-test-curves--image-end-weight-cap` (Formalized): **ACCURATE WITH WORDING.**
- `cylindrical-test-curves--end-family-weight-cap` as the draft edited it: **NOT ACCURATE — keep it Open and apply
  H1** (the draft only added the arrow to the new cap; without H1 no recorded statement supplies the image-end
  weight property to `end-data-regularity`).

### Compiled check

`leanq check --agent ieref` passed strict with exit 0 and no output (receipt 20:48:06). `ImageEnd.Main`,
`FalseEnd.Main` and `Escape.Main` load together in one module with no clash. 22 enforced guards, all
`[propext, Classical.choice, Quot.sound]`: the closing theorems `imageEndResidualRegularity`, `imageEndWeightCap`,
`falseEndResidualRegularity`, `falseEndWeightCap`; the four packages; the transport lemmas; the conjugated
joint-centre lemmas and the visit lemma; `imageEndRegular_allStages`, `escapeNeighbourhood`, `smallCollars`,
`endPerturbations`; and the check's own theorems:

- `MemberEndRegular`: `EndDataRegular` re-typed to the member `Q.data p`, at every s, every k : Fin 3 and index
  `endIndex edge s k`, with the literal vertex brane and end brane.
- `memberEndRegular_of`: false-end and image-end regularity at all stages give `MemberEndRegular` (k = 0 is
  literally `imageIndex edge s`; k = 1, 2 are the false indices s and `insert edge s`).
- `trueIndex_regular`: every used true index `(t, true)` with `edge ∈ t` is covered, through `insert edge t = t`.
- `jointChain`: any height with `hEnd`, `hFinite` at the manuscript structures, no height selector; escape
  neighbourhood N, then the false cap εF (height only), then every collar U ⊆ N, then the image cap εI (height and
  collar), then every end family Q; for every δ in (0, min εF εI): `FalseEndWeight`, `ImageEndWeight`, and ONE
  residual set of p with `MemberEndRegular` at every stage and every used index.
- `consequence` (non-vacuity): a collar and a family with `EndMembers` exist; δ = min εF εI / 2 carries both weight
  properties; a parameter p exists with `MemberEndRegular`; at the literal full true index every nonstationary strip
  is the zero of a realized section chart with the literal branes and onto derivative.

### Q1 — the Lean is what the statements say, and non-vacuous

- `ImageEndRegular` (`ImageEnd/Interfaces.lean:193–198`): every nonstationary strip of
  `Q.data p (imageIndex edge s)` between end chords from the vertex constraint to the range of
  `nativeTraceEndStageParam … (insert edge s, true)` (`nativeTraceEdgeEndMap ∘ nativeStageParam`) satisfies
  `ActualStripStateRegular` with the literal branes at δ: the shape of `EndDataRegular`. Quantifier order
  (:206–218): height, `hEnd`, `hFinite`, collar, family, visits, weight, then s, then residual in p.
- **Original frame.** `Assembly.lean:72–77` takes the original strip u; `Embeddings.lean:121` gives its final-frame
  strip; the residual package gives its regularity; `Transport/Image.lean:151–161` returns regularity of the same u
  with the branes `graphBranes G φ vertex` and `nativeTraceEndStageBrane … (imageIndex edge s)` and the same δ. The
  transported chart (`ChartTransport.lean:72–79`, `:204–225`) keeps the planes, region, core, section map and core
  point. The lower brane is literally `movedBrane B₀ (chordFlow A 0 1)` (`Image.lean:115`), the upper brane
  literally the end brane (`:125`). The comparison constant stays the same (K = 1, the height flow is a product of
  rotations, `Image.lean:67–94`).
- `ImageEndWeight` (:182–187) is independent of regularity (decay jets, frame, tube, Fredholm sections; no
  surjectivity); r and η with δ < η ≤ r are chosen before p and the strip. This is the decision's
  "parameter-independent admissible decay rate".
- `ImageEndWeightCap` (:224–232): ε comes before Q (`Assembly.lean:80–89`, minimum of η over the stages). It
  depends on the height a, on `hEnd` (transversality at the labels, `Sections/Main.lean:163`), on `hFinite`, and on
  the collar U through the closed frozen set; not on Q, p or the strip.
- Visits and collar: exactly the second conjunct of `CollarEscapes` at the image index.
- **Joint centres, conjugated coefficient: sound.** Conjugation identity `FinalFrameFamily.lean:70`; the parameter
  direction is the conjugate of the derivative at the physical point (`WeightedAt.lean:83`, `:94`); the ambient
  operator is evaluated at the physical point (`AmbientAction.lean:111–119`); pointwise surjectivity
  (`UniversalAt.lean:195–205`) is `surjective_nativeCompatibleAmbientAction` at that point, composed with an
  isomorphism; density: the Hilbert dictionary is read at the physical point (`:213–223`); the visit is taken at the
  physical point (`JointCentres.lean:174–198`).
- All stages: every statement is ∀ s; for s = ∅ the index is ({edge}, true); when edge ∈ s it is (s, true).
- Build state: 21 modules, 3,699 lines, no `sorry`, `axiom` or `native_decide`; every last build receipt has exit
  0, a matching source hash and a current artifact.

### Q2 — status

Both actions may be recorded as Formalized with the proposed statements, on the condition that H1 is applied in the
same edit. The statements are not too weak for the consumers: the cap is stronger than needed (ε before Q; its
dependence on U is admissible because the collar is fixed before Q and before the cap); the regularity is per stage
and residual, and `end-data-regularity` intersects the per-stage sets with the false-end ones. `hEnd` is not used
by the proof of the action (only the cap uses it); harmless.

### Q3 — inputs

Keep `end-perturbations`, `fixed-boundary-structures`, `end-escape-collar`. Add
`transverse-test-image--zero-h-final-frame` (owner of `chordFinalFrameData`, the object of the whole proof and of
the cap's statement; not reachable from the current inputs) to both actions. Optional: `compact-end-branes`
(already reachable). Not needed: `end-nondegeneracy`, `compact-end-chords-finite` (∀-binders supplied at the
retained height by the consumer), `mixed-regularity`, the cross and Fredholm actions (only unowned generic engines
are used). Removing the arrow from `end-family-weight-cap` into this action and the reversal through the new cap
are right, given H1.

### Q4 — required changes

- **H1 — `end-family-weight-cap` statement.** Replace "and not above the cap ε(a) of
  cylindrical-test-curves--false-end-weight-cap, so that the retained weight has the false-end weight property for
  the retained end family." with "not above the cap ε(a) of cylindrical-test-curves--false-end-weight-cap and not
  above the cap ε(a, U) of cylindrical-test-curves--image-end-weight-cap at the retained collar U, so that the
  retained weight has the false-end weight property and the image-end weight property for the retained end family."
  In CHANGE: "an input of … end-family-weight-cap, whose statement now requires its cap not to exceed ε(a, U); ".
- **M1 — `end-family-weight-cap` assumptions.** Replace "Selection order (consult 021): height a; end family Q(p)
  and cylindrical families F(p, s); one weight cap for all (p, b);" with "Selection order (consults 021, 022):
  height a; one collar U inside the escape neighbourhood; end family Q(p) over U and cylindrical families F(p, s);
  one weight cap for all (p, b), taken after the collar, since the cap ε(a, U) of
  cylindrical-test-curves--image-end-weight-cap depends on it;".
- **M2 — regularity action assumptions.** Define the hypothesis: "the image-end weight property (ImageEndWeight,
  Interfaces.lean:182) is: δ > 0 and, for every stage s, a rate r and a window η with δ < η ≤ r, chosen before the
  parameter and the strip, such that every strip of the final-frame equation of every Q(p) at (insert edge s, true)
  has end readout jets at the rate r and realized weighted sections with Fredholm linearization at every weight in
  [0, η) — a decay and Fredholm property, not regularity; it holds below the cap of …".
- **M3 — inputs.** Add `transverse-test-image--zero-h-final-frame` to the regularity action and to the new cap.
- **L1.** Regularity assumptions: "regularity is transported back to the original frame: the same strip, the
  literal vertex brane and end brane of (insert edge s, true), the same weight δ, section map and core point (the
  height flow is a product of rotations, so the frame comparison constant is unchanged)."
- **L2.** Regularity statement: "for every stage s (∅ and the stages containing the edge included; for edge ∈ s the
  index is (s, true)), residually many parameters p".
- **L3.** Cap statement: "every strip of the final-frame equation of Q(p) at the index (insert edge s, true),
  between the vertex brane moved by the time-one height flow and the outgoing-image brane, has".
- **L4.** File:line anchors in the evidence: regularity — Main.lean:38; Interfaces.lean:206/182/193;
  Assembly.lean:63, :92; Centres/JointCentres.lean:203; Centres/UniversalAt.lean:94; Residual/Main.lean:82;
  Transport/Image.lean:151; Transport/Generic.lean:293; Embeddings.lean:121. Cap — Main.lean:43;
  Interfaces.lean:224; Assembly.lean:80; Sections/Main.lean:258.
- **L5.** Remove `Transport.actualStripStateRegular_finalFrame_of_original` from THEOREMS (compiled for the
  diagonal split transfer; used by neither action), or say so in the evidence.
- **L6.** The new cap's reference: use `["r-end"]` only.
- **L7.** Append to the evidence of `end-family-weight-cap`: "Update, 5 Dec (image ends): the image part is the
  proved cylindrical-test-curves--image-end-weight-cap (imageEndWeightCap, ImageEnd/Main.lean:43): ε(a, U) > 0 from
  the height and the collar, below which every weight has the image-end weight property for every end family over
  U; this action takes the minimum with it."
- **L8.** The REFEREE file must hold this report.

No change to the Lean is required. The new cap's title, assumptions and evidence are accurate as proposed.


---

## Survey: cylindrical-test-curves--image-end-residual-regularity

Source: `research/agents/weight_actions/cylenddata/image-end-survey-PLAN.md`

## Plan: `cylindrical-test-curves--image-end-residual-regularity` (survey/architect `ier`, 5 Dec 2026)

Route: consults 021 and 022 (`blueprint/evidence/cylindrical-end-regularity-decision.md`): "For image ends, prove
regularity directly for `nativeTraceEdgeEndMap ∘ nativeStageParam (insert edge s)` … establish its frozen-end decay,
weighted Fredholm charts, universal surjectivity and residual selection. The uniform requirement is a
parameter-independent admissible decay rate; constants and chart windows may depend on the strip." Same-witness rule:
`blueprint/evidence/cylindrical-boundary-escape-referee.md` (every statement for every height with the end hypotheses,
every collar, every end family; no height selector except in non-vacuity corollaries). Nothing below designs another
route or weakens the record statement.

### 0. Verdict

**Not closed; not closable in one short step, but no new analysis is needed.** Compiled now (strict `leanq build`, no
`sorry`, no axiom): the exact statements (weight property, regularity, residual action, weight cap), five package
statements, a checked assembly `JC → RR → FT → action` and `SA → weight cap`, package CT (proved), the hypothesis
tracing at a given height (`imageEnd_hypotheses_at_height`, from the proved `escapeNeighbourhood`), and an audit.

Every analytic step has a **manifold-generic theorem that applies verbatim** once the image end is read in its exact
final frame `chordFinalFrameData (Q.data p (insert edge s, true))` (zero Hamiltonian, time-dependent compatible
structure, the vertex brane moved by the height flow, the image brane unchanged). These generic theorems are the
fixed-boundary engines of `JainFirst/Pairwise/CobordismFixedBoundary*`; despite the prefix they are stated for an
arbitrary manifold `M` with an ambient embedding, arbitrary Lagrangian embeddings `j₀`, `j₁`, an arbitrary zero-H
family frozen off a closed set, and they are built on the very native engines the decision names
(`SpatialStripTube.spatialRelativeSection`, `surjective_stripWeightedUniversal_of_hilbertWindow`,
`exists_nativeRelative_badParameterNeighborhood`, `StripSectionChart.withRelativeSection_realized`). What remains is
four packages of re-typing and wiring (≈ 1,700–2,300 lines, all parallel), the largest being JC (joint section and
universal surjectivity for the final-frame transport of the end family's coefficient), and one small piece of new
generic infrastructure, FT (transport of a realized chart from the final frame back to the original strip).

**Hardest missing piece:** JC — the parameter derivative and the ambient action of the final-frame family: the
coefficient of `chordFinalFrameData (Q.data p i)` is the end family's relative-Hilbert coefficient conjugated by the
flow derivative and sampled at the physical point `(t, chordFlow 1 t y)`, so the generic cobordism universal theorem
(`exists_cobordismFixedBoundary_hilbertUniversalSurjective_at`, whose `hCoeff` demands the unconjugated form) cannot
be applied as is; its 3-file proof must be re-typed with the conjugation (same engine, same pointwise surjectivity).

### 1. Collision check (done first)

* `research/agents/cyl_end_data/image_end/survey/` was empty; `JainFirst/Unconditional/CylindricalEndData/ImageEnd/`
  did not exist; no untracked file under `CylindricalEndData`.
* `blueprint/coordination.md`, row "Claude cylindrical regularity and end data" (this lane) owns `CylindricalEndData`;
  nobody claims the image ends. Lane siblings: `meg` (`Gaps/`, member end gaps), `rtd` (blueprint draft) — disjoint.
* Read only, possibly concurrent: `ContinuationWeight/` (untracked `ZeroHamiltonianEnds*`), `CylindricalRegularity/`.

### 2. The exact statements (`ImageEnd/Interfaces.lean`, compiled)

Objects: `G φ edge`, `hR : 0 < R`, `[Fact (R < 1/8)]`; manuscript structures `hJ₀ = productStructure_compatible`,
`Up = manuscriptUpper hR edge` (so `upper (s, true) = Φ_*J₀`); `P a i = originalHeightData hJ₀ Up hUp a i`;
`imageIndex edge s = (insert edge s, true)`.

* `imageFinal Q s p := chordFinalFrameData (Q.data p (imageIndex edge s)) hσ` (`:161`).
* `imageLower a s := movedVertexEmbedding G φ (P a (imageIndex edge s))` (`chordFlow 0 1 ∘ vertexBraneParam`),
  `imageUpperEmbedding hR edge s` (`nativeTraceEndStageParam … (insert edge s, true)`) (`Embeddings.lean`).
* `imageFrozenSet a U := {q | (q.1, chordFlow (P a (∅,false)) 1 q.1 q.2) ∈ closure (endFreeRegion … a U)}`.
* `SpherePhysicalSections j₀ j₁ v r η` (structure, `:110`); `ImageJointCentreAt` (`:132`): frame, end readout jets at rate `r`, matrix bound, compact
  tube, Fredholm weighted sections for `0 ≤ δ < η` — the sphere-product copy of the field list of
  `MixedStageCobordismFamilyPhysicalSections` (`MixedStageCobordismRelativeFamilyUniformSections.lean:61`).
* **`ImageEndWeight a U Q δ`** (`:182`): `0 < δ ∧ ∀ s, ∃ r η, δ < η ∧ η ≤ r ∧ ∀ p {x y} (v : Strip (imageFinal Q s p)
  x y), Nonempty (SpherePhysicalSections (imageLower a s) (imageUpperEmbedding s) v r η)`. The rate `r` is chosen
  before `p` (parameter-independent decay rate, the decision's uniform requirement); frames, tubes, constants depend
  on the strip.
* **`ImageEndRegular a U Q p s δ`** (`:193`): `∀ (x y : EndChord … (Q.data p (imageIndex edge s)) (imageIndex edge s))
  (u : Strip _ x y), u.Nonstationary → ActualStripStateRegular B₀ (nativeTraceEndStageBrane hR _ edge (imageIndex
  edge s)) δ u` — the shape of `CylindricalRegularity.EndDataRegular` and of `FalseEndRegular`, original frame.
* **`ImageEndResidualRegularity`** (`:206`, the action): `∀ a (hEnd : ∀ s, NondegenerateChordEndpoints (P a (imageIndex
  edge s)) (vertexBraneParam G φ) (nativeTraceEndStageParam … (imageIndex edge s))) (hFinite : ∀ s, Finite (EndChord
  … (P a (imageIndex edge s)) _)) U, EndCollar … a U → ∀ Q : EndFamily hJ₀ Up hUp a U, (∀ p s, EndVisits … (Q.data p
  (imageIndex edge s)) (imageIndex edge s)) → ∀ δ, ImageEndWeight a U Q δ → ∀ s, ∀ᶠ p in residual Λ,
  ImageEndRegular a U Q p s δ`.
* **`ImageEndWeightCap`** (`:224`): same binders up to `EndCollar`, then `∃ ε > 0, ∀ Q δ, 0 < δ → δ < ε →
  ImageEndWeight a U Q δ` (the cap depends on the height and the collar only; to be composed by `min` into the cap of
  `end-family-weight-cap`, which is computed after the collar and before any selection).

#### Hypothesis tracing (only proved nodes)

| binder | source |
| --- | --- |
| `a`, `hEnd`, `hFinite` (image parts) | the one retained invocation of `exists_nativeCylindricalEnds_aligned_references` (`NativeCylindricalEndsAlignedReferences.lean:50`, node `transverse-test-image--common-height-family`); conjuncts = nodes `--end-nondegeneracy`, `--compact-end-chords-finite`; at the manuscript structures (`fixed-boundary-structures`) |
| `U`, `EndCollar` | `smallCollars` (`CylindricalEndData/Collars.lean:48`) inside the neighbourhood `N` of `escapeNeighbourhood` (`Escape/Neighbourhood.lean:285`, node `end-escape-collar`) |
| `Q : EndFamily` | `endPerturbations` (`CylindricalEndData/Main.lean:45`, node `end-perturbations`); `EndMembers` not needed |
| `EndVisits` at image indices | `escapeNeighbourhood`; compiled fit `imageEnd_hypotheses_at_height` (`Assembly.lean:109`) |
| `δ`, `ImageEndWeight` | **Open** node `end-family-weight-cap` (retained `δ`), via `min` with the cap of `ImageEndWeightCap` (proved from package SA by `imageEndWeightCap_of_sections`, `Assembly.lean:80`) |

`imageEnd_at_height_of_packages` (`Assembly.lean:124`) checks the whole tracing at a given height without a selector;
the audit's non-vacuity `example` uses `retainedEscapeCollar` (a corollary only, it re-invokes the selector).

### 3. The standard proof, step by step

| step | status | where |
| --- | --- | --- |
| Final frame (exact transport of the equation) | **generic, as is** | `chordFinalFrameData`, `chordFinalFrameStrip`, `chordFinalFrameStrip_nonstationary_iff` (`HamiltonianImageStripData.lean:208`, `HamiltonianImageStripCarriers.lean:42,143`); Lagrangian moved brane `chordFlowForward_lagrangianEmbedding` (`MixedStageFinalFrameEndCharts.lean:60`); transversality at the final points `nondegeneratePair_chordFinalFrame` (`ContinuationWeight/FinalFrameSpectral.lean:229`) from `endPair_nondegenerate` (`Escape/Neighbourhood.lean:100`). Package CT proved. |
| Frozen-end decay, parameter-independent rate | **generic, as is** | `exists_cobordismFixedBoundary_family_finiteEnd_uniformReadoutJets` (`CobordismFixedBoundaryFamilyFiniteEndRate.lean:41`) / `…_family_common_actualExponentialEndJets` (`CobordismFixedBoundaryFamilyCommonEndJets.lean:44`): **nonautonomous** (time-dependent `J`), zero-H, family frozen on an open set around the chord point; rate before the parameter and the strip. Inputs: final-frame family (zero H), frozen on `φ₀₁(interior U)` by `EndFamily.frozen` + chord germs. The round/autonomous theorems (`exists_sameFlow_commonInputTailC1`, `SelectedWeight/EndDecay.lean:63`, `exists_autonomous_tail_allOrders_exp`) do **not** apply (they need a time-independent `J`); not needed. |
| Weighted Fredholm charts | **generic, as is** + short wiring (SA) | `exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm` (`CobordismFixedBoundaryFamilyUniformWeightFredholm.lean:53`): one window `η` before parameter, strip, frame and tube; generic compact tube `exists_cobordismFixedBoundary_compactNativeTube` (`CobordismFixedBoundaryCompactTube.lean:130`). Frames: `exists_cobordismFixedBoundary_certifiedSphereProductFrame` (`CobordismFixedBoundaryCertifiedSphereFrame.lean:159`; the frame is the private `fixedBoundary_certFrameSphereProduct`, use `import all`) + symplectic constancy `StripProductTransport.tangentFromModel_eval₂` (`RoundGraphSpatialSymplecticFrame.lean:66`); `exists_cobordismFixedBoundary_boundedMatrixDerivative` (`FrameMatrixProfile.lean:138`). Template of the wiring: `exists_mixedStageCobordismRelativeFamilyUniformLabelSections` (`MixedStageCobordismRelativeFamilyUniformSections.lean:79`). The round compatible core (`MixedStageCompatibleCore*`) does not apply and is not needed. |
| Joint section | **generic, as is** (given two inputs) | `exists_cobordismFixedBoundary_normedJointSection_at` (`CobordismFixedBoundaryNormedJointSection.lean:354`) needs only `JointStripComplexSmooth` of the family, freezing off a closed `K`, chords avoiding `K`, and a parameter section `P₀` with `HasFDerivAt P₀ L` and its a.e. formula. Built on `SpatialStripTube.spatialRelativeSection` (`:191`). **Re-type:** joint smoothness of the final-frame family (new lemma) and `P₀`/`L` (re-type of `exists_cobordismFixedBoundary_hilbertWeightedDerivative_at`, `HilbertWeightedAt.lean:58`, with the flow conjugation). |
| Universal surjectivity at a visit | **engine as is; proof re-typed** | engine `surjective_stripWeightedUniversal_of_hilbertWindow` (`RelativeAmbientComplexWindow.lean:89`); test identity `cobordismFixedBoundary_actualComplexInteriorTests` (`CobordismFixedBoundaryFiniteCokernelTests.lean:91`, as is); pointwise `surjective_nativeCompatibleAmbientAction` (`NativeRelativeAmbientAction.lean:50`, as is, with the composite frame `F'.frame⁻¹ ∘ T⁻¹`); window `exists_cobordismFixedBoundary_supportedWindow_of_endFaces` (`SupportedWindow.lean:69`). Re-type the body of `exists_cobordismFixedBoundary_hilbertUniversalSurjective_at` (`HilbertUniversalAt.lean:66`) and `exists_cobordismFixedBoundary_smoothAmbientAction` (`SmoothAmbientAction.lean:81`) with `R z = χ(t, ι u z) • (F'.frame z)⁻¹ ∘ T_z⁻¹ ∘ nativeCompatibleAmbientAction σ J₀ ι normalize (u z) (c q) (∂ₜu − X_H u)`, `u = chordFlow 1 t ∘ v` the physical strip; visits from `EndVisits` (original frame: same points, `∂ₜv = T⁻¹(∂ₜu − X_H)`, same time–target injectivity). |
| Local bad sets | **generic, as is** | `exists_cobordismFixedBoundary_recoveredNativeRegularity_of_jointSection_labels` (`CobordismFixedBoundaryRecoveredRegularityLabels.lean:59`; built on `exists_nativeRelative_badParameterNeighborhood` and `withRelativeSection_realized`); isometry input `norm_mvfderiv_sphereProductInclusion` (`StationarySphereFrameNorm.lean:80`). |
| Residual selection | **generic, as is** | `exists_cobordismFixedBoundary_denseRegularParameters_of_orderedEndCovers` (`CobordismFixedBoundaryOrderedEndRegularityCover.lean:36`), `residual_of_dense_Gδ`, `secondCountableTopology_hilbertParameters` (`SeparableHilbertParameters.lean:46`). Wiring template: `Cross.residual_cross_of_atlas` (`CylindricalRegularity/Cross/Main.lean:96`) minus the cross classification; strata = pairs of seed chords (finite by `hFinite`). |
| Back to the original strip | **new generic lemma (FT)** | no existing transport of `StripSectionChart.SectionRealized` along the final frame (searched: none; `DiagonalTransfer` will need the opposite direction). See package FT. |
| Weight cap | **from SA by `min`** (assembled) | `imageEndWeightCap_of_sections` (`Assembly.lean:80`). The cap of SA is obtained by applying the generic family theorem to the family indexed by `Σ Q, Λ` (all end families over the collar are frozen to the same seed off the same set), so it depends on `(a, U)` only. |

### 4. Packages (statements in `Interfaces.lean`; assembly in `Assembly.lean`)

| pkg | statement | status | size | start lemmas | risk |
| --- | --- | --- | --- | --- | --- |
| CT | `ImageChordTransport` (`:344`) | **proved** `exists_finalStrip_of_endStrip` (`Embeddings.lean:121`), `imageChordTransport` (`Assembly.lean:58`) | 40 | `chordFinalFrameStrip`, set relabelling | — |
| SA | `ImageUniformSections` (`:242`) | open | 250–350 | §3 "Fredholm"; adapter facts: zero H (`chordFinalFrameData` is zero-H by `rfl`), `hJ₀` (`stripData_freezeSmooth_compatible`, `HamiltonianImageContinuationData.lean:66`), Lagrangian (`movedVertexEmbedding_isLagrangian`, `imageUpperEmbedding_isLagrangian`), `K = imageFrozenSet` closed (continuity of `(t,y) ↦ (t, chordFlow 1 t y)`), chords avoid `K` (`closure (chordFlowFreeTarget P U) ⊆ {t ∈ [0,1], chordFlow t 0 x ∉ interior U}`, `ChordFlowPhysicalFreeRegion.lean:58`, and `EndCollar`), frozen off `K` (`EndFamily.frozen` through `chordFinalFrameFamily_apply`, `HamiltonianImageStripData.lean:129`), labels = seed `EndChord`s, `hx` (`chord_eq_flow`), `hTrans` (`nondegeneratePair_chordFinalFrame` ∘ `endPair_nondegenerate`), `hCover` (`chordFinalFrameChordEquiv` `:241` + `chordEquivOfHamiltonian` `FirstLemmas.lean:49`); frames as in §3; `hRaw` from `CobordismFixedBoundaryEndReadoutJets.firstJet` (`CobordismFixedBoundaryPhysicalEndProfiles.lean:56`). | medium-low (casts between `chordFinalFrameTransport` of a member and of the seed: same Hamiltonian, different terms) |
| JC | `ImageJointCentres` (`:264`) | open | 600–800 | (a) `JointStripComplexSmooth` of `p ↦ imageFinal Q s p` from `Q.jointSmooth` and the smooth flow/derivative (`chordFinalFrameFamily_apply`, `timeDependentFlowMFDerivEquiv`), ~120; (b) parameter section re-typed from `HilbertWeightedAt.lean:58` with `fderiv_nativeRelativeHilbert_family` (`NativeRelativeHilbertDerivative.lean:63`), `fderiv_nativeCayleyParameterFamily` (`NativeKleinHilbertDerivative.lean:103`), conjugation by `chordFinalFrameTransport`, residual identity `stripResidual A u = T (stripResidual A' v)`, ~250; (c) universal surjectivity re-typed from `HilbertUniversalAt.lean:66` + `SmoothAmbientAction.lean:81` (§3), ~300; (d) glue `exists_cobordismFixedBoundary_normedJointSection_at`, ~50 | medium (Lp derivative bookkeeping; templates exist line by line) |
| RR | `ImageFinalResidual` (`:292`) | open | 180–250 | §3 "Local bad sets", "Residual selection"; `Cross/Main.lean:96` (generic part) | low-medium |
| FT | `ImageFrameTransport` (`:329`) | open | 400–600 | new: given a realized `c' : StripSectionChart (chordFinalFrameData A) x' y' 4 δ` at `v = chordToFinalMap A u.map`, define `c` with the same planes/region/core/section map, `c.map b = chordFromFinalMap A (c'.map b)` (`HamiltonianImageStripMaps.lean:49`), `c.frame b w = c'.frame b w ∘ T⁻¹` (`T = chordFinalFrameTransport A _ t`). Check the 13 clauses of `SectionRealized` (`NativeInterface/V2/Strips.lean:77`): residual identity (pointwise, for all smooth maps; from the `equation` proof of `chordFinalFrameStrip`), boundary tangents (at `t = 0` through `d chordFlow 0 1`; at `t = 1` the transport is the identity, `nativeCylindricalFinalFrame_upper`'s `he`, `NativeCylindricalEndReferenceData.lean:110`), `TubularChartRealization` (`Tube.lean:32`) with `tube(q,w,e) = chordFlow A 1 (Im w) (tube'(q,w,e))` (`chordFlow_contMDiff`), the `HasMFDerivAt` clause (chain rule), the norm clause with the same constant: the height flow is a product of rotations (`mixedStage_chordFlow_eq_axisRotation`, `MixedStageAmbientTube.lean:108`, via `chordFlow_eq_of_hamiltonian`) and the cast norm is the ambient norm (`norm_mvfderiv_sphereProductInclusion`). Branes: `cobordismFixedBoundary_embeddingBrane (imageUpperEmbedding …)` vs `nativeTraceEndStageBrane … (imageIndex edge s)` (same embedding; `TangentAt` equal). | medium (no template; elementary but many clauses; tangent-space casts on the sphere product) |

**Parallelism:** SA ∥ JC ∥ RR ∥ FT — the four statements are compiled and independent (RR takes JC's conclusion as
a hypothesis; JC takes SA's sections only through its own binders). Inside JC, (a) ∥ (b)+(c). Then `Main.lean`
(closing theorems `imageEndResidualRegularity`, `imageEndWeightCap`, audit): ~80 lines. Total ≈ 1,550–2,100 lines,
mostly re-typed copies of generic proofs under `CylindricalEndData/ImageEnd/` (no base module edited).

Recommended order if not parallel: SA (gives the cap; validates the adapter facts JC and RR also need), FT (new, risk
earliest), RR, JC.

### 5. What stays open (explicit obligations)

1. `ImageUniformSections` (SA), `ImageJointCentres` (JC), `ImageFinalResidual` (RR), `ImageFrameTransport` (FT).
2. The retained `δ` with `ImageEndWeight` for the retained `Q`: owned by `end-family-weight-cap` (Open); it must take
   `min` with the `ε(a, U)` of `ImageEndWeightCap` after fixing the collar. Note for that node: the image cap depends
   on the collar (the frozen set), unlike the false cap `ε(a)`.
3. Blueprint (coordinator): inputs of `image-end-residual-regularity` should include `fixed-boundary-structures`,
   `end-perturbations`, `end-escape-collar` (visits), `end-nondegeneracy`, `compact-end-chords-finite` (the image parts
   of `hEnd`, `hFinite`, now explicit binders of the statement) and `end-family-weight-cap` (the retained `δ`). The
   record's phrase "for the retained end family Q over the escape collar … and the retained weight δ" is realised in
   the ∀-form (every height with the image hypotheses, every collar, every end family with visits, every weight with
   `ImageEndWeight`), as for the false ends.
4. `end-data-regularity` takes the finite intersection over the image indices `imageIndex edge s` (residual per `s`,
   `imageEndRegular_allStages`) and over the false indices (`falseEndRegular_allStages`).

### 6. Collision risks

* New namespace `JainFirst.Unconditional.CylindricalEndData.ImageEnd`; names `imageIndex`, `imageFinal`,
  `imageLower`, `movedVertexEmbedding`, `imageUpperEmbedding`, `imageFrozenSet`, `SpherePhysicalSections`,
  `ImageJointCentreAt` are new (no clash with `Pairwise.lowerEmbedding`/`upperEmbedding`, which are cobordism-typed).
* FT is generic and is needed in the opposite direction by `diagonal-split-transfer` (`DiagonalTransfer`: original
  end regularity → final-frame cylinder strips). Whoever does FT first should state it for both directions
  (`chordToFinalMap`/`chordFromFinalMap`) in a generic module, to avoid two copies.
* JC re-types three cobordism files; if the cobordism lane later generalises `exists_cobordismFixedBoundary_hilbert*`
  to conjugated coefficients, JC shrinks to wiring.
* Lean pitfall found here (record for proof agents): in a `variable` block, `(j₀ : SmoothEmbedding I₀ Iₛ ∞ N₀ Pt)`
  with `Iₛ`, `Pt` local notations silently elaborated to `sorry` (no error at the `variable` line; declarations
  using it were dropped with only unused-variable lint errors). Put such embeddings as explicit binders. Also pass
  `(I₀ := …) (I₁ := …) (N₀ := …) (N₁ := …)` to `CobordismFixedBoundaryCompactTube` and
  `cobordismFixedBoundaryTracePlanes`, otherwise `ChartedSpace ?H ?N` is stuck; write `range (j₀ : N₀ → Pt)` (the `⇑`
  coercion failed in binders).

### 7. Files and strict results

| file | lines | result |
| --- | --- | --- |
| `JainFirst/Unconditional/CylindricalEndData/ImageEnd/Embeddings.lean` | 133 | `leanq build` passed (`ier_build_embeddings.log`) |
| `JainFirst/Unconditional/CylindricalEndData/ImageEnd/Interfaces.lean` | 352 | `leanq build` passed (`ier_build_interfaces.log`) |
| `JainFirst/Unconditional/CylindricalEndData/ImageEnd/Assembly.lean` | 144 | `leanq build` passed (`ier_build_assembly.log`) |
| `JainFirst/Unconditional/CylindricalEndData/ImageEnd/Audit.lean` | 96 | `leanq build` passed (`ier_build_audit.log`); 14 enforced `[propext, Classical.choice, Quot.sound]` guards, 4 examples (CT; JC+RR+FT ⟹ action; SA ⟹ cap; non-vacuity of the visits at `retainedEscapeCollar`) |
