module

public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingAssembly
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingJets
public import JainFirst.Unconditional.ContinuationBreakingFrames.Admissible
public import JainFirst.Unconditional.ContinuationChordEnds.Paper
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedTangents
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityMovingSelected

/-!
# The moving constructor `selectedMoving` of `PaperBreakingFrames` (roadmap R5)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`),
agent `cbf-m`.

`paperAdmissibleFrames_moving`: for every weight `δ ≥ 0`, the `selectedMoving` branch of the
strengthened statement `PaperAdmissibleFrames` (Admissible.lean; hence of `PaperBreakingFrames`)
holds: for every member `c` of the stored moving family `Kf`, every negative and every positive
matched breaking `(w, u)` carries an admissible retained family of the moving class
(`NegativeMovingFrames` / `PositiveMovingFrames`) about the literal preglue family, in EXACTLY the coordinates
`movingCollarCoordinates` of `PaperBreakingPreglue`, with the actual moving branes
`regularityMovingLowerBrane` / `regularityMovingUpperBrane`, tube radius and background bounds fixed
before the neck length. No hypothesis beyond the parameters of `PaperContinuation`:

* zero Hamiltonian of the end datum: `retainedData_hamiltonian_zero`;
* exact collars: `Kf.family.exact_negative/positive`, `Kf.lower_negative/positive_collar`
  (`movingNegativeExactCollar`, `movingPositiveExactCollar` of the preglue lane);
* the branes, their supports and closedness: `lowerEmbedding_range`, `lowerBrane_support`,
  `gaugeImage_outgoingLower_eq_movingLower`, `gaugeImage_upper_eq_upper`,
  `cylindricalLower/UpperBrane_support_isClosed`;
* the ends of every K-strip are chords: `selectedMoving_levels` (chord-end action) through
  `exists_endChords`;
* bounded first jets of every K-strip and every endpoint strip, weight-free:
  `exists_continuation_fderiv_bound_zeroH` with the transversality `retained_outgoing_tangent_isCompl` /
  `retained_incoming_tangent_isCompl` of the published end certificate `paperEnd hQ` (the same
  certificate as the coordinates).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "S₀" => Floer.closedStrip

/-! ## The end paths of a continuation strip are chords -/

section Ends

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}

open JainFirst.Unconditional.ContinuationChordEnds in
/-- **Both end paths of a continuation strip are chords** of the end data, whenever the limit levels
of the datum complete at their chord ends (the published chord-end statement). -/
theorem exists_endChords {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {ANeg APos : StripData form} {L0Neg L1Neg L0Pos L1Pos : Set M}
    (hLL : LimitLevelsComplete K lower upper ANeg APos L0Neg L1Neg L0Pos L1Pos)
    {input output : C(ChordInterval, M)} (w : ContinuationStrip K lower upper input output) :
    ∃ (xNeg : HamiltonianChord ANeg L0Neg L1Neg) (xPos : HamiltonianChord APos L0Pos L1Pos),
      output = xNeg.val ∧ input = xPos.val := by
  let v := stripMap w.map
  have hEq : ∀ z ∈ openStrip, ContinuationEquationAt K v z := fun z hz ↦
    (continuationEquationAt_iff K v z).2 (w.equation z hz)
  have h0 : chordParameter (0 : ℝ) = chordStart := Subtype.ext (by norm_num [projIcc])
  have h1 : chordParameter (1 : ℝ) = chordFinish := Subtype.ext (by norm_num [projIcc])
  have hLow : ∀ z ∈ closedStrip, z.2 = 0 → v z ∈ lower (stripParameter z.1) := by
    intro z _ hz0
    change w.map (stripParameter z.1, chordParameter z.2) ∈ _
    rw [hz0, h0]
    exact w.atLower _
  have hUp : ∀ z ∈ closedStrip, z.2 = 1 → v z ∈ upper (stripParameter z.1) := by
    intro z _ hz1
    change w.map (stripParameter z.1, chordParameter z.2) ∈ _
    rw [hz1, h1]
    exact w.atUpper _
  have hCpt : IsCompact (closure (v '' closedStrip)) :=
    (isCompact_range w.map.continuous).closure_of_subset
      (by rintro _ ⟨z, -, rfl⟩; exact mem_range_self _)
  have hInt : IntegrableOn (continuationRawDensity K v) openStrip := by
    have h : continuationRawDensity K v = continuationDensity K w.map :=
      funext fun z ↦ (continuationDensity_eq_continuationRawDensity K w.map z).symm
    rw [h]
    exact w.finiteEnergy
  obtain ⟨xN, xP, -, hN, hP, -⟩ := hLL v w.smooth hEq hLow hUp hCpt hInt
  refine ⟨xN, xP, ?_, ?_⟩
  · ext t
    have hc : chordParameter (t : ℝ) = t := projIcc_val zero_le_one t
    have hl := hN.tendsto_at t.property
    have hm : Tendsto (fun s : ℝ ↦ v (s, (t : ℝ))) atBot (𝓝 (output (chordParameter (t : ℝ)))) := by
      have h := (w.map.continuous.tendsto (chordStart, chordParameter (t : ℝ))).comp
        (stripParameter_tendsto_atBot.prodMk_nhds tendsto_const_nhds)
      rw [w.atOutput] at h
      exact h
    have := tendsto_nhds_unique hm hl
    rwa [hc] at this
  · ext t
    have hc : chordParameter (t : ℝ) = t := projIcc_val zero_le_one t
    have hl := hP.tendsto_at t.property
    have hm : Tendsto (fun s : ℝ ↦ v (s, (t : ℝ))) atTop (𝓝 (input (chordParameter (t : ℝ)))) := by
      have h := (w.map.continuous.tendsto (chordFinish, chordParameter (t : ℝ))).comp
        (stripParameter_tendsto_atTop.prodMk_nhds tendsto_const_nhds)
      rw [w.atInput] at h
      exact h
    have := tendsto_nhds_unique hm hl
    rwa [hc] at this

end Ends

/-! ## Every selected moving problem -/

section Paper

open JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "RD" => RemainingDart edge
local notation "MFibre" => ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
  (RD → EuclideanSpace ℝ (Fin 2)))
local notation "MAmb" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "MFeatureBase" => CobordismFixedBoundaryFeatures MFibre MAmb
local notation "MFeature" => (Point × (ℝ × MFeatureBase))
local notation "MJet" => (MFeature × (Point →L[ℝ] MFeature))
local notation "Track" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)

local instance movingPaperFeatureBaseNormedGroup : NormedAddCommGroup MFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingPaperFeatureBaseNormedSpace : NormedSpace ℝ MFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingPaperFeatureNormedSpace : NormedSpace ℝ MFeature := Prod.normedSpace
local instance movingPaperFeatureDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] MFeature) := by
  let _ : SMulCommClass ℝ ℝ MFeature := smulCommClass_self ℝ MFeature
  exact ContinuousLinearMap.toNormedSpace
local instance movingPaperJetNormedSpace : NormedSpace ℝ MJet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
/-- The moving jet space is proper (finite-dimensional). -/
local instance movingPaperJetProper : ProperSpace MJet := by
  let _ : FiniteDimensional ℝ (MFibre →L[ℝ] MAmb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ MFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] MFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ MJet

local instance movingPaperTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance movingPaperTraceManifold : IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **The moving constructor of `PaperAdmissibleFrames`** (hence of `PaperBreakingFrames`). For every
weight `δ ≥ 0`, every member of the stored moving family, every negative and every positive breaking
carries an admissible retained family of the moving class (`NegativeMovingFrames` /
`PositiveMovingFrames`) about the literal preglue family of `continuation-maps--breaking-preglue`, in
the coordinates of `PaperBreakingPreglue`, with the actual moving branes. -/
theorem paperAdmissibleFrames_moving (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (s : Finset E) (he : edge ∉ s) (p bCyl : Λ) (forward : Bool)
    (Kf : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hR WB s a
      (retainedData hQ W p s bCyl) forward) :
    PaperAdmissibleFrames hQ W ordinaryAxes F aL δ (.selectedMoving s he p bCyl forward Kf) := by
  intro c
  have hSymp : (NativeCylindricalEdgeFirst.edgeForm RD).IsSymplectic :=
    SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)
  have hH := retainedData_hamiltonian_zero hQ W s p bCyl
  have hLL := JainFirst.Unconditional.ContinuationChordEnds.selectedMoving_levels hQ W s he p bCyl
    forward Kf c
  -- the branes
  let P₀ := originalHeightData hRef Up hUp a (∅, false)
  let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile := contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
  let σ₁ : ContDiff ℝ ∞ (WB).incomingProfile := contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)
  let lo := lowerEmbedding G φ edge P₀ σ₀
  let hi := upperEmbedding edge hR s
  let K₀ := compactSupport edge (originalMovedLower G hRef Up hUp a)
  have hlo : range lo = cobordismFixedBoundaryLower (WB).outgoingProfile K₀ :=
    lowerEmbedding_range G φ edge P₀ σ₀
  have hclosed₀ : IsClosed (range lo) := by
    have h := JainFirst.Unconditional.ContinuationChordEnds.cylindricalLowerBrane_support_isClosed
      G φ edge P₀ σ₀
    rwa [lowerBrane_support, ← lowerEmbedding_range] at h
  have hclosed₁ : IsClosed (range hi) :=
    JainFirst.Unconditional.ContinuationChordEnds.cylindricalUpperBrane_support_isClosed edge hR s
  have hLower (t : ChordInterval) :
      (movingEndBrane WB forward (cobordismFixedBoundary_embeddingBrane lo) chordStart t).support =
        cobordismFixedBoundaryLower
          (NativeCylindricalSelectedComparison.movingProfile WB forward t) K₀ := by
    change ((cobordismFixedBoundary_embeddingBrane lo).continuationGaugeImage
      (NativeCylindricalSelectedComparison.planarGaugeDiffeomorph WB (NativeCylindricalSelectedComparison.taperedGaugeClock forward (t, chordStart)))).support = _
    rw [NativeCylindricalSelectedComparison.gaugeImage_outgoingLower_eq_movingLower G φ edge P₀ WB
      forward σ₀ t]
    exact lowerBrane_support G φ edge P₀
      (NativeCylindricalSelectedComparison.contDiff_movingProfile_at_boundary WB forward t)
  have hUpper (t : ChordInterval) :
      (movingEndBrane WB forward (cobordismFixedBoundary_embeddingBrane hi) chordFinish t).support =
        range hi := by
    change ((cobordismFixedBoundary_embeddingBrane hi).continuationGaugeImage
      (NativeCylindricalSelectedComparison.planarGaugeDiffeomorph WB (NativeCylindricalSelectedComparison.taperedGaugeClock forward (t, chordFinish)))).support = _
    rw [NativeCylindricalSelectedComparison.gaugeImage_upper_eq_upper edge WB forward s t]
    rfl
  -- the brane data of the end chords
  let Lout := lowerBrane G φ edge P₀ σ₀
  let Lin := lowerBrane G φ edge P₀ σ₁
  let Ub := upperBrane edge hR s
  have : Lout.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  have : IsManifold Lout.model ∞ Lout.carrier := lowerBrane_isManifold G φ edge P₀ σ₀
  have : Lin.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  have : IsManifold Lin.model ∞ Lin.carrier := lowerBrane_isManifold G φ edge P₀ σ₁
  have : Ub.model.Boundaryless :=
    inferInstanceAs ((IT).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  have : IsManifold Ub.model ∞ Ub.carrier := upperBrane_isManifold edge hR s
  have hLagOut := lowerBrane_isLagrangian G φ edge P₀ σ₀
  have hLagIn := lowerBrane_isLagrangian G φ edge P₀ σ₁
  have hLagUp := upperBrane_isLagrangian edge hR s
  have htOut : ∀ p q, Lout.embedding p = Ub.embedding q →
      IsCompl (LinearMap.range (mfderiv Lout.model _ Lout.embedding p).toLinearMap)
        (LinearMap.range (mfderiv Ub.model _ Ub.embedding q).toLinearMap) := fun p q hpq ↦
    retained_outgoing_tangent_isCompl G φ edge hR WB hRef Up hUp a (paperEnd hQ) s p q hpq
  have htIn : ∀ p q, Lin.embedding p = Ub.embedding q →
      IsCompl (LinearMap.range (mfderiv Lin.model _ Lin.embedding p).toLinearMap)
        (LinearMap.range (mfderiv Ub.model _ Ub.embedding q).toLinearMap) := fun p q hpq ↦
    retained_incoming_tangent_isCompl G φ edge hR WB hRef Up hUp a (paperEnd hQ) s he p q hpq
  have hStart : Track forward chordStart = if forward then Lout.support else Lin.support :=
    Kf.lower_negative_collar chordStart (Or.inl rfl)
  have hFinish : Track forward chordFinish = if forward then Lin.support else Lout.support :=
    Kf.lower_positive_collar chordFinish (Or.inl rfl)
  -- bounded first jets of every endpoint strip
  have hUout : ∀ {L : Set (CobordismFixedBoundaryAmbient (RD → UnitSphere))} (_ : L = Lout.support)
      {x y : HamiltonianChord (retainedData hQ W p s bCyl) L Ub.support}
      (u : Strip (retainedData hQ W p s bCyl) x y),
      ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap u.map z)) S₀ z‖ ≤ B := by
    intro L hL x y u
    exact exists_continuation_fderiv_bound_zeroH hSymp hH hLagOut hLagOut hLagUp htOut htOut
      hL.symm hL.symm rfl
      (JainFirst.Unconditional.ContinuationChordEnds.ofStripData_exactOnStripData _ _)
      (JainFirst.Unconditional.ContinuationChordEnds.ofStripData_exactOnStripData _ _)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      u.toContinuation x rfl y rfl incl (cobordismFixedBoundary_fullAmbientInclusion RD).contMDiff
  have hUin : ∀ {L : Set (CobordismFixedBoundaryAmbient (RD → UnitSphere))} (_ : L = Lin.support)
      {x y : HamiltonianChord (retainedData hQ W p s bCyl) L Ub.support}
      (u : Strip (retainedData hQ W p s bCyl) x y),
      ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap u.map z)) S₀ z‖ ≤ B := by
    intro L hL x y u
    exact exists_continuation_fderiv_bound_zeroH hSymp hH hLagIn hLagIn hLagUp htIn htIn
      hL.symm hL.symm rfl
      (JainFirst.Unconditional.ContinuationChordEnds.ofStripData_exactOnStripData _ _)
      (JainFirst.Unconditional.ContinuationChordEnds.ofStripData_exactOnStripData _ _)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      u.toContinuation x rfl y rfl incl (cobordismFixedBoundary_fullAmbientInclusion RD).contMDiff
  have hUend : ∀ {L : Set (CobordismFixedBoundaryAmbient (RD → UnitSphere))}
      (_ : L = Lout.support ∨ L = Lin.support)
      {x y : HamiltonianChord (retainedData hQ W p s bCyl) L Ub.support}
      (u : Strip (retainedData hQ W p s bCyl) x y),
      ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap u.map z)) S₀ z‖ ≤ B := by
    intro L hL x y u
    rcases hL with h | h
    · exact hUout h u
    · exact hUin h u
  have hStartCases : Track forward chordStart = Lout.support ∨ Track forward chordStart = Lin.support := by
    rw [hStart]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hFinishCases :
      Track forward chordFinish = Lout.support ∨ Track forward chordFinish = Lin.support := by
    rw [hFinish]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  -- bounded first jets of every K-strip
  have hWbound : ∀ {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (RD → UnitSphere))}
      (w : ContinuationStrip (Kf.family.data c) (Track forward) (fun _ ↦ Ub.support) input output),
      ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) S₀ z‖ ≤ B := by
    intro input output w
    obtain ⟨gout, gin, hout, hin⟩ := exists_endChords hLL w
    cases forward with
    | true =>
      exact exists_continuation_fderiv_bound_zeroH hSymp hH hLagOut hLagIn hLagUp htOut htIn
        (by simpa only [ite_true] using hStart.symm) (by simpa only [ite_true] using hFinish.symm)
        rfl (Kf.family.exact_negative c) (Kf.family.exact_positive c)
        (fun r hr ↦ (Kf.lower_negative_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩)).trans
          (Kf.lower_negative_collar chordStart (Or.inl rfl)).symm)
        (fun _ _ ↦ rfl)
        (fun r hr ↦ (Kf.lower_positive_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩)).trans
          (Kf.lower_positive_collar chordFinish (Or.inl rfl)).symm)
        (fun _ _ ↦ rfl) w gin hin gout hout incl (cobordismFixedBoundary_fullAmbientInclusion RD).contMDiff
    | false =>
      exact exists_continuation_fderiv_bound_zeroH hSymp hH hLagIn hLagOut hLagUp htIn htOut
        (by simpa only [Bool.false_eq_true, ite_false] using hStart.symm)
        (by simpa only [Bool.false_eq_true, ite_false] using hFinish.symm)
        rfl (Kf.family.exact_negative c) (Kf.family.exact_positive c)
        (fun r hr ↦ (Kf.lower_negative_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩)).trans
          (Kf.lower_negative_collar chordStart (Or.inl rfl)).symm)
        (fun _ _ ↦ rfl)
        (fun r hr ↦ (Kf.lower_positive_collar (stripParameter r) (Or.inr ⟨r, hr, rfl⟩)).trans
          (Kf.lower_positive_collar chordFinish (Or.inl rfl)).symm)
        (fun _ _ ↦ rfl) w gin hin gout hout incl (cobordismFixedBoundary_fullAmbientInclusion RD).contMDiff
  refine ⟨fun input x y w u ↦ ?_, fun output x y w u ↦ ?_⟩
  · exact nonempty_negativeMovingFrames WB forward lo hi K₀ hlo hclosed₀ hclosed₁ hLower
      hUpper hSymp.isNondegenerate Kf.family c hH
      (movingNegativeExactCollar G φ edge hR hRef Up hUp WB a (Kf.family.exact_negative c) forward s
        Kf.lower_negative_collar) _ w u (hUend hStartCases u) (hWbound w) hδ
  · exact nonempty_positiveMovingFrames WB forward lo hi K₀ hlo hclosed₀ hclosed₁ hLower
      hUpper hSymp.isNondegenerate Kf.family c hH
      (movingPositiveExactCollar G φ edge hR hRef Up hUp WB a (Kf.family.exact_positive c) forward s
        Kf.lower_positive_collar) _ w u (hUend hFinishCases u) (hWbound w) hδ

end Paper

end JainFirst.Unconditional.ContinuationBreakingFrames
