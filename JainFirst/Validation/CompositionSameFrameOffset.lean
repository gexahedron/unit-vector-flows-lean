module

public import JainFirst.Validation.HomotopyCompositionResidual.PhysicalMemLp
public import JainFirst.Validation.CompositionSelectedInitialRestoration
public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Validation.CompositionSameFrameOffset

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Validation.CompositionWindowFourths
open JainFirst.Validation.HomotopyCompositionResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Pt" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict JainFirst.Floer.openStrip)

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Pt →L[ℝ] F))]
  {form : SmoothTwoForm I M}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

omit [FiniteDimensional ℝ X] in
private theorem vertical_readback_at_zero
    {A : FixedCoefficients incl F}
    {K : ContinuationData form} {δ : ℝ}
    {lower upper : ChordInterval → Set M} {lo hi : ChordInterval → BraneData I M}
    {input output : C(ChordInterval, M)} {centre : C(Sq, M)}
    (S : FramedSectionAt K δ lower upper lo hi input output A centre)
    {z : Pt} (hz : z ∈ JainFirst.Floer.closedStrip) (w : X) :
    vertical A.readout (stripMap S.features z, 0) w =
      mfderiv I 𝓘(ℝ, Amb) incl (stripMap centre z) ((S.tube.frame 0 z).symm w) := by
  classical
  let f := stripMap S.features z
  let t : X → M := fun x ↦ S.tube.tube (z, x)
  have h0 : (0 : X) ∈ ball 0 S.tube.radius := mem_ball_self S.tube.radius_pos
  have ht : ContMDiffOn 𝓘(ℝ, X) I ∞ t (ball 0 S.tube.radius) :=
    S.tube.tube_smooth.comp ((contDiff_const (c := z)).prodMk contDiff_id).contMDiff.contMDiffOn
      (fun _ hx ↦ ⟨hz, hx⟩)
  have htd := ((ht 0 h0).contMDiffAt (isOpen_ball.mem_nhds h0)).mdifferentiableAt (by simp)
  have hi := (incl).contMDiff.mdifferentiableAt (by simp) (x := t 0)
  have hgerm : (fun x : X ↦ A.readout (f, x)) =ᶠ[𝓝 0] incl ∘ t := by
    filter_upwards [isOpen_ball.mem_nhds h0] with x hx
    exact S.readout_tube z hz x (by simpa only [S.tube_radius] using hx)
  have hF₀ := (A.readout_smooth.differentiable (by simp) (f, (0 : X))).hasFDerivAt.comp
    (0 : X) (hasFDerivAt_prodMk_right f (0 : X))
  have hF := hF₀.congr_of_eventuallyEq hgerm.symm
  have hD := mfderiv_comp (0 : X) hi htd
  rw [mfderiv_eq_fderiv] at hD
  have hV : vertical A.readout (f, 0) =
      (mfderiv I 𝓘(ℝ, Amb) incl (t 0)).comp (mfderiv 𝓘(ℝ, X) I t 0) :=
    hF.fderiv.symm.trans hD
  have hval : S.tube.value 0 ⟨z, hz⟩ = (0 : X) := by simp
  have hc : stripMap centre z = t 0 := by
    have h := S.tube.stripMap_eq_tube S.tube.zero_mem_region hz
    rw [S.centre_map, hval] at h
    exact h
  let E (x : X) : X ≃L[ℝ] X :=
    if hx : x ∈ ball 0 S.tube.radius then S.tube.tube_frame z x hx
    else ContinuousLinearEquiv.refl ℝ X
  have hE (x : X) (hx : x ∈ ball 0 S.tube.radius) :
      E x = S.tube.tube_frame z x hx := by simp only [E, dite_eq_left hx]
  have he : (S.tube.frame 0 z : X ≃L[ℝ] X) = S.tube.tube_frame z 0 h0 := by
    calc
      _ = S.tube.tube_frame z (S.tube.value 0 ⟨z, hz⟩)
          (S.tube.value_ball S.tube.zero_mem_region ⟨z, hz⟩) :=
        S.tube.frame_eq_tubeFrame S.tube.zero_mem_region hz
      _ = E (S.tube.value 0 ⟨z, hz⟩) := (hE _ _).symm
      _ = E 0 := congrArg E hval
      _ = _ := hE 0 h0
  calc
    _ = (mfderiv I 𝓘(ℝ, Amb) incl (t 0)) (mfderiv 𝓘(ℝ, X) I t 0 w) :=
      DFunLike.congr_fun hV w
    _ = (mfderiv I 𝓘(ℝ, Amb) incl (t 0)) ((S.tube.tube_frame z 0 h0).symm w) :=
      congrArg (mfderiv I 𝓘(ℝ, Amb) incl (t 0)) (S.tube.tube_frame_symm z 0 h0 w).symm
    _ = (mfderiv I 𝓘(ℝ, Amb) incl (t 0)) ((S.tube.frame 0 z).symm w) :=
      congrArg (fun L : X ≃L[ℝ] X ↦ mfderiv I 𝓘(ℝ, Amb) incl (t 0) (L.symm w)) he.symm
    _ = (mfderiv I 𝓘(ℝ, Amb) incl (stripMap centre z)) ((S.tube.frame 0 z).symm w) := by
      rw [hc]

/-- The ambient estimate on the original physical preglue transfers to
the completed offset in the same framed section. The coefficient of the
transfer depends only on the single fixed coefficient record. -/
theorem exists_sameFrame_offset_le_weightedPhysical (A : FixedCoefficients incl F) :
    ∃ B > (0 : ℝ), ∀ {K : ContinuationData form} {δ : ℝ}
      {lower upper : ChordInterval → Set M} {lo hi : ChordInterval → BraneData I M}
      {input output : C(ChordInterval, M)} {centre : C(Sq, M)}
      (S : FramedSectionAt K δ lower upper lo hi input output A centre)
      (hf : MemLp (weightedPhysical δ (physicalResidual incl K centre)) 4 ν)
      {C κ T : ℝ},
      ‖hf.toLp (weightedPhysical δ (physicalResidual incl K centre))‖ ≤
        C * Real.exp (-(κ * T)) →
      ‖S.sectionMap 0‖ ≤ (B * C) * Real.exp (-(κ * T)) := by
  let V : F → X →L[ℝ] Amb := fun f ↦ vertical A.readout (f, 0)
  have hV : ContinuousOn V A.featureSet :=
    ((contDiff_vertical A.readout A.readout_smooth).continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn
  have hI : ∀ f ∈ A.featureSet, Injective (V f) := A.readout_injective
  obtain ⟨B, hB, hVB⟩ := exists_norm_bounds_of_compact_injective_family A.featureSet_compact V hV hI
  refine ⟨B, hB, ?_⟩
  intro K δ lower upper lo hi input output centre S hf C κ T hAmbient
  have hCompare :
      ‖S.sectionMap 0‖ ≤ B * ‖hf.toLp (weightedPhysical δ (physicalResidual incl K centre))‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [JainFirst.Floer.openStrip_ae, S.sectionMap_zero_ae, hf.coeFn_toLp] with z hz hS hP
    have hzC : z ∈ JainFirst.Floer.closedStrip := Ioo_subset_Icc_self hz
    let f := stripMap S.features z
    let v := continuationNativeResidual K centre z
    have hF : f ∈ A.featureSet := S.features_mem _
    have hPush : V f (S.tube.frame 0 z v) = physicalResidual incl K centre z := by
      change vertical A.readout (f, 0) (S.tube.frame 0 z v) =
        mfderiv I 𝓘(ℝ, Amb) incl (stripMap centre z) v
      rw [vertical_readback_at_zero S hzC, ContinuousLinearEquiv.symm_apply_apply]
    have hW : V f (Real.exp (δ * |z.1|) • S.tube.frame 0 z v) =
        weightedPhysical δ (physicalResidual incl K centre) z := by
      change V f (Real.exp (δ * |z.1|) • S.tube.frame 0 z v) =
        Real.exp (δ * |z.1|) • physicalResidual incl K centre z
      rw [map_smul, hPush]
    calc
      _ = ‖Real.exp (δ * |z.1|) • S.tube.frame 0 z v‖ := congrArg norm hS
      _ ≤ B * ‖V f (Real.exp (δ * |z.1|) • S.tube.frame 0 z v)‖ := (hVB f hF _).2
      _ = _ := by rw [hW, hP]
  exact hCompare.trans ((mul_le_mul_of_nonneg_left hAmbient hB.le).trans_eq (mul_assoc _ _ _).symm)

end JainFirst.Validation.CompositionSameFrameOffset

/--
info: 'JainFirst.Validation.CompositionSameFrameOffset.exists_sameFrame_offset_le_weightedPhysical'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Validation.CompositionSameFrameOffset.exists_sameFrame_offset_le_weightedPhysical

namespace JainFirst.Validation.CompositionSameFrameOffset

section Rate

open JainFirst.Floer JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndJets

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "Sq" => (ChordInterval × ChordInterval)

/-- Compare the two actual rates without changing the strip or the end chord. -/
private theorem endJetsAt_weaken
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {input output : C(ChordInterval, M)} {u : ContinuationStrip K lower upper input output}
    {out : Bool} {g : C(ChordInterval, M)} {μ r : ℝ} (hμ : μ ≤ r)
    (hj : ContinuationEndJetsAt u out g r) : ContinuationEndJetsAt u out g μ := by
  have hExp (s : ℝ) : Real.exp (-r * |s|) ≤ Real.exp (-μ * |s|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hμ) (abs_nonneg s))
  rw [ContinuationEndJetsAt] at hj ⊢
  constructor
  · intro V _ _ _ i hi k
    obtain ⟨C,R,hC,hR,h⟩ := hj.1 i hi k
    exact ⟨C,R,hC,hR,fun s t ht hs ↦
      (h s t ht hs).trans (mul_le_mul_of_nonneg_left (hExp s) hC)⟩
  · intro p K hK hK' hp k
    obtain ⟨C,R,hC,hR,h⟩ := hj.2 p K hK hK' hp k
    refine ⟨C,R,hC,hR,?_⟩
    intro s t ht hs
    obtain ⟨hmem,hdec⟩ := h s t ht hs
    exact ⟨hmem,hdec.trans (mul_le_mul_of_nonneg_left (hExp s) hC)⟩

end Rate

open Matrix
open scoped Matrix.Norms.Operator

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Unconditional.ContinuationEquationContinuity
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Validation.CompositionAugmentedCoefficients
open JainFirst.Validation.CompositionAugmentedWholeJets
open JainFirst.Validation.CompositionRestoredRows
open JainFirst.Validation.CompositionHeldInput
open JainFirst.Validation.HomotopyCompositionResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 14000000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Λ" => HilbertParameters

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "DartR" => RemainingDart edge
local notation "Target" => (CobordismFixedBoundaryAmbient (DartR → UnitSphere))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel DartR))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (DartR → Vec3))
local notation "J" => (Bool ⊕ DartR)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Clock" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R2 × R2)) × (DartR → R2))
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "F" => (Clock × (ℝ × (ℝ × Base)))
local notation "incl" => (cobordismFixedBoundary_fullAmbientInclusion DartR)

local instance compositionOffsetTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance compositionOffsetTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  (forward : Bool)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "Track" => JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a


local notation "RoundTrack" => lowerTrack G edge hRef Up hUp WB a forward
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)
local notation "Jlow" => lowerEmbedding G φ edge P₀ (profile_smooth WB forward 0 chordStart)
local notation "Jup" => upperEmbedding edge hR s
local notation "Jet" => (F × (Point →L[ℝ] F))

local instance compositionOffsetBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance compositionOffsetJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local notation "ChartModel" => BoundaryCoordinates (Module.finrank ℝ (ℝ × (V → Fin 3 → ℝ)))
local notation "Buffer" => (Set.prod (Set.Icc (-2 : ℝ) 2) (Set.Icc (0 : ℝ) 1))


set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 1024 in
/-- Extend the existing initial restoration packet by an estimate on its very same
completed section offset. All original geometrical receipts are retained.
No late chart, weight, or frame is chosen by the estimate. -/
theorem exists_original_selected_restoration_with_sameFrame_offset
    (he : edge ∉ s)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ < 1)
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H
        ((NativeCylindricalAdmissible.bufferedWindow W).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H
        (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2)) δ)
    (Kplus : Family G φ edge hRef Up hUp hR WB s a Datum forward)
    (Kminus : Family G φ edge hRef Up hUp hR WB s a Datum (!forward))
    (bplus bminus : Λ) (c : Λ × Λ)
    (g : HamiltonianChord Datum (Track forward chordFinish) (upperBrane edge hR s).support)
    {uOut : HamiltonianChord Datum (Track forward chordStart) (upperBrane edge hR s).support}
    {uIn : HamiltonianChord Datum (Track (!forward) chordFinish) (upperBrane edge hR s).support}
    (u₁ : ContinuationStrip (Kplus.family.data bplus) (Track forward) (fun _ ↦ (upperBrane edge hR s).support)
      g.val uOut.val)
    (u₂ : ContinuationStrip (Kminus.family.data bminus) (Track (!forward)) (fun _ ↦ (upperBrane edge hR s).support)
      uIn.val g.val) :
    ∃ (ψ : PartialDiffeomorph Model 𝓘(ℝ, ChartModel) Target ChartModel ∞)
      (Q₀ Q₁ : Submodule ℝ ChartModel) (Y : ℝ → C(Square, Target)),
      g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (Track forward chordFinish) Q₀ ∧
      ψ.toOpenPartialHomeomorph.IsImage (upperBrane edge hR s).support Q₁ ∧
      (∀ᶠ T : ℝ in atTop,
        let U := JainFirst.StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
          (stripMap u₁.map) (stripMap u₂.map) T
        EqOn (stripMap (Y T)) U JainFirst.Floer.closedStrip ∧
        (∀ t, Y T (chordStart,t) = uOut.val t ∧ Y T (chordFinish,t) = uIn.val t) ∧
        ∀ v : C(Square, Target), EqOn (stripMap v) U JainFirst.Floer.closedStrip → v = Y T) ∧
      (∀ᶠ T : ℝ in atTop,
        ContMDiffOn 𝓘(ℝ,Point) Model ∞ (stripMap (Y T)) JainFirst.Floer.closedStrip ∧
        EqOn (stripMap (Y T))
          (JainFirst.StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
            (stripMap u₁.map) (stripMap u₂.map) T) Buffer ∧
        ∀ q ∈ Buffer,
          stripMap u₁.map (q + (T, 0)) ∈ ψ.source ∧
          stripMap u₂.map (q - (T, 0)) ∈ ψ.source ∧
          TauCeti.Floer.preglue (fun _ ↦ (0 : ChartModel)) (ψ ∘ stripMap u₁.map)
            (ψ ∘ stripMap u₂.map) T q ∈ ψ.target) ∧
      (∀ᶠ T : ℝ in atTop,
        (∀ z ∈ JainFirst.Floer.closedStrip, z.1 ≤ -1 → stripMap (Y T) z = stripMap u₁.map (z + (T, 0))) ∧
      (∀ z ∈ JainFirst.Floer.closedStrip, 1 ≤ z.1 → stripMap (Y T) z = stripMap u₂.map (z - (T, 0)))) ∧
      ∃ (Tu : ∀ d : J, SphereStripTransport (stripSphereCoordinate (sphereCoordsC u₁.map) d))
        (Tv : ∀ d : J, SphereStripTransport (stripSphereCoordinate (sphereCoordsC u₂.map) d))
        (m : ℝ → C(Square, J → M3)) (BM : ℝ) (KF : Set F) (L : ℝ)
        (AC : FixedCoefficients incl F) (N : CompositionReadoutWitness WB AC)
        (L₀ L₁ : Set Ambient) (T₀ : ℝ),
        (∀ d, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC u₁.map) d)
          (Tu d).matrix) ∧
        (∀ d, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC u₂.map) d)
          (Tv d).matrix) ∧
        0 ≤ BM ∧ IsCompact KF ∧ 0 ≤ L ∧ 0 < AC.radius ∧ AC.radius ≤ N.baseRadius ∧
        (∀ f ∈ AC.featureSet, ActualFrameFeature incl f.2.2.2) ∧
        (∀ f ∈ AC.featureSet,
          fiberDerivative N.baseReadout (f.2.2.2, 0) = f.2.2.2.2.2 ∧
            N.baseReadout (f.2.2.2, 0) = f.2.2.2.2.1) ∧
        AC.featureSet = KF ∧ AC.backgroundSet = KF ×ˢ closedBall (0 : Point →L[ℝ] F) L ∧
        IsCompact L₀ ∧ IsCompact L₁ ∧
        L₀ ⊆ range (incl ∘ Jlow) ∧ L₁ ⊆ range (incl ∘ Jup) ∧
        3 ≤ T₀ ∧ (∀ T : ℝ, T₀ ≤ T →
          RawLaws Tu Tv (sphereCoords (g.val chordStart)) (fun r ↦ sphereCoordsC (Y r)) T (m T) ∧
          (∀ z ∈ JainFirst.Floer.closedStrip, ‖fderivWithin ℝ (stripMap (m T)) JainFirst.Floer.closedStrip z‖ ≤ BM) ∧
          (let base := actualSpliceBase WB forward T (Y T) (sphereCoords (g.val chordStart)) (m T)
           ContDiffOn ℝ ∞ (stripMap base) JainFirst.Floer.closedStrip ∧
           ContDiffOn ℝ ∞ (augmentedFeatureAt forward T base) JainFirst.Floer.closedStrip ∧
           ∀ z ∈ JainFirst.Floer.closedStrip, (augmentedFeatureAt forward T base z,
             fderivWithin ℝ (augmentedFeatureAt forward T base) JainFirst.Floer.closedStrip z) ∈
             KF ×ˢ closedBall (0 : Point →L[ℝ] F) L) ∧
          ∃ S : FramedSectionAt (translatedData Kplus.family Kminus.family bplus bminus T c) δ
            (RoundTrack T) (fun _ ↦ (upperBrane edge hR s).support)
            (fun q ↦ lowerBrane G φ edge P₀ (profile_smooth WB forward T q))
            (fun _ ↦ upperBrane edge hR s) uIn.val uOut.val AC (Y T),
            (∀ z ∈ JainFirst.Floer.closedStrip, stripMap S.features z =
              augmentedFeatureAt forward T (actualSpliceBase WB forward T (Y T) (sphereCoords (g.val chordStart)) (m T)) z) ∧
            (∀ z ∈ JainFirst.Floer.closedStrip, (stripMap S.features z).2.2.1 =
              sectionGaugeClock forward 0 T (stripParameter z.1, chordParameter z.2)) ∧
            (∀ z ∈ JainFirst.Floer.closedStrip, ∀ w ∈ ball (0 : Fibre) AC.radius,
              planarGaugeAmbientMotion WB
                (sectionGaugeClock forward 0 T (stripParameter z.1, chordParameter z.2))
                (N.baseReadout ((stripMap S.features z).2.2.2, w)) =
                  incl (S.tube.tube (z, w))) ∧
            ContMDiffOn 𝓘(ℝ, Point) Model ∞
              (stripMap (sectionGaugePhysicalMap WB forward T 0 (Y T))) JainFirst.Floer.closedStrip ∧
            (∀ q, incl (sectionGaugePhysicalMap WB forward T 0 (Y T) (q,chordStart)) ∈ L₀) ∧
            (∀ q, incl (sectionGaugePhysicalMap WB forward T 0 (Y T) (q,chordFinish)) ∈ L₁) ∧
            (∀ t, Y T (chordStart,t) = uOut.val t ∧ Y T (chordFinish,t) = uIn.val t) ∧
            ∀ z ∈ openStrip, z.1 ∉ Icc (-T) (T+1) →
              continuationNativeResidual (translatedData Kplus.family Kminus.family bplus bminus T c) (Y T) z = 0) ∧
       ∃ C ≥ (0 : ℝ), ∃ κ > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
         ∀ S : FramedSectionAt (translatedData Kplus.family Kminus.family bplus bminus T c) δ
           (RoundTrack T) (fun _ ↦ (upperBrane edge hR s).support)
           (fun q ↦ lowerBrane G φ edge P₀ (profile_smooth WB forward T q))
           (fun _ ↦ upperBrane edge hR s) uIn.val uOut.val AC (Y T),
           ‖S.sectionMap 0‖ ≤ C * Real.exp (-(κ * T)) := by
  obtain ⟨ψ,Q₀,Q₁,Y,hψmem,hψzero,hψ₀,hψ₁,hOriginal,hPre,hExterior,
      Tu,Tv,m,BM,KF,L,AC,N,L₀,L₁,T₀,hTuC,hTvC,hBM,hKF,hL,hRadius,hRadiusN,
      hAct,hRead,hAC,hAJ,hL₀,hL₁,hL₀r,hL₁r,hT₀,hRows⟩ :=
    JainFirst.Private.OriginalCompositionHeldSingleRestoration.exists_original_selected_chart_three_regions_and_single_restoration
      hQ W s p b forward he hδ outgoing incoming Kplus Kminus bplus bminus c g
        (uOut := uOut) (uIn := uIn) u₁ u₂
  have hMid : Track forward chordFinish = Track (!forward) chordStart := by
    rw [Kplus.lower_positive_collar chordFinish (Or.inl rfl),
      Kminus.lower_negative_collar chordStart (Or.inl rfl)]
    cases forward <;> rfl
  let g' : HamiltonianChord Datum (Track (!forward) chordStart) ((upperBrane edge hR s).support) :=
    ⟨g.val, hMid ▸ g.property.1, g.property.2.1, g.property.2.2.1, g.property.2.2.2⟩
  have hFull₁ := selectedContinuation_fullEndJets_of_retainedRates hQ W s p b
    outgoing incoming Kplus bplus (input := g) (output := uOut) u₁
  have hFull₂ := selectedContinuation_fullEndJets_of_retainedRates hQ W s p b
    outgoing incoming Kminus bminus (input := uIn) (output := g') u₂
  obtain ⟨rL,_,hrL,_,_,_,hLjet,_,_⟩ := hFull₁
  obtain ⟨_,rR,_,hrR,_,_,_,hRjet,_⟩ := hFull₂
  let μ := min rL rR
  have hμ : 0 < μ := lt_min hrL hrR
  have hLμ : ContinuationEndJetsAt u₁ false g.val μ :=
    endJetsAt_weaken (min_le_left _ _) hLjet
  have hRμ : ContinuationEndJetsAt u₂ true g.val μ :=
    endJetsAt_weaken (min_le_right _ _) hRjet
  have hω : (NativeCylindricalEdgeFirst.edgeForm DartR).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic DartR)).isNondegenerate
  obtain ⟨C,hC,hκ,hPhysical⟩ :=
    original_composition_weightedPhysical_L4 Kplus.family Kminus.family bplus bminus c
      (retainedData_hamiltonian_zero hQ W s p b) g ψ hψmem hψzero Q₀ Q₁ hψ₀ hψ₁
      u₁ u₂ hμ hLμ hRμ incl hδ hδ₁ Y hPre hExterior hω
  obtain ⟨B,hB,hTransfer⟩ := exists_sameFrame_offset_le_weightedPhysical AC
  refine ⟨ψ,Q₀,Q₁,Y,hψmem,hψzero,hψ₀,hψ₁,hOriginal,hPre,hExterior,
    Tu,Tv,m,BM,KF,L,AC,N,L₀,L₁,T₀,hTuC,hTvC,hBM,hKF,hL,hRadius,hRadiusN,
    hAct,hRead,hAC,hAJ,hL₀,hL₁,hL₀r,hL₁r,hT₀,hRows,
    B * C,mul_nonneg hB.le hC,min μ (1-δ),hκ,?_⟩
  filter_upwards [hPhysical] with T hT
  obtain ⟨hf,hNorm⟩ := hT
  intro S
  exact hTransfer S hf hNorm

end JainFirst.Validation.CompositionSameFrameOffset

/-- info: 'JainFirst.Validation.CompositionSameFrameOffset.exists_original_selected_restoration_with_sameFrame_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Validation.CompositionSameFrameOffset.exists_original_selected_restoration_with_sameFrame_offset
