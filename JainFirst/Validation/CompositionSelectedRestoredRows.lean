module

public import JainFirst.Validation.CompositionRestoredRows
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected
import Mathlib.Tactic.Linarith

/-!
Specialize the same-carrier restored section to the actual selected
edge-first lower and upper embeddings, beyond merely equal supports.
No arbitrary fixed rail, post-hoc choice of the radius, or new pair.
-/

/-!
PRIVATE RETENTION CANDIDATE, UNCOMPILED; one exact guard UNRUN.
The imported CompositionRestoredRows must be the exact alternative natural-v4
e40066d6... if the retained N is to carry its hZero fields.
The proof through the original AC/N construction is unchanged. The existing
L0/L1, hOriginal and feature identity are returned rather than erased.
V3 explicitly returns N.base_actual and N.zero, enforcing the enriched V4
predecessor rather than silently accepting an erased V3 witness.
Use ONCE at the original creation seam, not to reconstruct a previously
erased, independently selected holder. There is no new feature production.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Private.OriginalCompositionSelectedAdmissionRetention

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt)
open JainFirst.Validation.CompositionAugmentedCoefficients
open JainFirst.Validation.CompositionAugmentedWholeJets
open JainFirst.Validation.CompositionRestoredRows

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 11000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)] {a : Dart E → Vec3}

local notation "Pt" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "Clock" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "Λ" => HilbertParameters
local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "D" => RemainingDart edge
local notation "Target" => (CobordismFixedBoundaryAmbient (D → UnitSphere))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R2 × R2)) × (D → R2))
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "Feature" => (ℝ × (ℝ × Base))
local notation "F" => (Clock × Feature)
local notation "Jet" => (F × (Pt →L[ℝ] F))
local notation "incl" => (cobordismFixedBoundary_fullAmbientInclusion D)

local instance compositionSelectedTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance compositionSelectedTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance compositionSelectedBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance compositionSelectedJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Pt →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable (W : NativeCylindricalTestWindow hR) (s : Finset E) (forward : Bool)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)
local notation "K₀" => compactSupport edge (originalMovedLower G hRef Up hUp a)
local notation "Jlow" => lowerEmbedding G φ edge P₀ (profile_smooth WB forward 0 chordStart)
local notation "Jup" => upperEmbedding edge hR s
local notation "LowTrack" => lowerTrack G edge hRef Up hUp WB a forward

variable {form : SmoothTwoForm (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel (RemainingDart edge))) (CobordismFixedBoundaryAmbient ((RemainingDart edge) → UnitSphere))} {A₀ : StripData form} {O K : Set (CobordismFixedBoundaryAmbient ((RemainingDart edge) → UnitSphere))}
  (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A₀) A₀ A₀ O K)
  (bplus bminus : Λ) (c : Λ × Λ)

/-- The original prescribed round-trip interpolation has a completed
whole-strip restored section at one before-neck radius, once supplied the
actual augmented compact jet and native residual vanishing off its support.
The output uses the literal native lower and upper brane data, not image
supports alone. -/
theorem exists_selectedComposition_actualBranes_framedSections_retaining_admission_receipts
    (hω : form.IsNondegenerate)
    (P : ℝ → C(Sq, Target)) (pstar : Bool ⊕ D → UnitSphere)
    (m : ℝ → C(Sq, Bool ⊕ D → M3))
    (input output : C(ChordInterval, Target)) {δ : ℝ} (hδ : 0 ≤ δ)
    (KP : Set Target) (hKP : IsCompact KP)
    {KF : Set F} (hKF : IsCompact KF) (hKact : ∀ f ∈ KF, ActualFrameFeature incl f.2.2.2)
    {B : ℝ} (hB : 0 ≤ B)
    (hJet : ∀ᶠ T : ℝ in atTop,
      let base := actualSpliceBase WB forward T (P T) pstar (m T)
      ContDiffOn ℝ ∞ (stripMap base) JainFirst.Floer.closedStrip ∧
      ContDiffOn ℝ ∞ (augmentedFeatureAt forward T base) JainFirst.Floer.closedStrip ∧
      ∀ z ∈ JainFirst.Floer.closedStrip, (augmentedFeatureAt forward T base z,
        fderivWithin ℝ (augmentedFeatureAt forward T base) JainFirst.Floer.closedStrip z) ∈
        KF ×ˢ closedBall (0 : Pt →L[ℝ] F) B)
    (hPre : ∀ᶠ T : ℝ in atTop,
      ContMDiffOn 𝓘(ℝ, Pt) Model ∞ (stripMap (P T)) JainFirst.Floer.closedStrip ∧
      (∀ q, P T q ∈ KP) ∧
      (∀ q, P T (q, chordStart) ∈ LowTrack T q) ∧
      (∀ q, P T (q, chordFinish) ∈ (upperBrane edge hR s).support) ∧
      (∀ t, P T (chordStart,t) = output t ∧ P T (chordFinish,t) = input t) ∧
      ∀ z ∈ openStrip, z.1 ∉ Icc (-T) (T+1) →
        continuationNativeResidual (translatedData Kplus Kminus bplus bminus T c) (P T) z = 0) :
    ∃ (AC : FixedCoefficients incl F) (N : CompositionReadoutWitness WB AC)
      (L₀ L₁ : Set Ambient),
      (∀ f ∈ AC.featureSet, ActualFrameFeature incl f.2.2.2) ∧
      (∀ f ∈ AC.featureSet,
        fiberDerivative N.baseReadout (f.2.2.2, 0) = f.2.2.2.2.2 ∧
          N.baseReadout (f.2.2.2, 0) = f.2.2.2.2.1) ∧
      AC.featureSet = KF ∧ AC.backgroundSet = KF ×ˢ closedBall (0 : Pt →L[ℝ] F) B ∧
      IsCompact L₀ ∧ IsCompact L₁ ∧
      L₀ ⊆ range (incl ∘ Jlow) ∧ L₁ ⊆ range (incl ∘ Jup) ∧
      ∀ᶠ T : ℝ in atTop,
        ∃ S : FramedSectionAt (translatedData Kplus Kminus bplus bminus T c) δ
          (LowTrack T) (fun _ ↦ (upperBrane edge hR s).support)
          (fun q ↦ lowerBrane G φ edge P₀ (profile_smooth WB forward T q))
          (fun _ ↦ upperBrane edge hR s) input output AC (P T),
          (∀ z ∈ JainFirst.Floer.closedStrip, stripMap S.features z =
            augmentedFeatureAt forward T (actualSpliceBase WB forward T (P T) pstar (m T)) z) ∧
          (∀ z ∈ JainFirst.Floer.closedStrip, (stripMap S.features z).2.2.1 =
            sectionGaugeClock forward 0 T (stripParameter z.1, chordParameter z.2)) ∧
          (∀ z ∈ JainFirst.Floer.closedStrip, ∀ w ∈ ball (0 : Fibre) AC.radius,
            planarGaugeAmbientMotion WB
              (sectionGaugeClock forward 0 T (stripParameter z.1, chordParameter z.2))
              (N.baseReadout ((stripMap S.features z).2.2.2, w)) =
                incl (S.tube.tube (z, w))) ∧
          ContMDiffOn 𝓘(ℝ, Pt) Model ∞
            (stripMap (sectionGaugePhysicalMap WB forward T 0 (P T))) JainFirst.Floer.closedStrip ∧
          (∀ q, incl (sectionGaugePhysicalMap WB forward T 0 (P T) (q,chordStart)) ∈ L₀) ∧
          (∀ q, incl (sectionGaugePhysicalMap WB forward T 0 (P T) (q,chordFinish)) ∈ L₁) ∧
          (∀ t, P T (chordStart,t) = output t ∧ P T (chordFinish,t) = input t) ∧
          ∀ z ∈ openStrip, z.1 ∉ Icc (-T) (T+1) →
            continuationNativeResidual (translatedData Kplus Kminus bplus bminus T c) (P T) z = 0 := by
  let v : ℝ → C(Sq, Target) := fun T ↦ sectionGaugePhysicalMap WB forward T 0 (P T)
  let Kv : Set Target := (fun x : ℝ × Target ↦ planarGaugeMotion WB x.1 x.2) ''
    (Icc (-1 : ℝ) 1 ×ˢ KP)
  have hKv : IsCompact Kv :=
    (isCompact_Icc.prod hKP).image (contMDiff_planarGaugeMotion WB).continuous
  have hj₀ (q : ChordInterval) : range Jlow = cobordismFixedBoundaryLower (profile WB forward 0 q) K₀ := by
    rw [lowerEmbedding_range]
    have hp : profile WB forward 0 chordStart = profile WB forward 0 q := by
      simp only [profile, compactClock_zero]
    rw [hp, originalMovedLower]
  have hj₁ : range Jup = (upperBrane edge hR s).support := rfl
  have hTrack (T : ℝ) (q : ChordInterval) :
      (lowerBrane G φ edge P₀ (profile_smooth WB forward T q)).support = LowTrack T q := by
    change range (lowerEmbedding G φ edge P₀ (profile_smooth WB forward T q)) = _
    rw [lowerEmbedding_range]
    rw [lowerTrack, originalMovedLower]
  have hJ₀ : IsProperMap Jlow :=
    lowerEmbedding_isProperMap G φ edge P₀ (profile_smooth WB forward 0 chordStart)
  have hJ₁ : IsProperMap Jup := upperEmbedding_isProperMap edge hR s
  let L₀ : Set Ambient := incl '' (Kv ∩ range Jlow)
  let L₁ : Set Ambient := incl '' (Kv ∩ range Jup)
  have hL₀ : IsCompact L₀ := (hKv.inter_right hJ₀.isClosed_range).image (incl).contMDiff.continuous
  have hL₁ : IsCompact L₁ := (hKv.inter_right hJ₁.isClosed_range).image (incl).contMDiff.continuous
  have hL₀r : L₀ ⊆ range (incl ∘ Jlow) := by
    rintro _ ⟨y, ⟨_,x,rfl⟩, rfl⟩
    exact ⟨x,rfl⟩
  have hL₁r : L₁ ⊆ range (incl ∘ Jup) := by
    rintro _ ⟨y, ⟨_,x,rfl⟩, rfl⟩
    exact ⟨x,rfl⟩
  have hOriginal : ∀ᶠ T : ℝ in atTop,
      ContMDiffOn 𝓘(ℝ, Pt) Model ∞ (stripMap (v T)) JainFirst.Floer.closedStrip ∧
      (∀ q, incl (v T (q,chordStart)) ∈ L₀) ∧ (∀ q, incl (v T (q,chordFinish)) ∈ L₁) ∧
      (∀ t, P T (chordStart,t) = output t ∧ P T (chordFinish,t) = input t) ∧
      ∀ z ∈ openStrip, z.1 ∉ Icc (-T) (T+1) →
        continuationNativeResidual (translatedData Kplus Kminus bplus bminus T c) (P T) z = 0 := by
    filter_upwards [hPre, eventually_ge_atTop (0 : ℝ)] with T h hT
    obtain ⟨hP, hPos, hLo, hHi, hEnds, hRes⟩ := h
    have hs (q : Sq) : sectionGaugeClock forward T 0 q ∈ Icc (-1 : ℝ) 1 := by
      have h₀ := compactClock_mem_Icc forward (T := 0) le_rfl q.1
      have h₁ := compactClock_mem_Icc forward hT q.1
      have ht₀ : 0 ≤ 1 - (q.2 : ℝ) := sub_nonneg.mpr q.2.property.2
      have ht₁ : 1 - (q.2 : ℝ) ≤ 1 := by linarith [q.2.property.1]
      have hc : |compactClock forward 0 q.1 - compactClock forward T q.1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [h₀.1, h₁.2], by linarith [h₀.2, h₁.1]⟩
      apply abs_le.mp
      rw [sectionGaugeClock, abs_mul, abs_of_nonneg ht₀]
      exact (mul_le_mul ht₁ hc (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hPos' (q : Sq) : v T q ∈ Kv :=
      ⟨(sectionGaugeClock forward T 0 q, P T q), ⟨hs q, hPos q⟩, rfl⟩
    have hSmooth : ContMDiffOn 𝓘(ℝ, Pt) Model ∞ (stripMap (v T)) JainFirst.Floer.closedStrip := by
      let arg0 : Pt → ℝ × Pt := fun z ↦ (0, z)
      have hArgC : ContDiff ℝ ∞ arg0 :=
        (show ContDiff ℝ ∞ (fun _ : Pt ↦ (0 : ℝ)) from contDiff_const).prodMk
          (show ContDiff ℝ ∞ (id : Pt → Pt) from contDiff_id)
      have hArg : ContMDiffOn 𝓘(ℝ, Pt) 𝓘(ℝ, ℝ × Pt) ∞ arg0 JainFirst.Floer.closedStrip :=
        hArgC.contMDiff.contMDiffOn
      have hMaps : Set.MapsTo arg0 JainFirst.Floer.closedStrip
          ((univ : Set ℝ) ×ˢ JainFirst.Floer.closedStrip) := fun _ hz ↦ ⟨mem_univ _, hz⟩
      let jointMap : ℝ × Pt → Target := fun p ↦
        stripMap (sectionGaugePhysicalMap WB forward T p.1 (P T)) p.2
      have hJoint : ContMDiffOn 𝓘(ℝ, ℝ × Pt) Model ∞ jointMap
          ((univ : Set ℝ) ×ˢ JainFirst.Floer.closedStrip) :=
        sectionGaugePhysicalMap_jointSmooth WB forward T (P T) hP
      have hSlice := hJoint.comp hArg hMaps
      change ContMDiffOn 𝓘(ℝ, Pt) Model ∞ (jointMap ∘ arg0) JainFirst.Floer.closedStrip
      exact hSlice
    refine ⟨hSmooth, fun q ↦ ⟨_, ⟨hPos' _, ?_⟩, rfl⟩,
      fun q ↦ ⟨_, ⟨hPos' _, ?_⟩, rfl⟩, hEnds, hRes⟩
    · rw [hj₀ q]
      exact (sectionGaugePhysicalMap_lower_iff WB forward T 0 (P T) q K₀).2 (hLo q)
    · rw [hj₁]
      change sectionGaugePhysicalMap WB forward T 0 (P T) (q,chordFinish) ∈ _
      rw [sectionGaugePhysicalMap_upper WB forward T 0 (P T) q]
      exact hHi q
  obtain ⟨T₁, _, h₀, h₁, _⟩ := hOriginal.exists
  obtain ⟨x₀, _⟩ := hL₀r (h₀ chordStart)
  obtain ⟨x₁, _⟩ := hL₁r (h₁ chordStart)
  let _ : Nonempty _ := ⟨x₀⟩
  let _ : Nonempty _ := ⟨x₁⟩
  obtain ⟨AC, hNat, hAC, hAJ, hall⟩ :=
    exists_originalComposition_sameCarrier_framedSections WB forward Kplus Kminus bplus bminus c
      hω Jlow Jup L₀ L₁ hL₀ hL₁ hL₀r hL₁r P pstar m input output hδ hKF hKact hB hJet hOriginal
  obtain ⟨N⟩ := hNat
  refine ⟨AC, N, L₀, L₁, N.base_actual, N.zero, hAC, hAJ, hL₀, hL₁, hL₀r, hL₁r, ?_⟩
  filter_upwards [hall, hOriginal] with T ht hOrig
  have hLower :
      gaugeBraneAt WB forward Jlow T chordStart =
        fun q ↦ lowerBrane G φ edge P₀ (profile_smooth WB forward T q) := by
    funext q
    exact JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.retainedReferenceLowerGauge_eq_actualLower
      (G := G) (φ := φ) (edge := edge) (a := a) W forward T q
  have hUpper :
      gaugeBraneAt WB forward Jup T chordFinish = fun _ ↦ upperBrane edge hR s := by
    funext q
    exact JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.retainedReferenceUpperGauge_eq_actualUpper
      (edge := edge) W s forward T q
  have hNative : ∃ S : FramedSectionAt (translatedData Kplus Kminus bplus bminus T c) δ
      (LowTrack T) (fun _ ↦ (upperBrane edge hR s).support)
      (fun q ↦ lowerBrane G φ edge P₀ (profile_smooth WB forward T q))
      (fun _ ↦ upperBrane edge hR s) input output AC (P T),
      ∀ z ∈ JainFirst.Floer.closedStrip, stripMap S.features z =
        augmentedFeatureAt forward T (actualSpliceBase WB forward T (P T) pstar (m T)) z := by
    have hSupport : (fun q ↦ (lowerBrane G φ edge P₀ (profile_smooth WB forward T q)).support) =
        LowTrack T := funext (hTrack T)
    rw [← hSupport]
    rw [hLower, hUpper] at ht
    exact ht
  obtain ⟨S, hFeatures⟩ := hNative
  have hClock : ∀ z ∈ JainFirst.Floer.closedStrip, (stripMap S.features z).2.2.1 =
      sectionGaugeClock forward 0 T (stripParameter z.1, chordParameter z.2) := by
    intro z hz
    rw [hFeatures z hz]
    rfl
  refine ⟨S, hFeatures, hClock, ?_, ?_⟩
  · intro z hz w hw
    have hr := S.readout_tube z hz w hw
    rw [N.readout_eq] at hr
    change planarGaugeAmbientMotion WB (stripMap S.features z).2.2.1
      (N.baseReadout ((stripMap S.features z).2.2.2, w)) =
        incl (S.tube.tube (z, w)) at hr
    rw [hClock z hz] at hr
    exact hr
  · simpa only [v] using hOrig

end JainFirst.Private.OriginalCompositionSelectedAdmissionRetention

/-- info: 'JainFirst.Private.OriginalCompositionSelectedAdmissionRetention.exists_selectedComposition_actualBranes_framedSections_retaining_admission_receipts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalCompositionSelectedAdmissionRetention.exists_selectedComposition_actualBranes_framedSections_retaining_admission_receipts
