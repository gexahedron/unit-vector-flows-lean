module

public import JainFirst.Validation.CompositionCommonCoefficients
public import JainFirst.Validation.CompositionAugmentedWholeJets
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Pairwise.NativeSelectedContinuationSectionRetainTube
public import JainFirst.Pairwise.NativeSelectedContinuationSectionTangents

/-!
PRIVATE ALTERNATIVE V4, NOT TO BE LOADED BESIDE NATURAL-V3.
The only proof-relevant edits are two retained fields and the original
constructor tuple supplying them. SAME r0, ro, A, hKact and hZero; no new
existential choice. This is not a way to enrich an arbitrary witness after
V3 erased hZero, and no equality to an independently extracted V3 choice
is asserted. Original owner file untouched. UNCOMPILED, guards UNRUN.
-/

/-!
Same-physical-family completion for the original round trip. The compact
tube and the coefficient radius are chosen before the neck from the same
projected actual feature carrier. No corrected solution or inverse is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Validation.CompositionRestoredRows

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.NativeInterface.V2 JainFirst.Unconditional.ContinuationData
open JainFirst.Native.BlockG2 (lengthShift lengthShift_stripParameter continuous_lengthShift)
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationEquationContinuity
  (exists_uniformCompactNativeTube_natural FullFibreReadoutNatural)
open JainFirst.Validation.CompositionBoundedHamiltonian
open JainFirst.Validation.CompositionFixedPrincipal
open JainFirst.Validation.CompositionAugmentedCoefficients
open JainFirst.Validation.CompositionAugmentedWholeJets
open JainFirst.Validation.CompositionCommonCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 11000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Pt" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "Clock" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "Λ" => HilbertParameters
local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R2 × R2)) × (D → R2))
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "Feature" => (ℝ × (ℝ × Base))
local notation "F" => (Clock × Feature)
local notation "Jet" => (F × (Pt →L[ℝ] F))
local notation "Matrices" => (Bool ⊕ D → M3)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

local instance compositionRestoredBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance compositionRestoredJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Pt →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

/-- The pre-neck readout actually chosen by the compact-tube constructor.
Keep its original whole-displacement law, rather than just the first
vertical jet at zero. The same bounded scalar shear pushes this readout. -/
structure CompositionReadoutWitness {R : ℝ} {hR : 0 < R}
    (W : NativeCylindricalTestWindow hR) (A : FixedCoefficients incl F) where
  baseRadius : ℝ
  baseRadius_pos : 0 < baseRadius
  radius_le : A.radius ≤ baseRadius
  baseReadout : Base × Fibre → Ambient
  smooth : ContDiff ℝ ∞ baseReadout
  natural : FullFibreReadoutNatural baseReadout
  readout_eq : A.readout = augmentedReadout W baseReadout
  /-- The original projected actual frame, retained on the SAME carrier. -/
  base_actual : ∀ f ∈ A.featureSet, ActualFrameFeature incl f.2.2.2
  /-- The SAME ro's original public constructor hZero, not reconstructed
  from injectivity or naturality after the witness has been projected. -/
  zero : ∀ f ∈ A.featureSet,
    fiberDerivative baseReadout (f.2.2.2, 0) = f.2.2.2.2.2 ∧
      baseReadout (f.2.2.2, 0) = f.2.2.2.2.1

/-- Exact ambient readout covariance throughout the fibre. The shear
clock is held; no term from a change of the original source time is lost.
For the row's actual tube, apply its readout_tube identity on A.radius. -/
theorem CompositionReadoutWitness.wholeFibre_eq
    {R : ℝ} {hR : 0 < R} {W : NativeCylindricalTestWindow hR}
    {A : FixedCoefficients incl F} (N : CompositionReadoutWitness W A)
    (f g : F) (v w : Fibre)
    (hσ : f.2.2.1 = g.2.2.1)
    (ht : f.2.2.2.1 = g.2.2.2.1)
    (hpt : f.2.2.2.2.1 = g.2.2.2.2.1)
    (hdisp : f.2.2.2.2.2 v = g.2.2.2.2.2 w) :
    A.readout (f,v) = A.readout (g,w) := by
  rw [N.readout_eq]
  change JainFirst.Pairwise.NativeCylindricalSelectedComparison.planarGaugeAmbientMotion W f.2.2.1 (N.baseReadout (f.2.2.2,v)) =
    JainFirst.Pairwise.NativeCylindricalSelectedComparison.planarGaugeAmbientMotion W g.2.2.1 (N.baseReadout (g.2.2.2,w))
  rw [hσ, N.natural f.2.2.2 g.2.2.2 v w ht hpt hdisp]

private theorem denseRange_stripParameter_composition : DenseRange stripParameter := by
  have hc : IsPreconnected (closure (range stripParameter)) :=
    (isPreconnected_range continuous_stripParameter).closure
  have h₀ : chordStart ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atBot
      (Eventually.of_forall fun s ↦ mem_range_self s)
  have h₁ : chordFinish ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atTop
      (Eventually.of_forall fun s ↦ mem_range_self s)
  intro r
  exact hc.Icc_subset h₀ h₁ ⟨r.property.1, r.property.2⟩

/-- Compactify the two clocks by their actual constant tails. The
membership statement is global on the compactified square. -/
private theorem exists_compactified_augmentedFeature (forward : Bool) (T : ℝ)
    (base : C(Sq, Base)) {KF : Set F} (hKF : IsClosed KF)
    (hMem : ∀ z ∈ JainFirst.Floer.closedStrip, augmentedFeatureAt forward T base z ∈ KF) :
    ∃ χ : C(Sq, F), (∀ z ∈ JainFirst.Floer.closedStrip, stripMap χ z = augmentedFeatureAt forward T base z) ∧
      (∀ q, (χ q).2.2.2 = base q) ∧ ∀ q, χ q ∈ KF := by
  obtain ⟨ℓ, hℓ, _, _⟩ := exists_continuationBoundedLength_compactification (R := 2) (by norm_num)
  let τ : C(Sq, ℝ) := ⟨fun q ↦ (q.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
  let σ : C(Sq, ℝ) := ⟨sectionGaugeClock forward 0 T, continuous_sectionGaugeClock forward 0 T⟩
  let L (a : ℝ) : C(Sq, ℝ) := ⟨fun q ↦ ℓ (lengthShift a q.1),
    ℓ.continuous.comp ((continuous_lengthShift.comp (continuous_const.prodMk continuous_fst)))⟩
  let α : C(Sq, ℝ) := ⟨fun _ ↦ JainFirst.Pairwise.NativeRelativeContinuation.relativeScale T, continuous_const⟩
  let χ : C(Sq, F) := (((L T).prodMk (L (-T))).prodMk (α.prodMk τ)).prodMk
    (τ.prodMk (σ.prodMk base))
  have he (z : Pt) (hz : z ∈ JainFirst.Floer.closedStrip) :
      stripMap χ z = augmentedFeatureAt forward T base z := by
    let q : Sq := (stripParameter z.1, chordParameter z.2)
    have ht : (q.2 : ℝ) = z.2 := congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
    change (((ℓ (lengthShift T q.1), ℓ (lengthShift (-T) q.1)), (JainFirst.Pairwise.NativeRelativeContinuation.relativeScale T, (q.2 : ℝ))),
      ((q.2 : ℝ), (sectionGaugeClock forward 0 T q, base q))) =
      (((continuationBoundedLength 2 (z.1+T), continuationBoundedLength 2 (z.1-T)),
        (JainFirst.Pairwise.NativeRelativeContinuation.relativeScale T, z.2)), (z.2, (sectionGaugeClock forward 0 T q, base q)))
    rw [ht]
    simp only [q, lengthShift_stripParameter, hℓ, sub_eq_add_neg]
  refine ⟨χ, he, (fun _ ↦ rfl), fun q ↦ ?_⟩
  have hC : IsClosed ((fun t : ChordInterval ↦ χ (t,q.2)) ⁻¹' KF) :=
    hKF.preimage (χ.continuous.comp (continuous_id.prodMk continuous_const))
  have hS : range stripParameter ⊆ ((fun t : ChordInterval ↦ χ (t,q.2)) ⁻¹' KF) := by
    rintro _ ⟨s, rfl⟩
    have hz : (s, (q.2 : ℝ)) ∈ JainFirst.Floer.closedStrip := q.2.property
    have hh := hMem _ hz
    rw [← he _ hz] at hh
    have hq : chordParameter (q.2 : ℝ) = q.2 := projIcc_val zero_le_one q.2
    change χ (stripParameter s, chordParameter (q.2 : ℝ)) ∈ KF at hh
    rw [hq] at hh
    change χ (stripParameter s, q.2) ∈ KF
    exact hh
  exact (closure_minimal hS hC) (denseRange_stripParameter_composition q.1)

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The brane with the actual embedding and carrier, not just its support. -/
def gaugeBraneAt {B H N : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [TopologicalSpace H]
    {I : ModelWithCorners ℝ B H} [I.Boundaryless] [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N]
    (j : SmoothEmbedding I Model ∞ N Target) (T : ℝ) (t q : ChordInterval) :
    BraneData Model Target :=
  (cobordismFixedBoundary_embeddingBrane j).continuationGaugeImage
    ((relativeContinuationTubeGauge W forward 0 T).action (q,t))

private theorem sectionGaugeMotion_mem_gaugeBraneAt {B H N : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [TopologicalSpace H]
    {I : ModelWithCorners ℝ B H} [I.Boundaryless] [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N]
    (j : SmoothEmbedding I Model ∞ N Target) (T : ℝ) (q t : ChordInterval)
    {x : Target} (hx : x ∈ range j) :
    sectionGaugeMotion W forward 0 T (q,t) x ∈ (gaugeBraneAt W forward j T t q).support := by
  rcases hx with ⟨y, rfl⟩
  exact ⟨y, rfl⟩

variable {form : SmoothTwoForm (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))} {A₀ : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A₀) A₀ A₀ O K)
  (bplus bminus : Λ) (c : Λ × Λ)

set_option synthInstance.maxSize 1024 in
/-- A single same-carrier common readout and radius for the given original
physical preglue, its original two fixed embeddings and exact gauge images.
The bounded background is the true whole compactified feature jet. Its
offset is built from original compact support of the native residual,
without using an offset bound or assuming a completed section. -/
theorem exists_originalComposition_sameCarrier_framedSections
    (hω : form.IsNondegenerate)
    (j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target)
    [Nonempty N₀] [Nonempty N₁]
    (L₀ L₁ : Set Ambient) (hL₀ : IsCompact L₀) (hL₁ : IsCompact L₁)
    (hL₀r : L₀ ⊆ range (incl ∘ j₀)) (hL₁r : L₁ ⊆ range (incl ∘ j₁))
    (P : ℝ → C(Sq, Target)) (pstar : Bool ⊕ D → UnitSphere) (m : ℝ → C(Sq, Matrices))
    (input output : C(ChordInterval, Target)) {δ : ℝ} (hδ : 0 ≤ δ)
    {KF : Set F} (hKF : IsCompact KF) (hKact : ∀ f ∈ KF, ActualFrameFeature incl f.2.2.2)
    {B : ℝ} (hB : 0 ≤ B)
    (hJet : ∀ᶠ T : ℝ in atTop,
      let base := actualSpliceBase W forward T (P T) pstar (m T)
      ContDiffOn ℝ ∞ (stripMap base) JainFirst.Floer.closedStrip ∧
      ContDiffOn ℝ ∞ (augmentedFeatureAt forward T base) JainFirst.Floer.closedStrip ∧
      ∀ z ∈ JainFirst.Floer.closedStrip, (augmentedFeatureAt forward T base z,
        fderivWithin ℝ (augmentedFeatureAt forward T base) JainFirst.Floer.closedStrip z) ∈
        KF ×ˢ closedBall (0 : Pt →L[ℝ] F) B)
    (hOriginal : ∀ᶠ T : ℝ in atTop,
      let v := sectionGaugePhysicalMap W forward T 0 (P T)
      ContMDiffOn 𝓘(ℝ, Pt) Model ∞ (stripMap v) JainFirst.Floer.closedStrip ∧
      (∀ q, incl (v (q, chordStart)) ∈ L₀) ∧
      (∀ q, incl (v (q, chordFinish)) ∈ L₁) ∧
      (∀ t, P T (chordStart,t) = output t ∧ P T (chordFinish,t) = input t) ∧
      ∀ z ∈ openStrip, z.1 ∉ Icc (-T) (T+1) →
        continuationNativeResidual (translatedData Kplus Kminus bplus bminus T c) (P T) z = 0) :
    ∃ A : FixedCoefficients incl F, Nonempty (CompositionReadoutWitness W A) ∧
      A.featureSet = KF ∧ A.backgroundSet = KF ×ˢ closedBall (0 : Pt →L[ℝ] F) B ∧
      ∀ᶠ T : ℝ in atTop,
        let lo := gaugeBraneAt W forward j₀ T chordStart
        let hi := gaugeBraneAt W forward j₁ T chordFinish
        ∃ S : FramedSectionAt (translatedData Kplus Kminus bplus bminus T c) δ
          (fun q ↦ (lo q).support) (fun q ↦ (hi q).support) lo hi input output A (P T),
          ∀ z ∈ JainFirst.Floer.closedStrip, stripMap S.features z =
            augmentedFeatureAt forward T (actualSpliceBase W forward T (P T) pstar (m T)) z := by
  let pr : F → Base := fun f ↦ f.2.2.2
  let Kbase := pr '' KF
  have hBaseC : IsCompact Kbase := hKF.image continuous_snd.snd.snd
  have hBaseAct (b : Base) (hb : b ∈ Kbase) : ActualFrameFeature incl b := by
    obtain ⟨f, hf, rfl⟩ := hb
    exact hKact f hf
  obtain ⟨Λ₀, hΛ₀⟩ := hBaseC.exists_bound_of_continuousOn
    (f := fun b : Base ↦ b.2.2) continuous_snd.snd.continuousOn
  let _ : Nonempty Target := ⟨P 0 (chordStart, chordStart)⟩
  obtain ⟨r₀, ro, hr₀, hro, hNat, hZero, hTube⟩ :=
    exists_uniformCompactNativeTube_natural incl j₀ j₁ hBaseC hBaseAct hΛ₀ hL₀ hL₀r hL₁ hL₁r
  obtain ⟨A, hRad, hAF, hAJ, hAR, hAG, hAZ⟩ :=
    exists_fixedCompositionCoefficients_sameCarrier W Kplus Kminus bplus bminus c
      hω hKF hB hKact ro hro (fun f hf ↦ hZero _ ⟨f, hf, rfl⟩) hr₀
  refine ⟨A, ⟨⟨r₀, hr₀, hRad, ro, hro, hNat, hAR,
    (fun f hf ↦ hKact f (by simpa only [hAF] using hf)),
    (fun f hf ↦ hZero _ ⟨f, by simpa only [hAF] using hf, rfl⟩)⟩⟩, hAF, hAJ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hJet, hOriginal] with T hT hj ho
  let v := sectionGaugePhysicalMap W forward T 0 (P T)
  let base := actualSpliceBase W forward T (P T) pstar (m T)
  obtain ⟨hBaseS, hAug, hPair⟩ := hj
  obtain ⟨hV, hAt₀, hAt₁, hEndsP, hres⟩ := ho
  obtain ⟨χ, hχ, hχBase, hχK⟩ := exists_compactified_augmentedFeature forward T base hKF.isClosed
    (fun z hz ↦ (hPair z hz).1)
  have hχS : ContDiffOn ℝ ∞ (stripMap χ) JainFirst.Floer.closedStrip :=
    hAug.congr fun z hz ↦ hχ z hz
  have hχB (z : Pt) (hz : z ∈ JainFirst.Floer.closedStrip) : ‖fderivWithin ℝ (stripMap χ) JainFirst.Floer.closedStrip z‖ ≤ B := by
    rw [fderivWithin_congr' hχ hz]
    have hDist : dist (fderivWithin ℝ (augmentedFeatureAt forward T base)
        JainFirst.Floer.closedStrip z) (0 : Pt →L[ℝ] F) ≤ B :=
      Metric.mem_closedBall.mp (hPair z hz).2
    rw [dist_zero_right
      (fderivWithin ℝ (augmentedFeatureAt forward T base) JainFirst.Floer.closedStrip z)] at hDist
    exact hDist
  have hBaseK (q : Sq) : base q ∈ Kbase := ⟨χ q, hχK q, hχBase q⟩
  let M : C(Sq, Fibre →L[ℝ] Ambient) := ⟨fun q ↦ movingAssemble pstar (m T q),
    (contDiff_movingAssemble pstar).continuous.comp (m T).continuous⟩
  have hM : ContDiffOn ℝ ∞ (stripMap M) JainFirst.Floer.closedStrip :=
    contDiff_snd.snd.comp_contDiffOn hBaseS
  have hFrame (q : Sq) : ∃ e : Fibre ≃L[ℝ] TangentSpace Model (v q), ∀ w,
      M q w = mfderiv Model 𝓘(ℝ, Ambient) incl (v q) (e w) := by
    obtain ⟨x, hx, e, he⟩ := hBaseAct _ (hBaseK q)
    have hh : x = v q := (incl).isSmoothEmbedding.isEmbedding.injective hx
    subst x
    exact ⟨e, he⟩
  let Fr := frameOfActual incl v M hFrame hM
  have hBaseEq : cobordismFixedBoundaryFeature incl v Fr.matrix = base :=
    ContinuousMap.ext fun _ ↦ rfl
  have hv₀ (q : ChordInterval) : v (q, chordStart) ∈ range j₀ := by
    obtain ⟨x, hx⟩ := hL₀r (hAt₀ q)
    exact ⟨x, (incl).isSmoothEmbedding.isEmbedding.injective hx⟩
  have hv₁ (q : ChordInterval) : v (q, chordFinish) ∈ range j₁ := by
    obtain ⟨x, hx⟩ := hL₁r (hAt₁ q)
    exact ⟨x, (incl).isSmoothEmbedding.isEmbedding.injective hx⟩
  have hfK (q : Sq) : cobordismFixedBoundaryFeature incl v Fr.matrix q ∈ Kbase := hBaseK q
  obtain ⟨TC, hTCr, hTCro⟩ := hTube v Fr.matrix Fr.frame Fr.matrix_eq hfK hAt₀ hAt₁
  have hSm : A.radius ≤ TC.radius := hRad.trans hTCr.ge
  obtain ⟨S, hRetain, hr, hCenter, _, hEnds, hSides⟩ :=
    exists_nativeContinuationWeightedTube_retainingCompact incl j₀ j₁ v Fr.matrix Fr.frame Fr.matrix_eq
      hv₀ hv₁ hV Fr.matrix_smooth TC A.radius A.radius_pos hSm δ hδ
  let g := relativeContinuationTubeGauge (D := D) W forward 0 T
  let S' := relativeMovingTube W forward S 0 T
  let Dt := translatedData Kplus Kminus bplus bminus T c
  let lo := gaugeBraneAt W forward j₀ T chordStart
  let hi := gaugeBraneAt W forward j₁ T chordFinish
  have hr' : S'.radius = A.radius := hr
  have hSr : S.radius ≤ TC.radius := hr.trans_le hSm
  have hc' : S'.map 0 = P T := by
    rw [show S'.map 0 = sectionGaugePhysicalMap W forward 0 T (S.map 0) from
      relativeMovingTube_map W forward S 0 T 0, hCenter]
    exact sectionGaugePhysicalMap_inverse W forward T 0 (P T)
  have hEnds' : ∀ x t, S'.map x (chordStart,t) = output t ∧
      S'.map x (chordFinish,t) = input t := by
    intro x t
    have h0 := relativeMovingTube_chords W forward S 0 T x t
    have h1 := sectionGaugePhysicalMap_chords W forward T 0 (P T) t
    exact ⟨h0.1.trans ((hEnds x t).1.trans (h1.1.trans (hEndsP t).1)),
      h0.2.trans ((hEnds x t).2.trans (h1.2.trans (hEndsP t).2))⟩
  have hSides' : ∀ x ∈ S'.region, ∀ s,
      S'.map x (stripParameter s, chordStart) ∈ (lo (stripParameter s)).support ∧
      S'.map x (stripParameter s, chordFinish) ∈ (hi (stripParameter s)).support := by
    intro x hx s
    exact ⟨sectionGaugeMotion_mem_gaugeBraneAt W forward j₀ T _ _ ((hSides x hx s).1),
      sectionGaugeMotion_mem_gaugeBraneAt W forward j₁ T _ _ ((hSides x hx s).2)⟩
  have hhTan := cobordismFixedBoundary_movingWeightedTube_sideTangents Fr TC hv₀ hv₁ hδ S hRetain hSr g
  obtain ⟨bg, hBg, hBgEq⟩ := exists_jetBackground_mem χ hχS hχB
  have hBgMem (z : Pt) : bg z ∈ A.backgroundSet := by
    rw [hAJ]
    obtain ⟨⟨q, hq⟩, hb⟩ := hBg z
    exact ⟨hq ▸ hχK q, hb⟩
  have hBgS : ContDiffOn ℝ ∞ (fun z ↦ bg z) JainFirst.Floer.closedStrip :=
    (hχS.prodMk (hχS.fderivWithin (m := ∞) uniqueDiffOn_closedStrip_sections (by simp))).congr hBgEq
  have hRead (z : Pt) (hz : z ∈ JainFirst.Floer.closedStrip) (x : Fibre) (hx : x ∈ ball 0 A.radius) :
      A.readout (stripMap χ z, x) = incl (S'.tube (z,x)) := by
    rw [hAR, hχ z hz, ← hBaseEq]
    exact (fixedAnchorPrincipal_matches_original W A₀ forward T Kplus Kminus bplus bminus c
      TC ro hTCro S hRetain hSr hz (hr.symm ▸ hx)).1
  have hCoeffs (z : Pt) (hz : z ∈ openStrip) (x : Fibre) (hx : x ∈ ball 0 A.radius) :
      A.principal (bg z, x) = S'.continuationPrincipalInFrame Dt z x ∧
      A.zeroth (bg z, x) = S'.continuationZerothResidualInFrame Dt z x := by
    have hzC : z ∈ JainFirst.Floer.closedStrip := Ioo_subset_Icc_self hz
    rw [hAG, hAZ, hBgEq z hzC, hχ z hzC, fderivWithin_congr' hχ hzC, ← hBaseEq]
    have hk := augmentedCoefficients_match_original W Kplus Kminus bplus bminus c
      forward hT Fr hV TC ro hTCro S hRetain hSr hz (hr.symm ▸ hx)
    exact ⟨hk.2.1, hk.2.2.1⟩
  have hA0C : ContinuousOn (fun j ↦ A.zeroth (j,0)) A.backgroundSet :=
    A.zeroth_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun j hj ↦ ⟨A.backgroundSet_subset hj, mem_ball_self A.radius_pos⟩)
  have hZeroZ := offset_vanish_of_window S' Dt bg A.zeroth
    (fun z hz x hx ↦ (hCoeffs z hz x (hr' ▸ hx)).2) (-T) (T+1)
    (by rw [hc']; exact hres)
  obtain ⟨off, hOff⟩ := exists_offset_of_window δ bg A.backgroundSet_compact hBgMem
    A.zeroth hA0C (-T) (T+1) hZeroZ
  have ht₀ : chordParameter (0 : ℝ) = chordStart := Subtype.ext (by norm_num [projIcc])
  have ht₁ : chordParameter (1 : ℝ) = chordFinish := Subtype.ext (by norm_num [projIcc])
  have hLowFib (s : ℝ) (x : Fibre)
      (hp : x ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ v Fr.frame hv₀ hv₁ false s)
      (hx : x ∈ ball 0 A.radius) : S'.tube ((s,0),x) ∈ (lo (stripParameter s)).support := by
    rw [← S'.compactTube_pullback, relativeMovingTube_compactTube, hRetain, ht₀]
    exact sectionGaugeMotion_mem_gaugeBraneAt W forward j₀ T _ _
      (compactTube_lower_fibre Fr TC hv₀ hv₁ s x hp (ball_subset_ball hSm hx))
  have hUpFib (s : ℝ) (x : Fibre)
      (hp : x ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ v Fr.frame hv₀ hv₁ true s)
      (hx : x ∈ ball 0 A.radius) : S'.tube ((s,1),x) ∈ (hi (stripParameter s)).support := by
    rw [← S'.compactTube_pullback, relativeMovingTube_compactTube, hRetain, ht₁]
    exact sectionGaugeMotion_mem_gaugeBraneAt W forward j₁ T _ _
      (compactTube_upper_fibre Fr TC hv₀ hv₁ s x hp (ball_subset_ball hSm hx))
  exact ⟨framedSectionAt_of_restored hδ Dt A S' hr' hc' (fun _ ↦ rfl) (fun _ ↦ rfl)
    hEnds' hSides' hhTan.1 hhTan.2 χ (fun q ↦ hAF.symm ▸ hχK q) hχS hRead
    bg hBgMem hBgEq hBgS (fun z hz x hx ↦ (hCoeffs z hz x hx).1)
    (fun z hz x hx ↦ (hCoeffs z hz x hx).2) off hOff hLowFib hUpFib, hχ⟩

end JainFirst.Validation.CompositionRestoredRows

/--
info: 'JainFirst.Validation.CompositionRestoredRows.exists_originalComposition_sameCarrier_framedSections' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Validation.CompositionRestoredRows.exists_originalComposition_sameCarrier_framedSections

/--
info: 'JainFirst.Validation.CompositionRestoredRows.CompositionReadoutWitness.wholeFibre_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Validation.CompositionRestoredRows.CompositionReadoutWitness.wholeFibre_eq
