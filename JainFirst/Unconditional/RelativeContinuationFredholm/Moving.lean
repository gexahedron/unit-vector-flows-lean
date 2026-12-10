module

public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingOneEnd
public import JainFirst.Unconditional.RelativeContinuationFredholm.RawGeometry
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceTransport
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmTracePair
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmTraceEndpointReadout
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCommonDecayRate
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingActual

/-! Fredholmness of the literal frozen state operator in a retained relative
reference chart. Both actual end certificates are derived from the same
original spectral gaps, through the unchanged full source feature and
the actual reference frame. All operator equalities are on the original
weighted state completion. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeContinuationFredholm

open JainFirst.Pairwise
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
open JainFirst.NativeInterface JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
open JainFirst.Pairwise.NativeRelativeContinuationSection
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
set_option synthInstance.maxHeartbeats 240000

variable {Index : Type} [Fintype Index]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Target" => CobordismFixedBoundaryAmbient (Index → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel Index))
local notation "Fibre" => ((ℂ × (R² × R²)) × (Index → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (Index → Vec3))
local notation "Feature" => ReferenceFeature Index
local notation "Jet" => ReferenceJet Index
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion Index
local notation "Parameter" => ℝ × (HilbertParameters × HilbertParameters)
local notation "face" p => ite (p = true) chordFinish chordStart
local notation "tail" p => ite (p = true) (atTop : Filter ℝ) atBot
local notation "Width" => Icc (0 : ℝ) 1
local notation "Sclosed" => Floer.closedStrip

local instance relativeStateFeatureNormedSpace : NormedSpace ℝ Feature := by
  unfold ReferenceFeature CobordismFixedBoundaryFeatures
  infer_instance
local instance relativeStateDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
-- Keep the same canonical Module structures visible to the finite-dimensional
-- instance targets, as at the one-end coefficient supplier.
local instance relativeStateDerivativeModule : Module ℝ (Point →L[ℝ] Feature) :=
  (relativeStateDerivativeNormedSpace (Index := Index)).toModule
local instance relativeStateJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance relativeStateJetModule : Module ℝ Jet :=
  (relativeStateJetNormedSpace (Index := Index)).toModule
local instance relativeStateJetFinite : FiniteDimensional ℝ Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact Module.Finite.prod
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The actual brane at a finite relative neck, with its original carrier. -/
def relativeReferenceBrane (B : BraneData I Target) (T : ℝ)
    (t c : ChordInterval) : BraneData I Target :=
  B.continuationGaugeImage ((relativeContinuationTubeGauge W forward 0 T).action (c,t))

/-- The original round-trip state derivative is Fredholm on its unchanged
completion. The caller supplies the original spectral end data and the
literal constructor provenance, not a Fredholm operator, an end inverse,
a normal form, or asymptotic coefficient estimates. -/
theorem actualRelativeMovingState_isFredholm
    {form : SmoothTwoForm I Target} (hω : form.IsSymplectic)
    {A : StripData form} {O K : Set Target}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (p₀ : Parameter)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (K₀ : Set ((UnitSphere × UnitSphere) × (Index → UnitSphere)))
    (hLower : ∀ c, (relativeReferenceBrane W forward (cobordismFixedBoundary_embeddingBrane j₀)
      p₀.1 chordStart c).support = cobordismFixedBoundaryLower (profile W forward p₀.1 c) K₀)
    (hUpper : ∀ c, (relativeReferenceBrane W forward (cobordismFixedBoundary_embeddingBrane j₁)
      p₀.1 chordFinish c).support = range j₁)
    (hLag₀ : ∀ c, hω.isNondegenerate.IsLagrangianEmbedding I₀
      (fun x : N₀ ↦ (relativeContinuationTubeGauge W forward 0 p₀.1).action (c,chordStart) (j₀ x)))
    (hLag₁ : ∀ c, hω.isNondegenerate.IsLagrangianEmbedding I₁
      (fun x : N₁ ↦ (relativeContinuationTubeGauge W forward 0 p₀.1).action (c,chordFinish) (j₁ x)))
    (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (input output : HamiltonianChord A (range j₀) (range j₁))
    (u : ContinuationStrip (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2)
      (fun c ↦ cobordismFixedBoundaryLower (profile W forward p₀.1 c) K₀)
      (fun _ ↦ range j₁) input.val output.val)
    {δ gapPlus gapMinus : ℝ}
    (hWeightPlus : AdmissibleWeight δ gapPlus) (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (fun _ x ↦ x) input gapPlus)
    (hSpecMinus : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (fun _ x ↦ x) output gapMinus)
    (hEnd : ContinuationStripFullEndJets u δ)
    (Ref : MovingReferenceReadout W forward j₀ j₁ K₀ p₀.1 u δ)
    (C : SpatialCoefficients (Z := Jet) Ref.tube)
    (hBackground : C.background = Ref.background)
    (hRotation : MovingFrameRotationData
      (sectionGaugePhysicalMap W forward p₀.1 0 u.map) Ref.referenceFrame)
    (c : C(ChordInterval,ℝ))
    (hc : ∀ s, c (stripParameter s) = continuationBoundedLength (|p₀.1| + 2) s)
    (hFeature : Ref.compactFeature =
      (show C(Square,ℝ) from ⟨c ∘ Prod.fst,c.continuous.comp continuous_fst⟩).prodMk
        (cobordismFixedBoundaryFeature incl
          (sectionGaugePhysicalMap W forward p₀.1 0 u.map) Ref.referenceFrame.matrix))
    (hClock : Ref.clock = (fun x : Feature ↦ (x.1,x.2.1)))
    (hReadout : Ref.readout = (fun x : Feature × Fibre ↦
      relativePhysicalReadout W forward 0 (fun y : Feature ↦ (y.1,y.2.1))
        (fun y : Feature × Fibre ↦ Ref.referenceCompactTube.smoothReadout (y.1.2,y.2))
        (p₀.1,x)))
    (hNative : ∀ z ∈ openStrip, ∀ x ∈ ball (0 : Fibre) Ref.tube.radius,
      C.principal (C.background z,x) =
        (relativeMovingTube W forward Ref.tube p₀.1 p₀.1).continuationPrincipalInFrame
          (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) z x) :
    let D : Parameter → ContinuationData form := fun p ↦
      translatedData Kplus Kminus bplus bminus p.1 p.2
    let joint : Parameter × (Feature × Fibre) → Ambient := fun p ↦
      relativePhysicalReadout W forward p₀.1 Ref.clock Ref.readout (p.1.1,p.2)
    (C.principal = fun b ↦ Coefficients.jointPrincipal joint Ref.clock
      (Coefficients.parameterAmbientStructure incl fullAmbientNormalize D) (p₀,b)) →
    (C.zeroth = fun b ↦ Coefficients.jointZeroth joint Ref.clock
      (Coefficients.parameterAmbientStructure incl fullAmbientNormalize D)
      (Coefficients.parameterAmbientHamiltonian incl fullAmbientNormalize D) (p₀,b)) →
    C.stateOperator.IsFredholm := by
  dsimp only
  intro hPrincipal hZeroth
  let S := relativeMovingTube W forward Ref.tube p₀.1 p₀.1
  let v := sectionGaugePhysicalMap W forward p₀.1 0 u.map
  let Fr := Ref.referenceFrame
  let T := Ref.referenceCompactTube
  let l : C(Square,ℝ) := ⟨c ∘ Prod.fst,c.continuous.comp continuous_fst⟩
  let χ := stripMap (l.prodMk (cobordismFixedBoundaryFeature incl v Fr.matrix))
  let β (p : Bool) := closedFrozenFeatureJet
    (relativeReferenceFrozenFeature incl v Fr.matrix (|p₀.1| + 2) (!p))
  have hFeature' : Ref.feature = χ :=
    Ref.feature_eq_stripMap.trans (congrArg stripMap hFeature)
  have hbg (z : Point) (hz : z ∈ Sclosed) :
      C.background z = (χ z,fderivWithin ℝ χ Sclosed z) := by
    rw [hBackground,Ref.background_jet z hz,hFeature']
  have hStart : chordParameter (0 : ℝ) = chordStart :=
    projIcc_of_mem zero_le_one chordStart.property
  have hFinish : chordParameter (1 : ℝ) = chordFinish :=
    projIcc_of_mem zero_le_one chordFinish.property
  have hActualLag (b : Bool) (s : ℝ) :
      (continuationActualForm S hω.isNondegenerate (s,if b = true then (1 : ℝ) else 0)).IsLagrangian
        (Ref.planes b s) := by
    cases b
    · let B := relativeReferenceBrane W forward (cobordismFixedBoundary_embeddingBrane j₀)
        p₀.1 chordStart (stripParameter s)
      have hAt : stripMap (S.map 0) (s,0) ∈ B.support := by
        change S.map 0 (stripParameter s,chordParameter (0 : ℝ)) ∈ _
        rw [hStart,hLower]
        exact (Ref.relativeTube_sides W forward p₀.1 0 Ref.tube.zero_mem_region s).1
      exact continuationActualForm_trace_of_selectedSide S hω.isNondegenerate B
        (hLag₀ (stripParameter s)) false s hAt
        (Ref.relativeTube_lower_tangent W forward p₀.1 0 Ref.tube.zero_mem_core s)
    · let B := relativeReferenceBrane W forward (cobordismFixedBoundary_embeddingBrane j₁)
        p₀.1 chordFinish (stripParameter s)
      have hAt : stripMap (S.map 0) (s,1) ∈ B.support := by
        change S.map 0 (stripParameter s,chordParameter (1 : ℝ)) ∈ _
        rw [hFinish,hUpper]
        exact (Ref.relativeTube_sides W forward p₀.1 0 Ref.tube.zero_mem_region s).2
      exact continuationActualForm_trace_of_selectedSide S hω.isNondegenerate B
        (hLag₁ (stripParameter s)) true s hAt
        (Ref.relativeTube_upper_tangent W forward p₀.1 0 Ref.tube.zero_mem_core s)
  have hRawLag₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀ := by
    have H := hLag₀ chordStart
    have he : (fun x : N₀ ↦ (relativeContinuationTubeGauge W forward 0 p₀.1).action
        (chordStart,chordStart) (j₀ x)) = (j₀ : N₀ → Target) := by
      funext x
      exact sectionGaugeMotion_chordStart W forward 0 p₀.1 chordStart (j₀ x)
    rwa [he] at H
  have hRawLag₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁ := by
    have H := hLag₁ chordStart
    have he : (fun x : N₁ ↦ (relativeContinuationTubeGauge W forward 0 p₀.1).action
        (chordStart,chordFinish) (j₁ x)) = (j₁ : N₁ → Target) := by
      funext x
      exact sectionGaugeMotion_chordStart W forward 0 p₀.1 chordFinish (j₁ x)
    rwa [he] at H
  obtain ⟨r,hr,_,hPlus,hMinus⟩ := continuationCommonDecayRate_of_fullEndJets hEnd
  have hgMinus : ContMDiffOn 𝓘(ℝ,Point) I ∞
      (fun z : Point ↦ output.val (chordParameter z.2)) Sclosed :=
    output.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
  have hgPlus : ContMDiffOn 𝓘(ℝ,Point) I ∞
      (fun z : Point ↦ input.val (chordParameter z.2)) Sclosed :=
    input.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
  have hRawMinus := relativeReference_rawCentre_fullChordJet
    W forward u p₀.1 true output.val hMinus hgMinus u.atOutput
  have hRawPlus := relativeReference_rawCentre_fullChordJet
    W forward u p₀.1 false input.val hPlus hgPlus u.atInput
  have hFMinus := relativeReference_frame_fullChordJet
    W forward u p₀.1 true output.val hMinus hgMinus u.atOutput Fr hRotation
  have hFPlus := relativeReference_frame_fullChordJet
    W forward u p₀.1 false input.val hPlus hgPlus u.atInput Fr hRotation
  have hv := referencePullback_smooth W forward p₀.1 u.map u.smooth
  obtain ⟨P,Q,hP,hPrange,hPi,hQrange,hQi,hRate⟩ :=
    exists_continuationActualTracePair incl j₀ j₁ v Fr Ref.referenceLower Ref.referenceUpper hv
      (fun p ↦ by cases p; exact hRawMinus.1; exact hRawPlus.1)
      (fun p ↦ by cases p; exact hFMinus.1; exact hFPlus.1)
      (fun p ↦ by cases p; exact hRawMinus.2; exact hRawPlus.2)
      (fun p ↦ by cases p; exact hFMinus.2; exact hFPlus.2)
  have hPexact (b : Bool) (s : ℝ) : (P b s).range = Ref.planes b s :=
    (hPrange b s).trans (congrArg (fun q : Bool → ℝ → Submodule ℝ Fibre ↦ q b s)
      Ref.planes_eq_reference.symm)
  have hTr₀ (p : Bool) (w : Fibre) : w ∈ (Q p false).range ↔
      (cobordismFixedBoundary_embeddingBrane j₀).TangentAt
        (v (face p,chordStart)) (Fr.frame (face p,chordStart) w) :=
    terminalRange_iff_originalEmbeddedTangent j₀ _ _ (Ref.referenceLower (face p)).choose_spec
      _ _ (hQrange p false) w
  have hTr₁ (p : Bool) (w : Fibre) : w ∈ (Q p true).range ↔
      (cobordismFixedBoundary_embeddingBrane j₁).TangentAt
        (v (face p,chordFinish)) (Fr.frame (face p,chordFinish) w) :=
    terminalRange_iff_originalEmbeddedTangent j₁ _ _ (Ref.referenceUpper (face p)).choose_spec
      _ _ (hQrange p true) w
  let ψMinus := extChartPartialDiffeomorph I ∞ (output.val chordStart)
  let ψPlus := extChartPartialDiffeomorph I ∞ (input.val chordStart)
  have hψMinus : output.val chordStart ∈ ψMinus.source :=
    (mem_extChartPartialDiffeomorph_source I ∞ _).2 BoundarylessManifold.isInteriorPoint
  have hψPlus : input.val chordStart ∈ ψPlus.source :=
    (mem_extChartPartialDiffeomorph_source I ∞ _).2 BoundarylessManifold.isInteriorPoint
  have hNeg := exactRelativeMovingOneEnd W forward hω Kplus Kminus bplus bminus p₀ j₀ j₁
    u Fr hRotation T c hc true hZero output u.atOutput hr hMinus hRawLag₀ hRawLag₁
    hWeightMinus.2 hSpecMinus ψMinus hψMinus C (Q false false).range (Q false true).range
    (by simpa only [hClock,hReadout] using hPrincipal)
    (by simpa only [hClock,hReadout] using hZeroth)
    hbg (by intro w; rw [hStart]; exact hTr₀ false w)
    (by intro w; rw [hFinish]; exact hTr₁ false w)
  have hPos := exactRelativeMovingOneEnd W forward hω Kplus Kminus bplus bminus p₀ j₀ j₁
    u Fr hRotation T c hc false hZero input u.atInput hr hPlus hRawLag₀ hRawLag₁
    hWeightPlus.2 hSpecPlus ψPlus hψPlus C (Q true false).range (Q true true).range
    (by simpa only [hClock,hReadout] using hPrincipal)
    (by simpa only [hClock,hReadout] using hZeroth)
    hbg (by intro w; rw [hStart]; exact hTr₀ true w)
    (by intro w; rw [hFinish]; exact hTr₁ true w)
  have hp₀ : p₀.1 ∈ Ioo (p₀.1 - 1) (p₀.1 + 1) := by constructor <;> linarith
  have hRead (z : Point) (hz : z ∈ Sclosed) (x : Fibre) (hx : x ∈ ball 0 S.radius) :
      Ref.readout (Ref.feature z,x) = incl (S.tube (z,x)) := by
    simpa only [relativePhysicalReadout_reference] using
      relativePhysicalReadout_eq_tube W forward p₀.1 hp₀ Ref.tube Ref.clock Ref.readout
        Ref.feature Ref.clock_eq Ref.readout_eq hz hx
  have hJp := C.statePrincipal_eq_native_on_closedStrip_of_readoutTube
    Ref.tube S (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) hNative incl
    Ref.feature Ref.feature_smooth Ref.readout Ref.readout_smooth hRead
  have hBs (p : Bool) : ContDiffOn ℝ ∞ (β p) Width := by
    cases p
    · exact hNeg.1
    · exact hPos.1
  have hTs (p : Bool) : ∃ B ≥ 0, ∀ᶠ s in tail p, ∀ t ∈ Width,
      ‖C.background (s,t) - β p t‖ ≤ B * Real.exp (-r * |s|) := by
    cases p
    · exact hNeg.2.1
    · exact hPos.2.1
  have hEnds (p : Bool) : Nonempty (NormalizedEndAttachment δ
      (Q p false).range (Q p true).range (fun t ↦ C.principal (β p t,0))
        (fun t ↦ fderiv ℝ (fun x : Fibre ↦ C.zeroth (β p t,x)) 0)) := by
    cases p
    · exact hNeg.2.2
    · exact hPos.2.2
  classical
  exact C.stateOperator_isFredholm_of_actualNormalizedEnds hWeightPlus.1.le hr
    (continuationActualForm S hω.isNondegenerate)
    (continuationActualPrincipal S (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2))
    hJp (fun z _ ↦ continuationActualPrincipal_compatible S
      (translatedData Kplus Kminus bplus bminus p₀.1 p₀.2) hω.isNondegenerate z)
    hActualLag β hBs hTs P Q hP hPexact hPi hQi hRate
    (fun p ↦ Classical.choice (hEnds p))

end JainFirst.Unconditional.RelativeContinuationFredholm
