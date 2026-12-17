module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Realize
public import JainFirst.Unconditional.MovingEndFrames.Attach
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Choose a single tube readout and coefficient domain for the entire compact family. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

local instance movingEndUniformLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => ReferenceFeature D
local notation "Jet" => ReferenceJet D
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "S₀" => Floer.closedStrip
local notation "J" => (Bool ⊕ D)
local notation "Λ" => HilbertParameters
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance movingEndUniformFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance movingEndUniformProper : ProperSpace (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₀ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (j₁ : SmoothEmbedding I₁
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₁ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (T₀ δ : ℝ)
variable {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {A : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (c : HilbertParameters × HilbertParameters)
local notation "Datum" T:max => translatedData Kplus Kminus bplus bminus T c

theorem uniform_end_equations [Nonempty N₀] [Nonempty N₁] (hω : form.IsNondegenerate)
    (hδ : 0 ≤ δ)
    (hj₀ : ∀ q, range j₀ = cobordismFixedBoundaryLower (profile W forward 0 q) K₀)
    {KF : Set Base} (hc : IsCompact KF) (ha : ∀ f ∈ KF, ActualFrameFeature incl f)
    {L₀ L₁ : Set Ambient} (hL₀ : IsCompact L₀) (hL₀r : L₀ ⊆ range (incl ∘ j₀))
    (hL₁ : IsCompact L₁) (hL₁r : L₁ ⊆ range (incl ∘ j₁)) (Bv Bf : ℝ) :
    ∃ B : EndBounds (D := D), ∀ (P : C(Square, Target))
      (Fr : CobordismFixedBoundaryAmbientFrame incl (sectionGaugePhysicalMap W forward T₀ 0 P)),
      ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap P) S₀ →
      (∀ q, P (q,chordStart) ∈ cobordismFixedBoundaryLower (profile W forward T₀ q) K₀) →
      (∀ q, P (q,chordFinish) ∈ range j₁) →
      (∀ q, incl (sectionGaugePhysicalMap W forward T₀ 0 P (q,chordStart)) ∈ L₀) →
      (∀ q, incl (sectionGaugePhysicalMap W forward T₀ 0 P (q,chordFinish)) ∈ L₁) →
      (∀ q, cobordismFixedBoundaryFeature incl (sectionGaugePhysicalMap W forward T₀ 0 P)
        Fr.matrix q ∈ KF) →
      (∀ z ∈ S₀, ‖fderivWithin ℝ (fun w : Point ↦ incl
        (stripMap (sectionGaugePhysicalMap W forward T₀ 0 P) w)) S₀ z‖ ≤ Bv) →
      (∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap Fr.matrix) S₀ z‖ ≤ Bf) →
      ∀ l r, (∀ z ∈ openStrip, z.1 ∉ Icc l r →
        continuationNativeResidual (Datum T₀) P z = 0) →
      ∃ S : EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B P, S.frame = Fr := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn
    (f := fun b : Base ↦ b.2.2) continuous_snd.snd.continuousOn
  let _ : Nonempty Target := ⟨j₀ (Classical.arbitrary N₀)⟩
  obtain ⟨r₀,ro,hr₀,hro,hz,ht⟩ :=
    exists_uniformCompactNativeTube incl j₀ j₁ hc ha hM hL₀ hL₀r hL₁ hL₁r
  obtain ⟨ℓ,L,hL,hfeature⟩ := end_features (D := D) T₀ Bv Bf
  obtain ⟨U,ρ,hU,hKU,hρ,hρr,hDom⟩ := end_domain W forward T₀ hro hc ha hz ℓ L hr₀
  let B : EndBounds (D := D) := ⟨ρ,hρ,L,hL,ℓ,KF,hc,ha,ro,hro,hz⟩
  refine ⟨B,?_⟩
  intro P Fr hP h₀ h₁ hL₀p hL₁p hMem hvd hFd l r hv
  obtain ⟨T,hr,he⟩ := ht _ Fr.matrix Fr.frame Fr.matrix_eq hMem hL₀p hL₁p
  obtain ⟨hs,hClock,hj⟩ := hfeature _ Fr (referencePullback_smooth W forward T₀ P hP) hvd hFd
  obtain ⟨C,hC⟩ := end_chart W forward j₀ j₁ K₀ T₀ δ B P hδ hj₀ hP h₀ h₁ Fr
    T (hρr.trans hr.ge) he hMem hs hClock hj
  obtain ⟨S,hS⟩ := attach_end_equation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c
    hω B P C U hU hKU hDom l r hv
  exact ⟨S, (congrArg EndChart.frame hS).trans hC⟩

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
