module

public import JainFirst.Validation.CompositionAugmentedCoefficients
public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesNaturality

/-!
One coefficient radius on the actual projected compact feature carrier.
The same base readout is fixed before the neck, with its centre
position/vertical derivative laws on EVERY base feature of this carrier.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Validation.CompositionCommonCoefficients

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.NativeInterface.V2 JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Validation.CompositionAugmentedCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000

local notation "Point" => (ℝ × ℝ)
local notation "Clock" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "Λ" => HilbertParameters

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R2 × R2)) × (D → R2))
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "Feature" => (ℝ × (ℝ × Base))
local notation "F" => (Clock × Feature)
local notation "Jet" => (F × (Point →L[ℝ] F))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

local instance commonBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance commonFeatureDerivProper : ProperSpace (Point →L[ℝ] F) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] F)

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

private theorem vertical_augmentedReadout_base_formula
    (readout : Base × Fibre → Ambient) (hro : ContDiff ℝ ∞ readout) (f : F) :
    vertical (augmentedReadout W readout) (f, 0) =
      (fderiv ℝ (JainFirst.Pairwise.NativeCylindricalSelectedComparison.planarGaugeAmbientMotion W f.2.2.1) (readout (f.2.2.2, 0))).comp
        (fiberDerivative readout (f.2.2.2, 0)) := by
  let Q := augmentedReadout W readout
  let M : Ambient → Ambient :=
    JainFirst.Pairwise.NativeCylindricalSelectedComparison.planarGaugeAmbientMotion W f.2.2.1
  have hQ : ContDiff ℝ ∞ Q := contDiff_augmentedReadout W hro
  have hv := hasFDerivAt_fiberDerivative readout (hro.differentiable (by simp) (f.2.2.2, 0))
  have hm : ContDiff ℝ ∞ M :=
    (JainFirst.Pairwise.NativeCylindricalSelectedComparison.contDiff_planarGaugeAmbientMotion W).comp (contDiff_const.prodMk contDiff_id)
  have h₁ : HasFDerivAt (fun x : Fibre ↦ Q (f, x)) (vertical Q (f, 0)) 0 :=
    ((hQ.differentiable (by simp) (f, 0)).hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right f 0))
  have h₂ : HasFDerivAt (fun x : Fibre ↦ Q (f, x))
      ((fderiv ℝ M (readout (f.2.2.2, 0))).comp (fiberDerivative readout (f.2.2.2, 0))) 0 := by
    change HasFDerivAt (𝕜 := ℝ) (M ∘ (fun v : Fibre ↦ readout (f.2.2.2, v))) _ (0 : Fibre)
    exact HasFDerivAt.comp (f := fun v : Fibre ↦ readout (f.2.2.2, v)) (g := M) (0 : Fibre)
      (hm.differentiable (by simp) (readout (f.2.2.2, 0))).hasFDerivAt hv
  exact h₁.unique h₂

variable {form : SmoothTwoForm (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))} {A₀ : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A₀) A₀ A₀ O K)
  (bplus bminus : Λ) (c : Λ × Λ)

set_option synthInstance.maxSize 1024 in
/-- Choose one admissible fixed coefficient jet domain and one positive
radius, no larger than the radius of the very same compact-tube readout. -/
theorem exists_fixedCompositionCoefficients_sameCarrier
    (hω : form.IsNondegenerate)
    {KF : Set F} (hKF : IsCompact KF) {B : ℝ} (hB : 0 ≤ B)
    (hActual : ∀ f ∈ KF, ActualFrameFeature incl f.2.2.2)
    (readout : Base × Fibre → Ambient) (hro : ContDiff ℝ ∞ readout)
    (hCenter : ∀ f ∈ KF, fiberDerivative readout (f.2.2.2, 0) = f.2.2.2.2.2 ∧
      readout (f.2.2.2, 0) = f.2.2.2.2.1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ A : FixedCoefficients incl F, A.radius ≤ r₀ ∧ A.featureSet = KF ∧
      A.backgroundSet = KF ×ˢ closedBall (0 : Point →L[ℝ] F) B ∧
      A.readout = augmentedReadout W readout ∧ A.principal = augmentedPrincipal W A₀ readout ∧
      A.zeroth = augmentedZeroth W Kplus Kminus bplus bminus c readout := by
  let Q := augmentedReadout W readout
  let KJ : Set Jet := KF ×ˢ closedBall (0 : Point →L[ℝ] F) B
  let Oa : Set Ambient := ambientSphereOpen (D := D)
  have hQ : ContDiff ℝ ∞ Q := contDiff_augmentedReadout W hro
  have hJ : IsCompact KJ := hKF.prod (isCompact_closedBall _ _)
  have hCent (f : F) (hf : f ∈ KF) : Injective (vertical Q (f, 0)) ∧ Q (f, 0) ∈ Oa := by
    obtain ⟨y, hy, e, he⟩ := hActual f hf
    refine ⟨?_, ?_⟩
    · change Injective (vertical (augmentedReadout W readout) (f, 0))
      rw [vertical_augmentedReadout_base_formula W readout hro, (hCenter f hf).1]
      apply (JainFirst.Pairwise.NativeCylindricalSelectedComparison.injective_fderiv_planarGaugeAmbientMotion W _ _).comp
      intro v w hvw
      apply e.injective
      apply (incl).isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) y
      rwa [← he, ← he]
    · change JainFirst.Pairwise.NativeCylindricalSelectedComparison.planarGaugeAmbientMotion W f.2.2.1 (readout (f.2.2.2, 0)) ∈ ambientSphereOpen
      rw [(hCenter f hf).2, ← hy, JainFirst.Pairwise.NativeCylindricalSelectedComparison.planarGaugeAmbientMotion_inclusion]
      exact inclusion_mem_ambientSphereOpen _
  obtain ⟨U, r, hU, hKJU, hr, hrr₀, hDom⟩ :=
    exists_uniformCoefficientDomain Q hQ isOpen_ambientSphereOpen hJ
      (fun f hf ↦ hCent f.1 hf.1) hr₀
  have hFr : Continuous (fun f : F ↦ f.2.2.2.2.2) := continuous_snd.snd.snd.snd.snd
  obtain ⟨M, hM⟩ := hKF.exists_bound_of_continuousOn hFr.continuousOn
  obtain ⟨hG, hZ⟩ := contDiffOn_augmentedCoefficients W Kplus Kminus bplus bminus c hro hω
  let A : FixedCoefficients incl F :=
    { radius := r
      radius_pos := hr
      domain := U
      domain_open := hU
      principal := augmentedPrincipal W A₀ readout
      zeroth := augmentedZeroth W Kplus Kminus bplus bminus c readout
      principal_smooth := hG.mono hDom
      zeroth_smooth := hZ.mono hDom
      readout := Q
      readout_smooth := hQ
      featureSet := KF
      featureSet_compact := hKF
      frameFeature := ⟨fun f ↦ f.2.2.2, continuous_snd.snd.snd⟩
      frameNormBound := M
      featureSet_actual := hActual
      featureSet_frameNorm := hM
      readout_injective := fun f hf ↦ (hCent f hf).1
      jetBound := B
      backgroundSet := KJ
      backgroundSet_eq := rfl
      backgroundSet_compact := hJ
      backgroundSet_subset := hKJU
      readout_injective_ball := fun f hf x hx ↦
        (hDom (show (((f, 0) : Jet), x) ∈ U ×ˢ ball (0 : Fibre) r from
          ⟨hKJU ⟨hf, mem_closedBall_self hB⟩, hx⟩)).1 }
  exact ⟨A, hrr₀, rfl, rfl, rfl, rfl, rfl⟩

end JainFirst.Validation.CompositionCommonCoefficients

/--
info: 'JainFirst.Validation.CompositionCommonCoefficients.exists_fixedCompositionCoefficients_sameCarrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Validation.CompositionCommonCoefficients.exists_fixedCompositionCoefficients_sameCarrier
