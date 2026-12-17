module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndFrames.Selected
public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Freeze the physical data at the member for the state derivative of the same joint section. -/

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

local instance breakingFixedLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance breakingFixedFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance breakingFixedProper : ProperSpace (Point →L[ℝ] Feature) := by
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


open NativeRelativeContinuationMoving
local notation "Param" => ℝ × (Λ × Λ)
local notation "familyD" => (fun p : Param ↦ translatedData Kplus Kminus bplus bminus (Prod.fst p) (Prod.snd p))
local notation "Read" B:max => endReadout W forward T₀ (EndBounds.readout B)
local notation "Pjet" => (Coefficients.parameterAmbientStructure incl fullAmbientNormalize familyD)
local notation "Fjet" => (Coefficients.parameterAmbientHamiltonian incl fullAmbientNormalize familyD)
local notation "Equation" B:max y:max => EndEquation W forward j₀ j₁ K₀ T₀ δ
  Kplus Kminus bplus bminus c B y

local instance breakingFixedJet : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


/-- The state calculation may use a smaller neighbourhood of zero.
The state space and the nonlinear section to be differentiated stay fixed. -/
structure EndCoefficients (B : EndBounds (D := D)) where
  fixed : FixedCoefficients incl Feature
  radius_le : fixed.radius ≤ B.radius
  read : fixed.readout = Read B
  set_eq : fixed.featureSet = range B.clock ×ˢ B.frameSet
  bound : fixed.jetBound = B.jetBound
  principal : fixed.principal = fun x ↦
    Coefficients.parameterPrincipal (Read B) endClock Pjet ((T₀,c),x)
  zeroth : fixed.zeroth = fun x ↦
    Coefficients.parameterZeroth (Read B) endClock Pjet Fjet ((T₀,c),x)

theorem exists_end_coefficients (hform : form.IsNondegenerate) (B : EndBounds (D := D)) :
    Nonempty (EndCoefficients W forward T₀ Kplus Kminus bplus bminus c B) := by
  obtain ⟨U,r,hU,hKU,hr,hrle,hDom⟩ :=
    end_domain W forward T₀ B.smooth B.compact B.actual B.at_zero B.clock B.jetBound B.radius_pos
  obtain ⟨M,hM⟩ := B.compact.exists_bound_of_continuousOn
    (f := fun b : Base ↦ b.2.2) continuous_snd.snd.continuousOn
  let q := Read B
  have hq := endReadout_smooth W forward T₀ B.smooth
  let data : Param → ContinuationData form := familyD
  have hJs : ContMDiff ((𝓘(ℝ, Param).prod 𝓘(ℝ, Point)).prod I)
      (ModelWithCorners.prod I 𝓘(ℝ, Fibre →L[ℝ] Fibre)) ∞
      (fun p : (Param × Point) × Target ↦ Bundle.TotalSpace.mk' (Fibre →L[ℝ] Fibre)
        (E := fun x : Target ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
        ((data p.1.1).complexStructure.tangentEndomorphism (p.1.2, p.2))) :=
    (ContinuationData.ofStripData A).complexStructure.contMDiff_tangentEndomorphism.comp
      (contMDiff_fst.snd.prodMk contMDiff_snd)
  have hJ : ContDiffOn ℝ ∞ Pjet (univ ×ˢ ambientSphereOpen (D := D)) :=
    Coefficients.contDiffOn_parameterAmbientStructure incl fullAmbientNormalize data
      isOpen_ambientSphereOpen (incl).contMDiff contMDiffOn_fullAmbientNormalize hJs
  have hXH : ContDiffOn ℝ ∞ Fjet (univ ×ˢ ambientSphereOpen (D := D)) :=
    Coefficients.contDiffOn_parameterAmbientHamiltonian incl fullAmbientNormalize data
      hform (incl).contMDiff contMDiffOn_fullAmbientNormalize
      (translatedData_jointSmooth_hamiltonian Kplus Kminus bplus bminus)
  obtain ⟨hG,hF⟩ := Coefficients.contDiffOn_parameterCoefficients q endClock hq endClock_smooth hJ hXH
  let Kf := range B.clock ×ˢ B.frameSet
  have hk : IsCompact Kf := (isCompact_range B.clock.continuous).prod B.compact
  have hinj (f) (hf : f ∈ Kf) (v) (hv : v ∈ ball (0 : Fibre) r) :
      Injective ((fderiv ℝ q (f,v)).comp (ContinuousLinearMap.inr ℝ Feature Fibre)) :=
    (hDom (show (((f,0):Jet),v) ∈ U ×ˢ ball (0 : Fibre) r from
      ⟨hKU ⟨hf,mem_closedBall_self B.jetBound_nonneg⟩,hv⟩)).1
  let fixed : FixedCoefficients incl Feature :=
    { radius := r
      radius_pos := hr
      domain := U
      domain_open := hU
      principal := fun x ↦ Coefficients.parameterPrincipal q endClock Pjet ((T₀,c),x)
      zeroth := fun x ↦ Coefficients.parameterZeroth q endClock Pjet Fjet ((T₀,c),x)
      principal_smooth := (contDiffOn_coeff_freeze (T₀,c) hG).mono hDom
      zeroth_smooth := (contDiffOn_coeff_freeze (T₀,c) hF).mono hDom
      readout := q
      readout_smooth := hq
      featureSet := Kf
      featureSet_compact := hk
      frameFeature := ⟨Prod.snd,continuous_snd⟩
      frameNormBound := M
      featureSet_actual := fun f hf ↦ B.actual f.2 hf.2
      featureSet_frameNorm := fun f hf ↦ hM f.2 hf.2
      readout_injective := fun f hf ↦ hinj f hf 0 (mem_ball_self hr)
      jetBound := B.jetBound
      backgroundSet := Kf ×ˢ closedBall (0 : Point →L[ℝ] Feature) B.jetBound
      backgroundSet_eq := rfl
      backgroundSet_compact := hk.prod (isCompact_closedBall _ _)
      backgroundSet_subset := hKU
      readout_injective_ball := hinj }
  exact ⟨fixed,hrle,rfl,rfl,rfl,rfl,rfl⟩

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
