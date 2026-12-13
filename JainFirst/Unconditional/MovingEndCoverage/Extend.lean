module

public import JainFirst.Unconditional.MovingEndCoverage.Core
public import JainFirst.Unconditional.MovingEndCoverage.Newton

public import JainFirst.Unconditional.MovingEndCoverage.Symbol
public import JainFirst.Unconditional.MovingEndInverse.Fixed
public import JainFirst.Unconditional.MovingEndFrames.Readout
public import JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndFrames.Selected
public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Pass the joint formula to the completed chart by density, with no smallness condition on the weighted derivative. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.ContinuationBreakingFrames JainFirst.Unconditional.MovingEndCoverage
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

local instance coverageExtendLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance coverageExtendFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance coverageExtendProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance coverageExtendJet : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet



set_option quotPrecheck false
local notation "Coeffs" B:max => EndCoefficients W forward T₀ Kplus Kminus bplus bminus c B
local notation "readParam" B:max => (fun p : Param × (Feature × Fibre) ↦
  endPhysical W forward T₀ B (p.1.1,p.2))
local notation "pt" x:max => (((T₀+(x).2.2,c),(x).1,(x).2.1) : Param × (Jet × Fibre))
local notation "GP" B:max => (fun x : Jet × (Fibre × ℝ) ↦
  Coefficients.jointPrincipal (readParam B) endClock Pjet (pt x))
local notation "GF" B:max => (fun x : Jet × (Fibre × ℝ) ↦
  Coefficients.jointZeroth (readParam B) endClock Pjet Fjet (pt x))
local notation "backs" B:max => ((range (EndBounds.clock B) ×ˢ (EndBounds.frameSet B)) ×ˢ
  closedBall (0 : Point →L[ℝ] Feature) (EndBounds.jetBound B))
variable {B : EndBounds (D := D)}
    {P : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (E : EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B P)

local notation "member" σ:max => (relativeMovingTube W forward E.tube T₀ (T₀+σ))
local notation "background" z:max =>
  ((stripMap E.features z,fderivWithin ℝ (stripMap E.features) S₀ z) : Jet)


local notation "State" => StripW1p δ E.planes 4
local notation "cut" => (|T₀|+2)


local notation "atVal" => (EndEquation.atPoint W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E)
local notation "jetMap" => (localizedJet δ cut E.planes)
local notation "symbolAt" => (EndEquation.symbolAt W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E)
local notation "phys" => (physicalMemberValue W forward T₀ δ Kplus Kminus bplus bminus c E.tube)

theorem EndEquation.extend {U : Set Jet} {r t k : ℝ} (hKU : backs B ⊆ U)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hrt : r < t) (ht : t ≤ B.radius)
    (hDom : U ×ˢ ball (0 : Fibre) t ⊆ domain (Read B) (ambientSphereOpen (D := D)))
    (hF : ContDiffOn ℝ ∞ (GF B) (U ×ˢ ball (0 : Fibre × ℝ) t))
    (hl : ∀ᵐ z ∂ν, ∀ u ∈ ball (0 : Fibre × ℝ) r, ∀ v ∈ ball 0 r,
      ‖symbolAt z u - symbolAt z v‖ ≤ k * ‖u - v‖)
    (x : State × ℝ) (hx : ∀ z, ‖atVal z x‖ < r) :
    Factors E.sectionMap jetMap atVal symbolAt x := by
  obtain ⟨x,σ⟩ := x
  have hσ : ‖σ‖ < r := (norm_snd_le (atVal 0 (x,σ))).trans_lt (hx 0)
  have hc : σ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp ((Real.norm_eq_abs σ) ▸ hσ.trans_le hr₁)
  let V := E.tube.fullBoundedValue ⁻¹' ball 0 t
  have hopen : IsOpen V := isOpen_ball.preimage E.tube.fullBoundedValue.continuous
  have hv : x ∈ V := by
    apply mem_ball_zero_iff.mpr
    refine lt_of_le_of_lt ?_ hrt
    apply (BoundedContinuousFunction.norm_le hr.le).mpr
    exact fun z ↦ (norm_fst_le (atVal z (x,σ))).trans (hx z).le
  have hreg : x ∈ E.tube.region := by
    rw [E.tube.region_eq_fullBoundedValue_preimage,E.radius]
    exact ball_subset_ball ht hv
  have hclose : (x,σ) ∈ closure ((E.tube.core ∩ V) ×ˢ ({σ} : Set ℝ)) := by
    rw [closure_prod_eq]
    refine ⟨_root_.mem_closure_iff.2 ?_,subset_closure (mem_singleton _)⟩
    intro W hW hw
    obtain ⟨y,⟨hy,hy'⟩,hmem⟩ := _root_.mem_closure_iff.mp
      (E.tube.region_subset_closure_core hreg) (W ∩ V) (hW.inter hopen) ⟨hw,hv⟩
    exact ⟨y,hy,hmem,hy'⟩
  apply close_factor E.sectionMap jetMap atVal symbolAt hclose
  · exact E.smooth.continuousOn.continuousAt
      ((E.tube.region_isOpen.prod isOpen_univ).mem_nhds ⟨hreg,mem_univ _⟩)
  · filter_upwards [hl] with z hz
    let q := atVal z (x,σ)
    have hq : q ∈ ball (0 : Fibre × ℝ) r := mem_ball_zero_iff.mpr (hx z)
    refine Metric.continuousAt_iff'.2 ?_
    intro ε hε
    have hu : Tendsto (fun u : Fibre × ℝ ↦ k * ‖u - q‖) (𝓝 q) (𝓝 0) := by
      simpa only [id_eq,sub_self,norm_zero,mul_zero] using!
        ((tendsto_id : Tendsto (fun u : Fibre × ℝ ↦ u) (𝓝 q) (𝓝 q)).sub_const q).norm.const_mul k
    filter_upwards [isOpen_ball.mem_nhds hq,hu.eventually (gt_mem_nhds hε)] with v hv' hb
    rw [dist_eq_norm]
    exact (hz _ hv' _ hq).trans_lt hb
  · rintro ⟨y,τ⟩ ⟨⟨hy,hy'⟩,hτ⟩
    change τ = σ at hτ
    subst τ
    apply EndEquation.factor_core W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E hKU (hr.trans hrt) hDom hF hy hc
    intro z
    change ‖(E.tube.fullBoundedValue y z,σ)‖ < t
    rw [Prod.norm_def]
    exact max_lt ((E.tube.fullBoundedValue y).norm_coe_le_norm z |>.trans_lt
      (mem_ball_zero_iff.mp hy')) (hσ.trans hrt)

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
