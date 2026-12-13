module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.Motion
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! The actual column of a joint section is compactly supported and respects frame comparison. -/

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

local instance breakingSupportLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance breakingSupportFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance breakingSupportProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance breakingSupportJet : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {planes : Bool → ℝ → Submodule ℝ
    ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (D → EuclideanSpace ℝ (Fin 2)))}
  (S : SpatialStripTube
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (M := CobordismFixedBoundaryAmbient (D → UnitSphere)) δ planes)


open JainFirst.Unconditional.MovingEndInverse

/-- An observation of the original equation in a fixed state, as only the homotopy varies. -/
structure ParameterObservation (b : StripW1p δ planes 4) (f : ℝ → Y) : Prop where
  region : b ∈ S.region
  smooth : DifferentiableAt ℝ f 0
  read : ∀ᶠ σ in 𝓝 (0 : ℝ), (f σ : Point → Fibre) =ᵐ[ν] fun z ↦
    Real.exp (δ * |z.1|) • physicalMemberValue W forward T₀ δ Kplus Kminus bplus bminus c S b σ z

theorem ParameterObservation.support (b : StripW1p δ planes 4) (f : ℝ → Y)
    (F : ParameterObservation W forward T₀ δ Kplus Kminus bplus bminus c S b f) (k : ℝ) :
    ∀ᵐ z ∂ν, |T₀|+2 < |z.1| → (fderiv ℝ f 0 k) z = 0 := by
  let m := fun _ : Point ↦ (0 : Fibre →L[ℝ] Fibre)
  refine parameter_derivative_ae f f F.smooth F.smooth m {z : Point | |T₀|+2 < |z.1|} ?_ k
  have hn : ∀ᶠ σ in 𝓝 (0:ℝ), T₀+σ ∈ Ioo (T₀-1) (T₀+1) :=
    (continuous_const.add continuous_id).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (show T₀ + (0:ℝ) ∈ Ioo (T₀-1) (T₀+1) from ⟨by linarith, by linarith⟩))
  filter_upwards [F.read,hn] with σ hs ht
  filter_upwards [hs,F.read.self_of_nhds,ae_restrict_mem
    (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hσ h₀ hz he
  have hh : z ∈ S₀ := Ioo_subset_Icc_self hz
  have hc (r : ℝ) := physicalMemberValue_tail W forward T₀ δ Kplus Kminus bplus bminus c S b F.region (σ := r) (z := z)
  rw [hσ,h₀,hc σ ht hh he,hc 0 hn.self_of_nhds hh he,sub_self]
  rfl

variable {planes' : Bool → ℝ → Submodule ℝ
    ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (D → EuclideanSpace ℝ (Fin 2)))}
  (U : SpatialStripTube
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (M := CobordismFixedBoundaryAmbient (D → UnitSphere)) δ planes')


theorem ParameterObservation.transfer
    (b : StripW1p δ planes 4) (f : ℝ → Y)
    (F : ParameterObservation W forward T₀ δ Kplus Kminus bplus bminus c S b f)
    (u : StripW1p δ planes' 4) (g : ℝ → Y)
    (G : ParameterObservation W forward T₀ δ Kplus Kminus bplus bminus c U u g)
    (m : Point → Fibre →L[ℝ] Fibre)
    (he : ∀ z ∈ openStrip, |z.1| ≤ |T₀|+2 →
      stripMap (S.map b) =ᶠ[𝓝 z] stripMap (U.map u))
    (hm : ∀ z ∈ openStrip, |z.1| ≤ |T₀|+2 → ∀ v : Fibre, (S.frame b z : Fibre ≃L[ℝ] Fibre) v =
      m z ((U.frame u z : Fibre ≃L[ℝ] Fibre) v)) (k : ℝ) :
    ∀ᵐ z ∂ν, fderiv ℝ f 0 k z = m z (fderiv ℝ g 0 k z) := by
  have h : ∀ᵐ z ∂ν, z ∈ {z : Point | |z.1| ≤ |T₀|+2} →
      fderiv ℝ f 0 k z = m z (fderiv ℝ g 0 k z) := by
    refine parameter_derivative_ae f g F.smooth G.smooth m _ ?_ k
    filter_upwards [F.read,G.read] with σ hs ht
    filter_upwards [hs,ht,F.read.self_of_nhds,G.read.self_of_nhds,ae_restrict_mem
      (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hf hg hf₀ hg₀ hz hp
    have hc (r : ℝ) := physicalMemberValue_germ W forward T₀ δ Kplus Kminus bplus bminus c S U
      b F.region u G.region r (Ioo_subset_Icc_self hz) (he z hz hp) (m z) (hm z hz hp)
    rw [hf,hg,hf₀,hg₀,hc σ,hc 0,map_sub,map_smul,map_smul]
  filter_upwards [h,ParameterObservation.support W forward T₀ δ Kplus Kminus bplus bminus c S b f F k,
    ParameterObservation.support W forward T₀ δ Kplus Kminus bplus bminus c U u g G k] with z hz hf hg
  rcases le_or_gt |z.1| (|T₀|+2) with hl | hl
  · exact hz hl
  · rw [hf hl,hg hl,map_zero]

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
