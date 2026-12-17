module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingAssembly
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Uniform first derivatives and compact range after the reference shear. -/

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

local instance movingEndPullbackLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance movingEndPullbackFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance movingEndPullbackProper : ProperSpace (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)


theorem reference_sphere_coords (P : C(Square, Target)) (T : ℝ) :
    sphereCoordsC (sectionGaugePhysicalMap W forward T 0 P) = sphereCoordsC P := by
  refine ContinuousMap.ext fun q ↦ funext fun i ↦ ?_
  rcases i with b | d
  · cases b <;> rfl
  · rfl

theorem end_pullback (T : ℝ) {KP : Set Target} (hKP : IsCompact KP) (Bm : ℝ) :
    ∃ (Kv : Set Target) (Bv : ℝ), IsCompact Kv ∧
      ∀ P : C(Square, Target), ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap P) S₀ →
        (∀ p, P p ∈ KP) →
        (∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ incl (stripMap P w)) S₀ z‖ ≤ Bm) →
        (∀ p, sectionGaugePhysicalMap W forward T 0 P p ∈ Kv) ∧
        ∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ incl
          (stripMap (sectionGaugePhysicalMap W forward T 0 P) w)) S₀ z‖ ≤ Bv := by
  let τc : C(Square, ℝ) := ⟨sectionGaugeClock forward T 0, continuous_sectionGaugeClock forward T 0⟩
  let Kv : Set Target := (fun p : ℝ × Target ↦ planarGaugeMotion W p.1 p.2) '' (range τc ×ˢ KP)
  have hc := isCompact_range τc.continuous
  have hKv : IsCompact Kv := (hc.prod hKP).image (contMDiff_planarGaugeMotion W).continuous
  let Kimg := incl '' KP
  have hK : IsCompact Kimg := hKP.image (incl).contMDiff.continuous
  let mA : ℝ × Ambient → Ambient := fun p ↦ planarGaugeAmbientMotion W p.1 p.2
  have hmA : ContDiff ℝ ∞ mA := contDiff_planarGaugeAmbientMotion W
  obtain ⟨Cm, hCm0, hCm⟩ := exists_fderiv_bound_of_compact hmA (hc.prod hK)
  obtain ⟨BR, _, hBR⟩ := exists_referenceClock_firstJetBound forward T
  refine ⟨Kv,Cm * max BR Bm,hKv,?_⟩
  intro P hP hPK hd
  refine ⟨fun p ↦ ⟨(τc p, P p),⟨mem_range_self p,hPK p⟩,rfl⟩,?_⟩
  intro z hz
  let p : C(Square, Ambient) := ⟨incl ∘ P, (incl).contMDiff.continuous.comp P.continuous⟩
  have pSmooth : ContDiffOn ℝ ∞ (stripMap p) S₀ := ((incl).contMDiff.comp_contMDiffOn hP).contDiffOn
  have tSmooth : ContDiffOn ℝ ∞ (stripMap τc) S₀ :=
    (contDiffOn_sectionGaugeClock_spatial forward T).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ ⟨mem_univ _, hz⟩)
  let f := stripMap (τc.prodMk p)
  have hf : DifferentiableWithinAt ℝ f S₀ z :=
    ((tSmooth.prodMk pSmooth).differentiableOn (by simp) z hz)
  have heq : (fun z ↦ incl (stripMap (sectionGaugePhysicalMap W forward T 0 P) z)) =
      fun z ↦ mA (f z) := by
    funext w
    exact (planarGaugeAmbientMotion_inclusion W _ _).symm
  have hm : f z ∈ range τc ×ˢ Kimg :=
    ⟨mem_range_self _,⟨_,hPK _,rfl⟩⟩
  rw [heq]
  exact (norm_fderivWithin_comp_smooth_le hmA hz hf).trans
    (mul_le_mul (hCm _ hm) (norm_fderivWithin_stripMap_prodMk_le τc p tSmooth pSmooth hz
      (hBR z hz) (hd z hz)) (norm_nonneg _) hCm0)

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
