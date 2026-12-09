module

public import JainFirst.Floer.StripVaryingConfinement
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-! The original strip's tame norm uniformly bounds the actual model norm
on the round sphere product, without selecting new frame data. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 65000

variable (D : Type) [Fintype D]

local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ω" => sphereProductForm D

/-- One positive comparison constant for the literal geometry of the datum
throughout the original compact time interval and sphere product. -/
theorem exists_sphere_product_model_norm_le_original_tame (A : StripData Ω) :
    ∃ B > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : Pt) (v : TangentSpace Iₛ x),
      ‖(show Fibre from v)‖ ≤
        B * Real.sqrt ((Ω).eval₂ x v (A.complexStructure.tangentEndomorphism (t, x) v)) := by
  let : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : Vec3) 1)
  obtain ⟨B, hB, hbound⟩ := exists_uniform_strip_ambient_complex_tame_bound
    (P := fun _ ↦ A) ((sphereProductInclusion_contMDiff D).of_le (by simp))
    (stripLower_halfChartDataConvergeWithin_const
      (sphereProductForm_isSymplectic D).isNondegenerate A _)
    (stripUpper_halfChartDataConvergeWithin_const
      (sphereProductForm_isSymplectic D).isNondegenerate A _)
  refine ⟨Real.sqrt B, Real.sqrt_pos.2 hB, fun t ht x v ↦ ?_⟩
  have h := hbound (OnePoint.infty : OnePoint ℕ) t ht x
    (A.complexStructure.tangentEndomorphism (t, x) v)
  change ‖mvfderiv Iₛ (sphereProductInclusion D) x
      (A.complexStructure.tangentEndomorphism (t, x)
        (A.complexStructure.tangentEndomorphism (t, x) v))‖ ^ 2 ≤
    B * (Ω).eval₂ x (A.complexStructure.tangentEndomorphism (t, x) v)
      (A.complexStructure.tangentEndomorphism (t, x)
        (A.complexStructure.tangentEndomorphism (t, x) v)) at h
  rw [A.invariant t x v (A.complexStructure.tangentEndomorphism (t, x) v)] at h
  simp only [A.complexStructure.tangentEndomorphism_apply_apply, map_neg, norm_neg,
    norm_mvfderiv_sphereProductInclusion] at h
  change ‖(show Fibre from v)‖ ^ 2 ≤
    B * (Ω).eval₂ x v (A.complexStructure.tangentEndomorphism (t, x) v) at h
  calc
    ‖(show Fibre from v)‖ = Real.sqrt (‖(show Fibre from v)‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (B * (Ω).eval₂ x v (A.complexStructure.tangentEndomorphism (t, x) v)) :=
      Real.sqrt_le_sqrt h
    _ = Real.sqrt B *
        Real.sqrt ((Ω).eval₂ x v (A.complexStructure.tangentEndomorphism (t, x) v)) :=
      Real.sqrt_mul hB.le _

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_sphere_product_model_norm_le_original_tame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_sphere_product_model_norm_le_original_tame

end JainFirst.Unconditional.DiscNonlinear
