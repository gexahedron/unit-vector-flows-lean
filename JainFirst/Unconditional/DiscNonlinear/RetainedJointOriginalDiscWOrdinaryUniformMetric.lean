module

public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
public import JainFirst.Floer.V4.PairExistence.SphereProductAmbientStripEnergy

/-! The reverse comparison for the literal datum metric. This is a
compactness estimate on the original smooth ambient extension, not a new
choice of face frame, Hamiltonian, or almost-complex structure. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2000000

variable (D : Type) [Fintype D]

local notation "Pt" => (D → UnitSphere)
local notation "Ambient" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "Ω" => sphereProductForm D
local notation "ι" => sphereProductInclusion D

/-- Read the native tame norm directly from its ambient quadratic
pairing and an actual ambient complex-operator bound. This estimate
also applies through an exact reindexing of the native tangents. -/
theorem sqrt_sphereProductAmbientEval₂_apply_le (x : Pt) (s : Ambient)
    (L : Ambient →L[ℝ] Ambient) {B : ℝ} (hB : 0 ≤ B) (hL : ‖L‖ ≤ B) :
    Real.sqrt (sphereProductAmbientEval₂ D (ι x) s (L s)) ≤
      Real.sqrt ((Fintype.card D : ℝ) * B) * ‖s‖ := by
  let N : ℝ := Fintype.card D
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hOp : ‖L s‖ ≤ B * ‖s‖ := (L.le_opNorm s).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hω : sphereProductAmbientEval₂ D (ι x) s (L s) ≤ (N * B) * ‖s‖ ^ 2 := by
    calc
      _ ≤ |sphereProductAmbientEval₂ D (ι x) s (L s)| := le_abs_self _
      _ ≤ N * ‖s‖ * ‖L s‖ := abs_sphereProductAmbientEval₂_inclusion_le D x s (L s)
      _ ≤ N * ‖s‖ * (B * ‖s‖) :=
        mul_le_mul_of_nonneg_left hOp (mul_nonneg hN (norm_nonneg _))
      _ = (N * B) * ‖s‖ ^ 2 := by ring
  calc
    _ ≤ Real.sqrt ((N * B) * ‖s‖ ^ 2) := Real.sqrt_le_sqrt hω
    _ = Real.sqrt (N * B) * ‖s‖ := by
      rw [Real.sqrt_mul (mul_nonneg hN hB), Real.sqrt_sq (norm_nonneg _)]

/-- The original tame norm is bounded above by the true sphere fibre
norm uniformly in the full compact time and position range. -/
theorem exists_original_tame_norm_le_sphere_product_model (A : StripData Ω) :
    ∃ C > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : Pt) (v : TangentSpace Iₛ x),
      Real.sqrt ((Ω).eval₂ x v (A.complexStructure.tangentEndomorphism (t, x) v)) ≤
        C * ‖tangentSpaceCastModel Iₛ x v‖ := by
  let : CompactSpace UnitSphere := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : Vec3) 1)
  have hImage : IsCompact (range ι) := isCompact_range (sphereProductInclusion_contMDiff D).continuous
  let K : Set (ℝ × Ambient) := Icc (0 : ℝ) 1 ×ˢ range ι
  have hK : IsCompact K := isCompact_Icc.prod hImage
  have hsub : K ⊆ univ ×ˢ (sphereProductAmbientOpen D : Set Ambient) := by
    rintro ⟨t, y⟩ ⟨_, ⟨x, rfl⟩⟩
    exact ⟨mem_univ _, sphereProductInclusion_mem_ambientOpen D x⟩
  obtain ⟨B₀, hNorm₀⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_roundSpatialAmbientStructure D A.complexStructure).continuousOn.mono hsub)
  let B := max 1 B₀
  have hB : 0 ≤ B := (zero_le_one (α:=ℝ)).trans (le_max_left _ _)
  let C := max 1 (Real.sqrt ((Fintype.card D : ℝ) * B))
  refine ⟨C,one_pos.trans_le (le_max_left _ _), ?_⟩
  intro t ht x v
  let s : Ambient := mvfderiv Iₛ ι x v
  let L := roundSpatialAmbientStructure D A.complexStructure (t, ι x)
  have hs : ‖s‖ = ‖tangentSpaceCastModel Iₛ x v‖ :=
    norm_mvfderiv_sphereProductInclusion D x v
  have hd : s = (show Ambient from mfderiv Iₛ Iₐ ι x v) :=
    mvfderiv_apply_eq_mfderiv_apply ι x v
  have hRead : L s = (show Ambient from mfderiv Iₛ Iₐ ι x
      (A.complexStructure.tangentEndomorphism (t,x) v)) := by
    rw [hd]
    exact roundSpatialAmbientStructure_apply_inclusion D A.complexStructure t x v
  have hArea : (Ω).eval₂ x v (A.complexStructure.tangentEndomorphism (t,x) v) =
      sphereProductAmbientEval₂ D (ι x) s (L s) := by
    rw [hRead,hd]
    exact sphereProductForm_eval₂_eq_ambientEval₂ D x v
      (A.complexStructure.tangentEndomorphism (t,x) v)
  have hL : ‖L‖ ≤ B := (hNorm₀ (t, ι x) ⟨ht, mem_range_self x⟩).trans (le_max_right _ _)
  rw [hArea]
  calc
    _ ≤ Real.sqrt ((Fintype.card D : ℝ) * B) * ‖s‖ :=
      sqrt_sphereProductAmbientEval₂_apply_le D x s L hB hL
    _ ≤ C * ‖s‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    _ = _ := congrArg (fun q : ℝ ↦ C * q) hs

/-- info: 'JainFirst.Unconditional.DiscNonlinear.sqrt_sphereProductAmbientEval₂_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sqrt_sphereProductAmbientEval₂_apply_le

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_original_tame_norm_le_sphere_product_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_original_tame_norm_le_sphere_product_model

end JainFirst.Unconditional.DiscNonlinear
