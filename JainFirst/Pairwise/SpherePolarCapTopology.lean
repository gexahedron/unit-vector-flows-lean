module

public import JainFirst.SphereIntersection
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import TauCeti.AlgebraicTopology.Singular.Contractible

@[expose] public noncomputable section

/-!
# Contracting the actual native polar caps

For `sign² = 1` and `0 < c < 1`, the cap `c < sign * b₃` in the native unit
sphere contracts to the pole `sign e₃`.  The contraction normalizes the
ordinary straight segment from `b` to that pole.  Its signed height stays
above `c`, so the segment never vanishes; its norm is at most one, so
normalizing cannot decrease that height.

This gives contractibility and vanishing integral first homology of the
cap and of its product with the retained planar coordinate.  No disk
homeomorphism or assumed polar-chart comparison is used.
-/

open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped unitInterval ContinuousMap

namespace JainFirst.Pairwise.SpherePolarCapTopology

set_option backward.isDefEq.respectTransparency false

/-- The native spherical cap, with either choice of polar sign. -/
def polarCap (sign c : ℝ) : Opens UnitSphere :=
  ⟨{b | c < sign * (b : Vec3) 2}, isOpen_lt continuous_const (by fun_prop)⟩

/-- The Euclidean pole vector used for the normalized segments. -/
def poleVector (sign : ℝ) : Vec3 := sign • EuclideanSpace.basisFun (Fin 3) ℝ 2

@[simp] theorem poleVector_height (sign : ℝ) : poleVector sign 2 = sign := by
  simp [poleVector]

theorem norm_poleVector {sign : ℝ} (hsign : sign ^ 2 = 1) : ‖poleVector sign‖ = 1 := by
  have ha : |sign| = 1 := by nlinarith [sq_abs sign, abs_nonneg sign]
  simpa [poleVector, norm_smul, Real.norm_eq_abs] using ha

/-- The corresponding actual point of the native sphere. -/
def pole {sign : ℝ} (hsign : sign ^ 2 = 1) : UnitSphere :=
  ⟨poleVector sign, mem_sphere_zero_iff_norm.mpr (norm_poleVector hsign)⟩

/-- The pole belongs to every cap whose threshold is below one. -/
def poleInCap {sign c : ℝ} (hsign : sign ^ 2 = 1) (hc : c < 1) : polarCap sign c :=
  ⟨pole hsign, by
    change c < sign * poleVector sign 2
    rw [poleVector_height, ← pow_two, hsign]
    exact hc⟩

/-- The straight segment in the actual Euclidean ambient space. -/
def segment {sign c : ℝ} (s : I) (b : polarCap sign c) : Vec3 :=
  (1 - (s : ℝ)) • (b.val : Vec3) + (s : ℝ) • poleVector sign

theorem segment_height {sign c : ℝ} (hsign : sign ^ 2 = 1) (s : I) (b : polarCap sign c) :
    sign * segment s b 2 = (1 - (s : ℝ)) * (sign * (b.val : Vec3) 2) + (s : ℝ) := by
  simp only [segment, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, poleVector_height]
  linear_combination (s : ℝ) * hsign

/-- The unnormalized segment stays strictly above the cap's signed height. -/
theorem segment_height_gt {sign c : ℝ} (hsign : sign ^ 2 = 1) (hc : c < 1)
    (s : I) (b : polarCap sign c) : c < sign * segment s b 2 := by
  rw [segment_height hsign]
  have hb : c < sign * (b.val : Vec3) 2 := b.property
  by_cases hs : (s : ℝ) = 1
  · simpa only [hs, sub_self, zero_mul, zero_add] using hc
  · have hs' : 0 < 1 - (s : ℝ) := sub_pos.mpr (lt_of_le_of_ne s.property.2 hs)
    have h₁ := mul_pos hs' (sub_pos.mpr hb)
    have h₂ := mul_nonneg s.property.1 (sub_nonneg.mpr hc.le)
    nlinarith

/-- Convexity of the unit ball gives the required normalization bound. -/
theorem norm_segment_le {sign c : ℝ} (hsign : sign ^ 2 = 1) (s : I) (b : polarCap sign c) :
    ‖segment s b‖ ≤ 1 := by
  have hb : ‖(b.val : Vec3)‖ = 1 := mem_sphere_zero_iff_norm.mp b.val.property
  calc
    ‖segment s b‖ ≤ ‖(1 - (s : ℝ)) • (b.val : Vec3)‖ +
        ‖(s : ℝ) • poleVector sign‖ := norm_add_le _ _
    _ = 1 := by
      rw [norm_smul, norm_smul, hb, norm_poleVector hsign,
        Real.norm_of_nonneg (sub_nonneg.mpr s.property.2),
        Real.norm_of_nonneg s.property.1]
      ring

theorem segment_ne_zero {sign c : ℝ} (hsign : sign ^ 2 = 1) (hc₀ : 0 < c) (hc₁ : c < 1)
    (s : I) (b : polarCap sign c) : segment s b ≠ 0 := by
  intro hz
  have h := hc₀.trans (segment_height_gt hsign hc₁ s b)
  simp only [hz, PiLp.zero_apply, mul_zero, lt_self_iff_false] at h

/-- Normalizing the segment gives an actual point of the same cap. -/
def normalizedSegment {sign c : ℝ} (hsign : sign ^ 2 = 1) (hc₀ : 0 < c) (hc₁ : c < 1)
    (s : I) (b : polarCap sign c) : polarCap sign c :=
  ⟨⟨‖segment s b‖⁻¹ • segment s b,
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (segment_ne_zero hsign hc₀ hc₁ s b))⟩, by
    have hn : 0 < ‖segment s b‖ := norm_pos_iff.mpr (segment_ne_zero hsign hc₀ hc₁ s b)
    change c < sign * (‖segment s b‖⁻¹ * segment s b 2)
    rw [mul_left_comm, ← div_eq_inv_mul]
    apply (lt_div_iff₀ hn).2
    exact (mul_le_of_le_one_right hc₀.le (norm_segment_le hsign s b)).trans_lt
      (segment_height_gt hsign hc₁ s b)⟩

theorem continuous_normalizedSegment {sign c : ℝ}
    (hsign : sign ^ 2 = 1) (hc₀ : 0 < c) (hc₁ : c < 1) :
    Continuous (fun p : I × polarCap sign c ↦ normalizedSegment hsign hc₀ hc₁ p.1 p.2) := by
  have hv : Continuous (fun p : I × polarCap sign c ↦ segment p.1 p.2) := by
    dsimp [segment]
    fun_prop
  have hi : Continuous (fun p : I × polarCap sign c ↦ ‖segment p.1 p.2‖⁻¹) :=
    hv.norm.inv₀ (fun p ↦ norm_ne_zero_iff.mpr (segment_ne_zero hsign hc₀ hc₁ p.1 p.2))
  exact ((hi.smul hv).subtype_mk _).subtype_mk _

/-- The specified normalization is a contraction of the entire cap. -/
def polarCapContraction {sign c : ℝ} (hsign : sign ^ 2 = 1) (hc₀ : 0 < c) (hc₁ : c < 1) :
    (ContinuousMap.id (polarCap sign c)).Homotopy
      (ContinuousMap.const (polarCap sign c) (poleInCap hsign hc₁)) where
  toFun p := normalizedSegment hsign hc₀ hc₁ p.1 p.2
  continuous_toFun := continuous_normalizedSegment hsign hc₀ hc₁
  map_zero_left b := by
    apply Subtype.ext
    apply Subtype.ext
    have hb : ‖(b.val : Vec3)‖ = 1 := mem_sphere_zero_iff_norm.mp b.val.property
    simp [normalizedSegment, segment, hb]
  map_one_left b := by
    apply Subtype.ext
    apply Subtype.ext
    simp [normalizedSegment, segment, poleInCap, pole, norm_poleVector hsign]

theorem polarCap_contractible {sign c : ℝ} (hsign : sign ^ 2 = 1) (hc₀ : 0 < c) (hc₁ : c < 1) :
    ContractibleSpace (polarCap sign c) :=
  (contractible_iff_id_nullhomotopic _).2 ⟨poleInCap hsign hc₁, ⟨polarCapContraction hsign hc₀ hc₁⟩⟩

/-- The planar parameter of the product does not change contractibility. -/
theorem polarProduct_contractible {sign c : ℝ} (hsign : sign ^ 2 = 1) (hc₀ : 0 < c) (hc₁ : c < 1) :
    ContractibleSpace (ℝ × polarCap sign c) := by
  let := polarCap_contractible hsign hc₀ hc₁
  infer_instance

/-- Vanishing of integral first homology in exactly the form used by the
open-cover surjectivity theorem. -/
theorem polarProduct_homologyOne_zero {sign c : ℝ} (hsign : sign ^ 2 = 1)
    (hc₀ : 0 < c) (hc₁ : c < 1) :
    IsZero ((TopCat.toSSet.obj (TopCat.of (ℝ × polarCap sign c))).homology
      (ModuleCat.of ℤ ℤ) 1) := by
  let := polarProduct_contractible hsign hc₀ hc₁
  exact TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ)
    (TopCat.of (ℝ × polarCap sign c)) (by decide : (1 : ℕ) ≠ 0)

end JainFirst.Pairwise.SpherePolarCapTopology
