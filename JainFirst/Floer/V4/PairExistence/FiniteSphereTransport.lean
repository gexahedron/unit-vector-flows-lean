module

public import JainFirst.Floer.V4.PairExistence.SpherePairRotation
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Finite orthogonal transport along compact sphere homotopies

Uniform continuity on the compact domain gives a single number of close
steps. The ordered product acts on the sphere by exact point transport.
The same matrix expression is smooth in any smooth parameter on which the
steps have nonzero denominators.
-/

public noncomputable section

open Function Matrix Metric Set TauCeti WithLp
open scoped ContDiff Matrix.Norms.Operator

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The normal of the second reflection is nonzero for sphere points
less than unit distance apart. -/
theorem rotationPairDenominator_ne_zero_of_dist_lt {x y : UnitSphere} (h : dist x y < 1) :
    (ofLp (x : Vec3) + ofLp (y : Vec3)) ⬝ᵥ (ofLp (x : Vec3) + ofLp (y : Vec3)) ≠ 0 := by
  intro hz
  have hxy : (x : Vec3) + (y : Vec3) = 0 := by
    apply ofLp_injective (p := 2)
    rwa [ofLp_add, ofLp_zero, ← dotProduct_self_eq_zero]
  have hneg : (x : Vec3) = -(y : Vec3) := eq_neg_of_add_eq_zero_left hxy
  have hyn : ‖(y : Vec3)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  change dist (x : Vec3) (y : Vec3) < 1 at h
  have hd : -(y : Vec3) - y = -((y : Vec3) + y) := by abel
  rw [dist_eq_norm, hneg, hd, norm_neg, ← two_smul ℝ (y : Vec3), norm_smul,
    Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), hyn] at h
  norm_num at h

/-- The accumulated transport through the first `k` steps of the samples. -/
def sphereTransportMatrix (x : ℕ → R³) : ℕ → M₃
  | 0 => 1
  | k + 1 => spherePairRotationMatrix (x k) (x (k + 1)) * sphereTransportMatrix x k

/-- The product of the reflection pairs is in the rotation group. -/
theorem sphereTransportMatrix_mem_specialOrthogonal (x : ℕ → R³) (n : ℕ)
    (hx : ∀ j < n, x j ⬝ᵥ x j = 1)
    (hstep : ∀ j < n, (x j + x (j + 1)) ⬝ᵥ (x j + x (j + 1)) ≠ 0) :
    sphereTransportMatrix x n ∈ SO₃ := by
  induction n with
  | zero => exact (SO₃).one_mem
  | succ n ih =>
    exact (SO₃).mul_mem
      (spherePairRotationMatrix_mem_specialOrthogonal (hx n (Nat.lt_succ_self n))
        (hstep n (Nat.lt_succ_self n)))
      (ih (fun j hj ↦ hx j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)))

/-- The accumulated transport sends the first sample to the last. -/
theorem sphereTransportMatrix_mulVec (x : ℕ → R³) (n : ℕ)
    (hx : ∀ j ≤ n, x j ⬝ᵥ x j = 1)
    (hstep : ∀ j < n, (x j + x (j + 1)) ⬝ᵥ (x j + x (j + 1)) ≠ 0) :
    sphereTransportMatrix x n *ᵥ x 0 = x n := by
  induction n with
  | zero => simp [sphereTransportMatrix]
  | succ n ih =>
    rw [sphereTransportMatrix, ← mulVec_mulVec,
      ih (fun j hj ↦ hx j (Nat.le_succ_of_le hj)) (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))]
    exact spherePairRotationMatrix_mulVec (hx n n.le_succ) (hx (n + 1) le_rfl)
      (hstep n n.lt_succ_self)

/-- A constant sample path gives the identity transport. -/
theorem sphereTransportMatrix_eq_one_of_eq_const (x : ℕ → R³) (n : ℕ)
    (hx : x 0 ⬝ᵥ x 0 = 1) (hs : ∀ j ≤ n, x j = x 0) :
    sphereTransportMatrix x n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sphereTransportMatrix, hs n n.le_succ, hs (n + 1) le_rfl,
      spherePairRotationMatrix_self hx, one_mul, ih (fun j hj ↦ hs j (Nat.le_succ_of_le hj))]

/-- The finite product is smooth in any smooth family of non-antipodal
samples. -/
theorem contDiffOn_sphereTransportMatrix {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {S : Set A} {m : ℕ∞ω} (x : ℕ → A → R³) (n : ℕ)
    (hx : ∀ j ≤ n, ContDiffOn ℝ m (x j) S)
    (hstep : ∀ j < n, ∀ q ∈ S, (x j q + x (j + 1) q) ⬝ᵥ (x j q + x (j + 1) q) ≠ 0) :
    ContDiffOn ℝ m (fun q ↦ sphereTransportMatrix (fun j ↦ x j q) n) S := by
  induction n with
  | zero => exact contDiffOn_const
  | succ n ih =>
    have hp := contDiffOn_spherePairRotationMatrix.comp ((hx n n.le_succ).prodMk (hx (n + 1) le_rfl))
      (fun q hq ↦ hstep n n.lt_succ_self q hq)
    exact hp.mul
      (ih (fun j hj ↦ hx j (Nat.le_succ_of_le hj)) (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)))

/-- The finite product is continuous for continuous samples, including on
the compactified parameter domain. -/
theorem continuous_sphereTransportMatrix {K : Type*} [TopologicalSpace K]
    (x : ℕ → K → R³) (n : ℕ) (hx : ∀ j ≤ n, Continuous (x j))
    (hstep : ∀ j < n, ∀ q, (x j q + x (j + 1) q) ⬝ᵥ (x j q + x (j + 1) q) ≠ 0) :
    Continuous (fun q ↦ sphereTransportMatrix (fun j ↦ x j q) n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hp := (contDiffOn_spherePairRotationMatrix (n := 0)).continuousOn.comp_continuous
      ((hx n n.le_succ).prodMk (hx (n + 1) le_rfl)) (fun q ↦ hstep n n.lt_succ_self q)
    exact hp.mul
      (ih (fun j hj ↦ hx j (Nat.le_succ_of_le hj)) (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)))

open Floer

/-- A subdivision point of the unit interval. The positive subdivision has
`n + 1` steps. -/
def sphereTransportSubdivision (n j : ℕ) : ChordInterval :=
  chordParameter ((j : ℝ) / (n + 1 : ℝ))

theorem sphereTransportSubdivision_val {n j : ℕ} (hj : j ≤ n + 1) :
    (sphereTransportSubdivision n j : ℝ) = (j : ℝ) / (n + 1 : ℝ) := by
  have h : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  change (chordParameter ((j : ℝ) / (n + 1 : ℝ)) : ℝ) = _
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one
    ⟨div_nonneg (Nat.cast_nonneg j) h.le, (div_le_one h).2 (by exact_mod_cast hj)⟩)

theorem sphereTransportSubdivision_zero (n : ℕ) :
    sphereTransportSubdivision n 0 = chordStart := by
  apply Subtype.ext
  rw [sphereTransportSubdivision_val (Nat.zero_le _), Nat.cast_zero, zero_div]

theorem sphereTransportSubdivision_last (n : ℕ) :
    sphereTransportSubdivision n (n + 1) = chordFinish := by
  apply Subtype.ext
  rw [sphereTransportSubdivision_val (le_refl _), Nat.cast_add, Nat.cast_one, div_self (by positivity)]

/-- Uniform subdivision of a compact homotopy into non-antipodal steps.
The interval variable is compactified before forming this homotopy. -/
theorem exists_sphereTransportSubdivision {K : Type*} [MetricSpace K] [CompactSpace K]
    (f : C(ChordInterval × K, UnitSphere)) :
    ∃ n : ℕ, ∀ j < n + 1, ∀ q,
      dist (f (sphereTransportSubdivision n j, q))
        (f (sphereTransportSubdivision n (j + 1), q)) < 1 := by
  have hf := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨η, hη, hclose⟩ := Metric.uniformContinuous_iff.1 hf 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  refine ⟨n, fun j hj q ↦ hclose ?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  change dist (sphereTransportSubdivision n j : ℝ) (sphereTransportSubdivision n (j + 1) : ℝ) < η
  rw [sphereTransportSubdivision_val (Nat.le_of_lt hj),
    sphereTransportSubdivision_val (Nat.succ_le_of_lt hj), Real.dist_eq, Nat.cast_succ,
    ← sub_div]
  have he : (j : ℝ) - ((j : ℝ) + 1) = -1 := by ring
  rw [he, abs_div, abs_neg, abs_one, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ))]
  exact hn

end JainFirst.Floer.V4
