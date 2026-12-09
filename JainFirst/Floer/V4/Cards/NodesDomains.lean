module

public import JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.Polygon
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coordinates for free boundary nodes

Squared angle coordinates cover the angle-zero face as well as the interior of the marked
domain space. Thus smooth domain dependence can be applied to arbitrary convergent domain
sequences without assuming that the output angle is strictly positive.
-/

public noncomputable section

open Filter Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.PolygonDomain

/-- An open side of a marked disc contains no puncture. -/
theorem side_subset_surface {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    d.side i ⊆ d.surface := by
  rintro z ⟨t, ht, rfl⟩
  refine ⟨?_, ?_⟩
  · apply sphere_subset_closedBall
    rw [mem_sphere_zero_iff_norm, Complex.norm_exp, Complex.mul_re]
    simp
  · rintro ⟨j, hj⟩
    have he : Circle.exp t = Circle.exp (d.angle j) :=
      Subtype.ext hj.symm
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte, mem_Ioo] at ht
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp he
      have hj₀ := d.ordered.monotone (Fin.zero_le j)
      have hj₁ := d.ordered.monotone (Fin.le_last j)
      have hi₀ : i = 0 := Fin.ext hi
      rw [hi₀] at ht
      have hm₀ : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
      have hm₁ : (m : ℝ) < 0 := by nlinarith [Real.pi_pos]
      have : (-1 : ℤ) < m := by exact_mod_cast hm₀
      have : m < (0 : ℤ) := by exact_mod_cast hm₁
      omega
    · simp only [hi, ↓reduceIte, mem_Ioo] at ht
      let p : Fin (n + 1) := ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
      have ht₀ : 0 ≤ t := (d.angle_nonneg p).trans ht.1.le
      have ht₁ : t < 2 * Real.pi := ht.2.trans (d.angle_lt i)
      have heq : t = d.angle j :=
        Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
          ⟨ht₀, ht₁⟩ ⟨d.angle_nonneg j, d.angle_lt j⟩ he
      have hp : p < j := d.ordered.lt_iff_lt.mp (heq ▸ ht.1)
      have hj : j < i := d.ordered.lt_iff_lt.mp (heq ▸ ht.2)
      have : p.val < j.val := hp
      have : j.val < i.val := hj
      dsimp [p] at *
      omega

end JainFirst.Floer.PolygonDomain

namespace JainFirst.Floer.V4

/-- The open set of squared coordinates which give strictly ordered puncture angles. -/
def nodeAngleSet (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {a | (∀ i, a i ^ 2 < 2 * Real.pi) ∧ StrictMono (fun i ↦ a i ^ 2)}

/-- Squaring imposes nonnegativity; all remaining angle constraints are open. -/
theorem isOpen_nodeAngleSet (n : ℕ) : IsOpen (nodeAngleSet n) := by
  have h₁ : IsOpen {a : Fin (n + 1) → ℝ | ∀ i, a i ^ 2 < 2 * Real.pi} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt ((continuous_apply i).pow 2) continuous_const
  have h₂ : IsOpen {a : Fin (n + 1) → ℝ | StrictMono (fun i ↦ a i ^ 2)} := by
    change IsOpen {a : Fin (n + 1) → ℝ | ∀ i j, i < j → a i ^ 2 < a j ^ 2}
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦
        isOpen_lt ((continuous_apply i).pow 2) ((continuous_apply j).pow 2)
  exact h₁.inter h₂

/-- Extend squared angle coordinates by a fixed fallback outside their open domain. -/
def nodeDomainFamily {n : ℕ} (d : PolygonDomain n) (a : Fin (n + 1) → ℝ) :
    PolygonDomain n := by
  classical
  exact if h : a ∈ nodeAngleSet n then
    ⟨fun i ↦ a i ^ 2, fun i ↦ sq_nonneg _, h.1, h.2⟩ else d

/-- On the coordinate domain the family has its specified squared angles. -/
theorem nodeDomainFamily_angle {n : ℕ} (d : PolygonDomain n)
    {a : Fin (n + 1) → ℝ} (ha : a ∈ nodeAngleSet n) :
    (nodeDomainFamily d a).angle = fun i ↦ a i ^ 2 := by
  simp [nodeDomainFamily, ha]

/-- The family is smooth on its open coordinate domain, including zero angles. -/
theorem nodeDomainFamily_smooth {n : ℕ} (d : PolygonDomain n) :
    ContDiffOn ℝ ∞ (fun a ↦ (nodeDomainFamily d a).angle) (nodeAngleSet n) := by
  apply (show ContDiff ℝ ∞ (fun a : Fin (n + 1) → ℝ ↦ fun i ↦ a i ^ 2) from
    contDiff_pi.mpr fun i ↦ (contDiff_apply ℝ (fun _ ↦ ℝ) i).pow 2).contDiffOn.congr
  exact fun a ha ↦ nodeDomainFamily_angle d ha

/-- Every marked domain has canonical square-root coordinates. -/
theorem sqrt_angle_mem_nodeAngleSet {n : ℕ} (d : PolygonDomain n) :
    (fun i ↦ Real.sqrt (d.angle i)) ∈ nodeAngleSet n := by
  have h : (fun i ↦ Real.sqrt (d.angle i) ^ 2) = d.angle :=
    funext fun i ↦ Real.sq_sqrt (d.angle_nonneg i)
  constructor
  · intro i
    rw [Real.sq_sqrt (d.angle_nonneg i)]
    exact d.angle_lt i
  · simpa only [h] using d.ordered

/-- The square-root coordinates recover the original marked domain. -/
theorem nodeDomainFamily_sqrt {n : ℕ} (d e : PolygonDomain n) :
    nodeDomainFamily d (fun i ↦ Real.sqrt (e.angle i)) = e := by
  have h := nodeDomainFamily_angle d (sqrt_angle_mem_nodeAngleSet e)
  have ha : (nodeDomainFamily d (fun i ↦ Real.sqrt (e.angle i))).angle = e.angle :=
    h.trans (funext fun i ↦ Real.sq_sqrt (e.angle_nonneg i))
  have hinj : Function.Injective (PolygonDomain.angle (n := n)) := by
    rintro ⟨a, _, _, _⟩ ⟨b, _, _, _⟩ h
    cases h
    rfl
  exact hinj ha

end JainFirst.Floer.V4
