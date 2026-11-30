module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Topology.UnitInterval.Contractible

/-! # A continuous strip homotopy fixed at both end paths descends to a convex source -/

public noncomputable section

open Function Set Topology
open scoped Topology unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- The longitudinal coordinate and a homotopy coordinate pinched at both extreme slices. -/
def stripHomotopyBody : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ q.1 * (1 - q.1)}

theorem convex_stripHomotopyBody : Convex ℝ stripHomotopyBody := by
  intro x hx y hy a b ha hb hab
  change a * x.1 + b * y.1 ∈ Icc (0 : ℝ) 1 ∧
    0 ≤ a * x.2 + b * y.2 ∧
    a * x.2 + b * y.2 ≤ (a * x.1 + b * y.1) * (1 - (a * x.1 + b * y.1))
  have hx₁ : x.1 ∈ Icc (0 : ℝ) 1 := hx.1
  have hy₁ : y.1 ∈ Icc (0 : ℝ) 1 := hy.1
  have hp : 0 ≤ (a * b) * (x.1 - y.1) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  refine ⟨(convex_Icc 0 1) hx₁ hy₁ ha hb hab,
    add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
  calc
    _ ≤ a * (x.1 * (1 - x.1)) + b * (y.1 * (1 - y.1)) :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2 hb)
    _ ≤ a * (x.1 * (1 - x.1)) + b * (y.1 * (1 - y.1)) + (a * b) * (x.1 - y.1) ^ 2 :=
      le_add_of_nonneg_right hp
    _ = (a * x.1 + b * y.1) * (1 - (a * x.1 + b * y.1)) := by
      have h₁ : 1 - (a * x.1 + b * y.1) = a * (1 - x.1) + b * (1 - y.1) := by
        linarith only [hab]
      rw [h₁]
      calc
        _ = (a * x.1 + b * y.1) * (a * (1 - x.1) + b * (1 - y.1)) -
            (a + b - 1) * (a * (x.1 * (1 - x.1)) + b * (y.1 * (1 - y.1))) := by ring
        _ = _ := by rw [hab, sub_self, zero_mul, sub_zero]

/-- The pinched homotopy domain includes the transverse time interval. -/
abbrev StripHomotopySource := stripHomotopyBody × unitInterval

private instance : ContractibleSpace stripHomotopyBody :=
  convex_stripHomotopyBody.contractibleSpace ⟨(0, 0), by
    change (0 : ℝ) ∈ Icc 0 1 ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0 * (1 - 0)
    simp⟩

instance : ContractibleSpace StripHomotopySource := inferInstance

/-- The two horizontal faces remain distinct as labels. -/
def stripHomotopySide (i : Fin 2) : Set StripHomotopySource :=
  {q | q.2 = if i = 0 then 0 else 1}

private def stripHomotopySideEquiv (i : Fin 2) : stripHomotopySide i ≃ₜ stripHomotopyBody where
  toFun q := q.val.1
  invFun s := ⟨(s, if i = 0 then 0 else 1), rfl⟩
  left_inv q := Subtype.ext (Prod.ext rfl q.property.symm)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

instance (i : Fin 2) : ContractibleSpace (stripHomotopySide i) :=
  (stripHomotopySideEquiv i).contractibleSpace

/-- This source projection leaves each vertical time path intact and identifies
the homotopy parameter at both ends of the length interval. -/
def pinchStripHomotopy :
    C(unitInterval × (unitInterval × unitInterval), StripHomotopySource) :=
  ⟨fun q ↦ (⟨((q.2.1 : ℝ), (q.2.1 : ℝ) * (1 - (q.2.1 : ℝ)) * (q.1 : ℝ)),
      q.2.1.property, mul_nonneg (mul_nonneg q.2.1.property.1
        (sub_nonneg.2 q.2.1.property.2)) q.1.property.1,
      by
        have hs : 0 ≤ (q.2.1 : ℝ) * (1 - (q.2.1 : ℝ)) :=
          mul_nonneg q.2.1.property.1 (sub_nonneg.2 q.2.1.property.2)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left q.1.property.2 hs⟩, q.2.2), by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      fun_prop
    fun_prop⟩

theorem pinchStripHomotopy_surjective :
    Function.Surjective pinchStripHomotopy := by
  rintro ⟨⟨⟨s, r⟩, h⟩, t⟩
  change s ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ r ∧ r ≤ s * (1 - s) at h
  let l : unitInterval := ⟨s, h.1⟩
  by_cases hz : s * (1 - s) = 0
  · have hr : r = 0 := le_antisymm (hz ▸ h.2.2) h.2.1
    refine ⟨(0, l, t), Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl⟩
    change s * (1 - s) * (0 : ℝ) = r
    rw [mul_zero, hr]
  have hp : 0 < s * (1 - s) :=
    lt_of_le_of_ne (mul_nonneg h.1.1 (sub_nonneg.2 h.1.2)) (Ne.symm hz)
  let τ : unitInterval := ⟨r / (s * (1 - s)), div_nonneg h.2.1 hp.le, (div_le_one hp).2 h.2.2⟩
  refine ⟨(τ, l, t), Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl⟩
  change s * (1 - s) * (r / (s * (1 - s))) = r
  rw [← mul_div_assoc, mul_div_cancel_left₀ r hz]

/-- A genuine continuous strip homotopy with fixed end paths factors through
the pinched source. The two paths may depend on the transverse time. -/
theorem exists_pinchStripHomotopy_factor {M : Type*} [TopologicalSpace M]
    (H : C(unitInterval × (unitInterval × unitInterval), M))
    (g₀ g₁ : C(unitInterval, M))
    (h₀ : ∀ τ t, H (τ, 0, t) = g₀ t)
    (h₁ : ∀ τ t, H (τ, 1, t) = g₁ t) :
    ∃ F : C(StripHomotopySource, M), F.comp pinchStripHomotopy = H := by
  have hQ := IsQuotientMap.of_surjective_continuous pinchStripHomotopy_surjective
    pinchStripHomotopy.continuous
  have hFiber : Function.FactorsThrough H pinchStripHomotopy := by
    rintro ⟨τ, s, t⟩ ⟨τ', s', t'⟩ he
    have hs : s = s' := Subtype.ext (congrArg (fun q : StripHomotopySource ↦ q.1.val.1) he)
    have ht : t = t' := congrArg Prod.snd he
    subst s'
    subst t'
    by_cases hs₀ : (s : ℝ) = 0
    · have hx : s = 0 := Subtype.ext hs₀
      subst s
      exact (h₀ τ t).trans (h₀ τ' t).symm
    by_cases hs₁ : (s : ℝ) = 1
    · have hx : s = 1 := Subtype.ext hs₁
      subst s
      exact (h₁ τ t).trans (h₁ τ' t).symm
    have hz : (s : ℝ) * (1 - (s : ℝ)) ≠ 0 :=
      mul_ne_zero hs₀ (sub_ne_zero.2 (Ne.symm hs₁))
    have hτ : τ = τ' := Subtype.ext (mul_left_cancel₀ hz
      (congrArg (fun q : StripHomotopySource ↦ q.1.val.2) he))
    subst τ'
    rfl
  exact ⟨hQ.lift H hFiber, hQ.lift_comp H hFiber⟩

end JainFirst
