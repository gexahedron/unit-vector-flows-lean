module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-! Finite-kernel algebra for the exact marked augmentation. -/

public noncomputable section

open Function

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option maxHeartbeats 550000

theorem roundTorusMovingHemisphereDiscProd_bijective_of_ker_trace
    {X Y R : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup R] [Module ℝ R] (a : X →ₗ[ℝ] Y) (e : X →ₗ[ℝ] R)
    [FiniteDimensional ℝ a.ker] [FiniteDimensional ℝ R]
    (hrank : Module.finrank ℝ a.ker = Module.finrank ℝ R) (hS : Surjective a)
    (hE : ∀ r : R, ∃ x : X, a x = 0 ∧ e x = r) : Bijective (a.prod e) := by
  let b : a.ker →ₗ[ℝ] R := e.comp a.ker.subtype
  have hb : Surjective b := by
    intro z
    obtain ⟨x, hx, he⟩ := hE z
    exact ⟨⟨x, hx⟩, he⟩
  have hBi : Injective b := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := b) hrank).2 hb
  constructor
  · intro x z h
    have h₁ : a (x - z) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.fst h)
    have h₂ : e (x - z) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Prod.snd h)
    have h₃ : b (⟨x - z, h₁⟩ : a.ker) = b 0 := h₂.trans b.map_zero.symm
    exact sub_eq_zero.mp (congrArg Subtype.val (hBi h₃))
  · intro y
    obtain ⟨x, hx⟩ := hS y.1
    obtain ⟨k, hk⟩ := hb (y.2 - e x)
    refine ⟨x + k.val, ?_⟩
    change (a (x + k.val), e (x + k.val)) = y
    apply Prod.ext
    · change a (x + k.val) = y.1
      rw [map_add, hx, show a k.val = 0 from k.property, add_zero]
    · change e (x + k.val) = y.2
      rw [map_add, show e k.val = y.2 - e x from hk]
      abel

end JainFirst.NativeInterface.V2
