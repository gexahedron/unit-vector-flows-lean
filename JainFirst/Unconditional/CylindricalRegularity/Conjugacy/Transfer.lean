module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# Surjectivity transfer through a dense intertwining (package X5, step C4)

Two bounded operators `T : X → Y`, `S : X' → Y`: if `T` is onto, `S` has closed range and a bounded onto
`m : Y → Y` sends `T k` into the range of `S` for every `k` of a set whose span is dense, then `S` is onto.
The second lemma supplies `m`: multiplication of `Lᵖ` by an essentially bounded operator field with an
essentially bounded pointwise inverse is onto.
-/

@[expose] public noncomputable section

open Function MeasureTheory
open scoped ENNReal

namespace JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false

section Abstract

variable {X X' Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Surjectivity transfer.** -/
theorem surjective_of_denseSpan_intertwining (T : X →L[ℝ] Y) (S : X' →L[ℝ] Y) (m : Y →L[ℝ] Y)
    (hT : Surjective T) (hm : Surjective m) (hS : IsClosed (Set.range S))
    (K : Set X) (hK : (Submodule.span ℝ K).topologicalClosure = ⊤)
    (h : ∀ k ∈ K, m (T k) ∈ Set.range S) : Surjective S := by
  let R : Submodule ℝ Y := LinearMap.range (S : X' →ₗ[ℝ] Y)
  let P : Submodule ℝ X := R.comap ((m.comp T : X →L[ℝ] Y) : X →ₗ[ℝ] Y)
  have hR : (R : Set Y) = Set.range S := LinearMap.coe_range _
  have hP : IsClosed (P : Set X) := by
    change IsClosed ((m.comp T) ⁻¹' (R : Set Y))
    rw [hR]
    exact hS.preimage (m.comp T).continuous
  have hKP : Submodule.span ℝ K ≤ P := Submodule.span_le.2 fun k hk ↦ by
    change m (T k) ∈ (R : Set Y)
    rw [hR]
    exact h k hk
  have htop : (⊤ : Submodule ℝ X) ≤ P := by
    rw [← hK]
    exact Submodule.topologicalClosure_minimal _ hKP hP
  intro y
  obtain ⟨y', rfl⟩ := hm y
  obtain ⟨x, rfl⟩ := hT y'
  have hx : m (T x) ∈ (R : Set Y) := htop Submodule.mem_top
  rwa [hR] at hx

/-- The same transfer with the closed range supplied by a Fredholm property. -/
theorem surjective_of_denseSpan_intertwining_of_isFredholm (T : X →L[ℝ] Y) (S : X' →L[ℝ] Y)
    (m : Y →L[ℝ] Y) (hT : Surjective T) (hm : Surjective m) (hS : S.IsFredholm)
    (K : Set X) (hK : (Submodule.span ℝ K).topologicalClosure = ⊤)
    (h : ∀ k ∈ K, m (T k) ∈ Set.range S) : Surjective S :=
  surjective_of_denseSpan_intertwining T S m hT hm hS.isClosed_range K hK h

end Abstract

section Gauge

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Multiplication by an essentially bounded operator field with an essentially bounded pointwise right
inverse is onto. -/
theorem surjective_operatorMultiplication_of_rightInverse (G G' : Lp (E →L[ℝ] E) ∞ μ)
    (h : ∀ᵐ z ∂μ, ∀ v, G z (G' z v) = v) :
    Surjective (Lp.operatorMultiplication p G) := by
  intro y
  refine ⟨Lp.operatorMultiplication p G' y, ?_⟩
  apply Lp.ext
  filter_upwards [Lp.operatorMultiplication_ae G (Lp.operatorMultiplication p G' y),
    Lp.operatorMultiplication_ae G' y, h] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-- Pointwise inverse fields cancel on `Lᵖ`. -/
theorem operatorMultiplication_cancel (G G' : Lp (E →L[ℝ] E) ∞ μ)
    (h : ∀ᵐ z ∂μ, ∀ v, G z (G' z v) = v) (x y : Lp E p μ)
    (hxy : (x : α → E) =ᵐ[μ] fun z ↦ G' z (y z)) :
    Lp.operatorMultiplication p G x = y := by
  apply Lp.ext
  filter_upwards [Lp.operatorMultiplication_ae G x, hxy, h] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃]

end Gauge

end JainFirst.Unconditional.CylindricalRegularity.Conjugacy
