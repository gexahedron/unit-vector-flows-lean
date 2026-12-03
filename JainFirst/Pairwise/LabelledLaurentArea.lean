module

public import JainFirst.StripCompactnessRelativeCyclesCore
public import JainFirst.Pairwise.DiscreteLaurentCounts

/-!
# Area bounds from a labelled integer degree

Agreement between area and an integer degree on each individual relative
group gives the same agreement on closed labelled classes. Equal-end energy
differences therefore have an affine integer description, without any
comparison with Fredholm indices. Bounded correction terms suffice for
continuation families as well as ordinary strips.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.LabelledLaurentArea

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

variable {ι : Type} [Fintype ι] {X : TopCat.{0}} (L : ι → Set X)
    (j₀ : ι) (hX : (Cₛ X).ExactAt 1)
    (area : PolygonClass X L →+ ℝ) (degree : PolygonClass X L →+ ℤ) (period : ℝ)
    (hlabel : ∀ j (B : ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2)),
      area (PolygonClass.disc L j B) = period * (degree (PolygonClass.disc L j B) : ℝ))

include j₀ hX hlabel

/-- Normalization on individual labels determines area on every closed labelled class. -/
theorem area_eq_of_boundary_zero (a : PolygonClass X L)
    (ha : PolygonClass.boundary L a = 0) : area a = period * (degree a : ℝ) := by
  obtain ⟨z, hz⟩ := StripCompactness.exists_disc_sum_of_boundary_eq_zero L j₀ hX a ha
  rw [hz, map_sum, map_sum]
  simp only [hlabel, Int.cast_sum, Finset.mul_sum]

/-- Equal complete end chains give the integer area difference directly. -/
theorem area_sub_of_boundary_eq (a b : PolygonClass X L)
    (h : PolygonClass.boundary L a = PolygonClass.boundary L b) :
    area a - area b = period * ((degree a - degree b : ℤ) : ℝ) := by
  have hz : PolygonClass.boundary L (a - b) = 0 := by rw [map_sub, h, sub_self]
  simpa only [map_sub] using area_eq_of_boundary_zero L j₀ hX area degree period hlabel (a - b) hz

variable {A : Type*} (classes : A → PolygonClass X L) (energy : A → ℝ)

/-- Choosing one actual member gives an affine energy formula on a fixed-end fibre. -/
theorem energy_eq_degree_add_offset (a₀ : A)
    (hend : ∀ a, PolygonClass.boundary L (classes a) = PolygonClass.boundary L (classes a₀))
    (he : ∀ a, energy a - energy a₀ = area (classes a) - area (classes a₀)) :
    ∃ C : ℝ, ∀ a, energy a = period * (degree (classes a) : ℝ) + C := by
  refine ⟨energy a₀ - period * (degree (classes a₀) : ℝ), fun a ↦ ?_⟩
  have h := area_sub_of_boundary_eq L j₀ hX area degree period hlabel
    (classes a) (classes a₀) (hend a)
  rw [← he a, Int.cast_sub] at h
  linarith

/-- The empty fibre requires no reference member; every fixed-end fibre still
admits one affine upper bound. -/
theorem exists_energy_degree_bound
    (hend : ∀ a b, PolygonClass.boundary L (classes a) = PolygonClass.boundary L (classes b))
    (he : ∀ a b, energy a - energy b = area (classes a) - area (classes b)) :
    ∃ C : ℝ, ∀ a, energy a ≤ period * (degree (classes a) : ℝ) + C := by
  cases isEmpty_or_nonempty A with
  | inl h =>
    let := h
    exact ⟨0, fun a ↦ isEmptyElim a⟩
  | inr h =>
    let a₀ := Classical.choice h
    obtain ⟨C, hC⟩ := energy_eq_degree_add_offset L j₀ hX area degree period hlabel
      classes energy a₀ (fun a ↦ hend a a₀) (fun a ↦ he a a₀)
    exact ⟨C, fun a ↦ (hC a).le⟩

/-- Uniformly bounded curvature or collar corrections give the same support
control; the correction need not be constant on the family. -/
theorem energy_degree_bound_of_bounded_correction
    (a₀ : PolygonClass X L) (C : ℝ)
    (hend : ∀ a, PolygonClass.boundary L (classes a) = PolygonClass.boundary L a₀)
    (he : ∀ a, energy a ≤ area (classes a) + C) :
    ∃ C' : ℝ, ∀ a, energy a ≤ period * (degree (classes a) : ℝ) + C' := by
  refine ⟨area a₀ - period * (degree a₀ : ℝ) + C, fun a ↦ ?_⟩
  have h := area_sub_of_boundary_eq L j₀ hX area degree period hlabel
    (classes a) a₀ (hend a)
  rw [Int.cast_sub] at h
  linarith [he a]

/-- Energy-bounded compactness supplies precisely the support needed by the
complete Laurent count, with no total-finiteness or Fredholm-index assumption. -/
theorem degree_support_of_equal_ends (hperiod : 0 < period)
    (hend : ∀ a b, PolygonClass.boundary L (classes a) = PolygonClass.boundary L (classes b))
    (he : ∀ a b, energy a - energy b = area (classes a) - area (classes b))
    (hnonneg : ∀ a, 0 ≤ energy a)
    (hfinite : ∀ B : ℝ, {a | energy a ≤ B}.Finite) :
    BddBelow (range (fun a ↦ degree (classes a))) ∧
      ∀ n : ℤ, {a | degree (classes a) = n}.Finite := by
  obtain ⟨C, hC⟩ := exists_energy_degree_bound L j₀ hX area degree period hlabel
    classes energy hend he
  exact DiscreteLaurentCounts.degree_support_of_energy _ energy period C
    hperiod hnonneg hC hfinite

end JainFirst.Pairwise.LabelledLaurentArea
