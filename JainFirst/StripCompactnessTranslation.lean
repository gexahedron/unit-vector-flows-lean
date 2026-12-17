module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Normalizing translations by accumulated strip energy

An integrable strip density with positive total integral has a slice at any prescribed
intermediate energy. In particular, one can choose a half-energy slice for every member
of a sequence. This fixes translations without assuming that the sequence already has a
convergent translate. The selection does not assert compactness or exclude bubbling at
the selected slices.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace JainFirst.StripCompactness

/-- Accumulated energy is continuous in the cut parameter for any integrable real density. -/
theorem continuous_accumulated_energy {f : ℝ → ℝ} (hf : Integrable f) :
    Continuous (fun s ↦ ∫ x in Iic s, f x) := by
  have hcont := (hf.continuous_primitive 0).add_const (∫ x in Iic (0 : ℝ), f x)
  convert hcont using 1
  ext s
  have h := intervalIntegral.integral_Iic_sub_Iic
    (hf.integrableOn (s := Iic (0 : ℝ))) (hf.integrableOn (s := Iic s))
  linarith

/-- Every intermediate accumulated energy is attained. Positivity of the density is not
needed: continuity and the two improper-integral limits suffice. -/
theorem exists_accumulated_energy_cut {f : ℝ → ℝ} (hf : Integrable f)
    {η : ℝ} (hη : 0 < η) (hηtotal : η < ∫ x, f x) :
    ∃ s : ℝ, (∫ x in Iic s, f x) = η := by
  have hleft : Tendsto (fun s : ℝ ↦ ∫ x in Iic s, f x) atBot (𝓝 0) :=
    tendsto_integral_Iic_zero tendsto_id
  have hcover := aecover_Iic (μ := volume)
    (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have hright : Tendsto (fun s : ℝ ↦ ∫ x in Iic s, f x) atTop (𝓝 (∫ x, f x)) :=
    hcover.integral_tendsto_of_countably_generated hf
  obtain ⟨a, ha⟩ := (hleft.eventually (gt_mem_nhds hη)).exists
  obtain ⟨b, hb⟩ := (hright.eventually (lt_mem_nhds hηtotal)).exists
  exact intermediate_value_univ a b (continuous_accumulated_energy hf) ⟨ha.le, hb.le⟩

/-- An integrable density on a strip has a cut carrying exactly the prescribed energy on
its left. The complementary right half carries the difference from the total. -/
theorem exists_strip_energy_cut {e : ℝ × ℝ → ℝ}
    (he : IntegrableOn e ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1))
    {η : ℝ} (hη : 0 < η)
    (hηtotal : η < ∫ z in (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, e z) :
    ∃ s : ℝ,
      (∫ z in Iic s ×ˢ Icc (0 : ℝ) 1, e z) = η ∧
      (∫ z in Ioi s ×ˢ Icc (0 : ℝ) 1, e z) =
        (∫ z in (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, e z) - η := by
  have he' : Integrable e (volume.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ] using he
  let f (s : ℝ) := ∫ t in Icc (0 : ℝ) 1, e (s, t)
  have hf : Integrable f := he'.integral_prod_left
  have htotal : (∫ z in (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, e z) = ∫ s, f s := by
    simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      using integral_prod e he'
  obtain ⟨s, hs⟩ := exists_accumulated_energy_cut hf hη (htotal ▸ hηtotal)
  have hsub (U : Set ℝ) : U ×ˢ Icc (0 : ℝ) 1 ⊆ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (subset_univ _) Subset.rfl
  have hcut (U : Set ℝ) : (∫ z in U ×ˢ Icc (0 : ℝ) 1, e z) = ∫ s in U, f s := by
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod e (by
      rw [← Measure.volume_eq_prod]
      exact he.mono_set (hsub U))
  refine ⟨s, (hcut _).trans hs, ?_⟩
  have hsum := intervalIntegral.integral_Iic_add_Ioi
    (hf.integrableOn (s := Iic s)) (hf.integrableOn (s := Ioi s))
  rw [hcut, htotal]
  linarith

/-- A positive-energy sequence admits simultaneous half-energy normalizations, one real
translation parameter for each strip. Existence of a subsequential limit is not presumed. -/
theorem exists_half_energy_shifts {e : ℕ → ℝ × ℝ → ℝ}
    (he : ∀ n, IntegrableOn (e n) ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hpos : ∀ n, 0 < ∫ z in (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, e n z) :
    ∃ shift : ℕ → ℝ, ∀ n,
      (∫ z in Iic (shift n) ×ˢ Icc (0 : ℝ) 1, e n z) =
        (∫ z in (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, e n z) / 2 ∧
      (∫ z in Ioi (shift n) ×ˢ Icc (0 : ℝ) 1, e n z) =
        (∫ z in (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, e n z) / 2 := by
  have h (n : ℕ) : ∃ s : ℝ,
      (∫ z in Iic s ×ˢ Icc (0 : ℝ) 1, e n z) =
        (∫ z in (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, e n z) / 2 ∧
      (∫ z in Ioi s ×ˢ Icc (0 : ℝ) 1, e n z) =
        (∫ z in (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, e n z) / 2 := by
    obtain ⟨s, hs, hs'⟩ := exists_strip_energy_cut (he n)
      (half_pos (hpos n)) (half_lt_self (hpos n))
    exact ⟨s, hs, by linarith⟩
  choose shift hshift using h
  exact ⟨shift, hshift⟩

end JainFirst.StripCompactness
