module

public import JainFirst.StripCompactnessRescaling
public import JainFirst.CompactnessG3dSubsequence
import all JainFirst.StripCompactnessRescaling
import Mathlib.Analysis.Complex.Convex

/-!
# Finite concentration on the whole strip

The closed-source Hofer argument and finite-concentration theorem apply on the complete
strip, including both boundary lines. A uniform small-energy mean-value estimate supplies
the concentration threshold. The extracted maps converge locally uniformly away from the
finite concentration set and have compact-subset bounds on their full within derivatives.

The mean-value estimate for the embedded strip maps is an explicit analytic premise.
Its instantiation for time-dependent manifold data, C¹ extraction, removal at the excluded
points, and the extraction of further translated levels are not claimed here.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.StripCompactness

private theorem convex_complexStrip : Convex ℝ complexStrip :=
  (convex_halfSpace_im_ge (0 : ℝ)).inter (convex_halfSpace_im_le (1 : ℝ))

private theorem uniqueDiffOn_complexStrip : UniqueDiffOn ℝ complexStrip := by
  apply uniqueDiffOn_convex convex_complexStrip
  let U : Set ℂ := {z | z.im ∈ Ioo (0 : ℝ) 1}
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  have hUS : U ⊆ complexStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hz : Complex.I / 2 ∈ U := by norm_num [U]
  exact ⟨Complex.I / 2, interior_mono hUS (by rwa [hU.interior_eq])⟩

/-- A uniform image-local mean-value estimate gives finite concentration on the entire
closed strip. Both boundary and interior concentration points are included in `Z`.
The conclusion controls compact sets and therefore permits energy to escape along the ends. -/
theorem exists_strip_subseq_off_finset_of_meanValue
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set W} (hK : IsCompact K) {u : ℕ → ℂ → W}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) complexStrip)
    (huK : ∀ n, MapsTo (u n) complexStrip K)
    {e : ℕ → ℂ → ℝ} {A η δ B R : ℝ}
    (he : ∀ n z, z ∈ complexStrip → 0 ≤ e n z)
    (hint : ∀ n, IntegrableOn (e n) complexStrip)
    (hA : ∀ n, ∫ z in complexStrip, e n z ≤ A)
    (hη : 0 < η) (hδ : 0 < δ) (hB : 0 < B) (hR : 0 < R)
    (hmv : ∀ n, ∀ x ∈ complexStrip, ∀ r ∈ Ioo 0 R,
      MapsTo (u n) (ball x r ∩ complexStrip) (ball (u n x) η) →
      (∫ z in ball x r ∩ complexStrip, e n z) < δ →
      r ^ 2 * ‖fderivWithin ℝ (u n) complexStrip x‖ ^ 2 ≤
        B * ∫ z in ball x r ∩ complexStrip, e n z) :
    ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → W),
      StrictMono σ ∧ ↑Z ⊆ complexStrip ∧
      Z.card * min δ ((η / 3) ^ 2 / B) ≤ A ∧
      (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
        min δ ((η / 3) ^ 2 / B) ≤ ∫ y in ball z r ∩ complexStrip, e (σ n) y) ∧
      ContinuousOn v (complexStrip \ ↑Z) ∧ MapsTo v (complexStrip \ ↑Z) K ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (σ n)) v atTop (complexStrip \ ↑Z) ∧
      ∀ C, IsCompact C → C ⊆ complexStrip \ ↑Z →
        ∃ D, ∀ n, ∀ z ∈ C, ‖fderivWithin ℝ (u (σ n)) complexStrip z‖ ≤ D := by
  apply exists_locallyUniformlyOn_subseq_off_finset_of_concentration
    isClosed_complexStrip convex_complexStrip uniqueDiffOn_complexStrip hK hu huK
    (lt_min hδ (div_pos (pow_pos (div_pos hη (by norm_num)) 2) hB)) he hint hA
  intro σ _ z x hz _ hlim hblow r hr
  exact eventually_area_ge_of_fderivWithin_tendsto_atTop
    isClosed_complexStrip convex_complexStrip uniqueDiffOn_complexStrip
    (fun n ↦ hu (σ n)) (fun n ↦ he (σ n)) (fun n ↦ hint (σ n))
    hη hB hR (fun n ↦ hmv (σ n)) hz hlim hblow r hr

end JainFirst.StripCompactness
