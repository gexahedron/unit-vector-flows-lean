module

public import JainFirst.Native.BlockC2MeanValue
public import TauCeti.Analysis.Hofer
import all JainFirst.StripCompactnessConcentration
import all JainFirst.StripCompactnessRescaling

/-!
# Small native energy controls the entire block strip gradient

The image-local mean-value inequality is promoted to a global gradient bound
by Hofer's lemma on the complete closed strip. The target image condition is
proved from the actual derivative on a relative convex ball. No global bound
on that derivative is assumed, and both source edges are included.

The result is a compactness input. Turning small oscillation into a zero-energy
strip still requires the transverse-chart Stokes and end-cut argument.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.StripCompactness
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

/-- Sufficiently small native energy bounds the full actual ambient derivative everywhere
on the closed strip. The constants are uniform over all native endpoint chords and classes. -/
theorem exists_block_small_energy_gradient_bound (t : ℝ) :
    ∃ δ > 0, ∃ C > 0, ∀ {input output : Chord t}
      (u : NativeInterface.Strip input output), u.energy < δ →
      ∀ z ∈ complexStrip,
        ‖fderivWithin ℝ (blockAmbient ∘ u.complexMap) complexStrip z‖ ^ 2 ≤ C * u.energy := by
  obtain ⟨η, hη, δ₀, hδ₀, B, hB, hmean⟩ := exists_block_strip_meanValue t
  let δ := min δ₀ (η ^ 2 / (32 * B))
  refine ⟨δ, lt_min hδ₀ (div_pos (pow_pos hη 2) (by positivity)),
    1024 * B, by positivity, ?_⟩
  intro input output u hE z hz
  let V := blockAmbient ∘ u.complexMap
  let D := ‖fderivWithin ℝ V complexStrip z‖
  have hEnonneg : 0 ≤ u.energy := u.energy_nonneg
  by_cases hDzero : D = 0
  · change D ^ 2 ≤ _
    rw [hDzero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (by positivity) hEnonneg
  have hD : 0 < D := (norm_nonneg _).lt_of_ne' hDzero
  have : CompleteSpace complexStrip := isClosed_complexStrip.completeSpace_coe
  have hV : ContDiffOn ℝ 1 V complexStrip :=
    (contMDiffOn_iff_contDiffOn.1
      (blockAmbient_smooth.comp_contMDiffOn u.complexMap_smooth)).of_le (by simp)
  let ϕ : complexStrip → ℝ := fun x ↦ ‖fderivWithin ℝ V complexStrip x.val‖
  have hϕ : Continuous ϕ :=
    (hV.continuousOn_fderivWithin uniqueDiffOn_complexStrip le_rfl).norm.domRestrict
  obtain ⟨ρ, hρ, c, hρle, _, hbudget, hmax⟩ :=
    hofer_of_continuousOn_closedBall (⟨z, hz⟩ : complexStrip)
      (by norm_num : (0 : ℝ) < 1 / 16) hϕ.continuousOn
      (fun _ _ ↦ norm_nonneg _)
  let M := ϕ c
  have hM : 0 < M := by
    have hb : (1 / 16 : ℝ) * D ≤ ρ * M := hbudget
    exact pos_of_mul_pos_right ((mul_pos (by norm_num) hD).trans_le hb) hρ.le
  let a := min (ρ / 2) (η / (4 * M))
  have ha : 0 < a := lt_min (half_pos hρ) (div_pos hη (by positivity))
  have haρ : a ≤ ρ := (min_le_left _ _).trans (by linarith)
  have haquarter : a < 1 / 4 := by
    have hleft : a ≤ ρ / 2 := min_le_left _ _
    linarith
  have hMa : 2 * M * a ≤ η / 2 := by
    have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M)).1
      (min_le_right (ρ / 2) (η / (4 * M)))
    change a * (4 * M) ≤ η at hh
    nlinarith
  let Q := closedBall c.val a ∩ complexStrip
  have hQ : Convex ℝ Q := (convex_closedBall _ _).inter convex_complexStrip
  have hder (y : ℂ) (hy : y ∈ Q) :
      ‖fderivWithin ℝ V complexStrip y‖ ≤ 2 * M := by
    apply hmax ⟨y, hy.2⟩
    change dist c.val y ≤ ρ
    rw [dist_comm]
    exact (mem_closedBall.1 hy.1).trans haρ
  have hmap : MapsTo u.complexMap (ball c.val a ∩ complexStrip)
      (blockAmbient ⁻¹' ball (blockAmbient (u.complexMap c.val)) η) := by
    intro y hy
    have hdist : dist (V y) (V c.val) ≤ (2 * M) * dist y c.val := by
      simpa only [dist_eq_norm] using hQ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := V) (f' := fderivWithin ℝ V complexStrip)
        (fun (q : ℂ) (hq : q ∈ Q) ↦ (hV.differentiableOn_one q hq.2).hasFDerivWithinAt
          |>.mono inter_subset_right) hder
        ⟨mem_closedBall_self ha.le, c.property⟩ ⟨ball_subset_closedBall hy.1, hy.2⟩
    change dist (V y) (V c.val) < η
    exact hdist.trans_lt ((mul_le_mul_of_nonneg_left (mem_ball.1 hy.1).le
      (by positivity : 0 ≤ 2 * M)).trans_lt (hMa.trans_lt (half_lt_self hη)))
  have hlocal : (∫ w in ball c.val a ∩ complexStrip, u.complexDensity w) ≤ u.energy :=
    footprint_energy_le u _
  have hm : a ^ 2 * M ^ 2 ≤ B * u.energy := by
    have h := hmean u c.property ha haquarter hmap
      (hlocal.trans_lt (hE.trans_le (min_le_left _ _)))
    exact h.trans (mul_le_mul_of_nonneg_left hlocal hB.le)
  change D ^ 2 ≤ 1024 * B * u.energy
  rcases le_total (ρ / 2) (η / (4 * M)) with hleft | hright
  · have haeq : a = ρ / 2 := min_eq_left hleft
    have hb : (1 / 16 : ℝ) * D ≤ ρ * M := hbudget
    have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16) hD.le)
      hb 2
    rw [haeq] at hm
    nlinarith
  · have haeq : a = η / (4 * M) := min_eq_right hright
    have hprod : a * M = η / 4 := by rw [haeq]; field_simp [hM.ne']
    have hsmall : 32 * B * u.energy < η ^ 2 := by
      have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 32 * B)).1
        (hE.trans_le (min_le_right _ _))
      nlinarith
    have hηsq : 0 < η ^ 2 := pow_pos hη 2
    rw [← mul_pow, hprod] at hm
    nlinarith

end JainFirst.Native.Slice.Block
