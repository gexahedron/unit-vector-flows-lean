module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckComparableGeometryPacking
import all JainFirst.StripCompactnessRescaling
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A candidate comparable chart uses exactly the affine coordinate
change on actual original source points. Compact good parts of its
limiting chart fit inside some fixed old regular compact test.
The old exceptional points and closed boundary line are null. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open StableExtraction StripCompactness Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

/-- Exact affine coordinate change from a proposed native chart back to
the original old chart, valid for both signs in each chart. -/
theorem comparable_affine_readback_in_old_chart
    (a b : ℂ) {r : ℝ} (hr : r ≠ 0) (s : ℝ) (z : ℂ) :
    planeRescale a r (planeRescale ((b-a)/(r : ℂ)) (s/r) z) =
      planeRescale b s z := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  simp only [planeRescale,Complex.real_smul,Complex.ofReal_div]
  field_simp
  ring

/-- A nonzero comparable affine limit is reversible, with the exact
reciprocal signed scale and inverse finite coordinate. -/
theorem comparable_affine_limit_reverse
    {a b : ℕ → ℂ} {r s : ℕ → ℝ} (hr : ∀ n, r n ≠ 0) (hs : ∀ n, s n ≠ 0)
    {q : ℂ} {ratio : ℝ} (hRatio : ratio ≠ 0)
    (hPt : Tendsto (fun n ↦ (b n-a n)/(r n : ℂ)) atTop (𝓝 q))
    (hScale : Tendsto (fun n ↦ s n/r n) atTop (𝓝 ratio)) :
    Tendsto (fun n ↦ (a n-b n)/(s n : ℂ)) atTop (𝓝 (-q/(ratio : ℂ))) ∧
    Tendsto (fun n ↦ r n/s n) atTop (𝓝 ratio⁻¹) := by
  have hRC : (ratio : ℂ) ≠ 0 := by exact_mod_cast hRatio
  constructor
  · refine (hPt.neg.div hScale.ofReal hRC).congr fun n ↦ ?_
    change (-((b n-a n)/(r n : ℂ)))/((s n/r n : ℝ) : ℂ) = _
    rw [Complex.ofReal_div]
    have hrC : (r n : ℂ) ≠ 0 := by exact_mod_cast hr n
    have hsC : (s n : ℂ) ≠ 0 := by exact_mod_cast hs n
    field_simp
    ring
  · exact (hScale.inv₀ hRatio).congr fun n ↦ inv_div _ _

/-- Uniform convergence of the actual relative affine readback on every
bounded test is enough to put every compact good part into a single
fixed old position compactly inside the old regular region. -/
theorem comparable_affine_compact_test_in_old_regular_window
    {q : ℂ} {ratio : ℝ} {qₙ : ℕ → ℂ} {ratioₙ : ℕ → ℝ}
    (hq : Tendsto qₙ atTop (𝓝 q)) (hr : Tendsto ratioₙ atTop (𝓝 ratio))
    {T O : Set ℂ} (hT : IsCompact T) (hO : IsOpen O)
    (hGood : MapsTo (planeRescale q ratio) T O) :
    ∃ A : Set ℂ, IsCompact A ∧ A ⊆ O ∧
      ∀ᶠ n in atTop, MapsTo (planeRescale (qₙ n) (ratioₙ n)) T A := by
  have hF : Continuous (planeRescale q ratio) := by
    unfold planeRescale
    fun_prop
  obtain ⟨δ,hδ,hA⟩ := (hT.image hF).exists_cthickening_subset_open hO (mapsTo_iff_image_subset.1 hGood)
  obtain ⟨R,hR⟩ := hT.isBounded.subset_closedBall (0 : ℂ)
  let B := |R|+1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  refine ⟨cthickening δ (planeRescale q ratio '' T),(hT.image hF).cthickening,hA,?_⟩
  filter_upwards [hq.eventually (ball_mem_nhds q (by positivity : 0 < δ/2)),
    hr.eventually (ball_mem_nhds ratio (by positivity : 0 < δ/(2*B)))]
    with n hqn hrn z hz
  apply mem_cthickening_of_dist_le _ (planeRescale q ratio z) _ _
    (mem_image_of_mem _ hz)
  rw [dist_eq_norm] at hqn
  rw [Real.dist_eq] at hrn
  rw [dist_eq_norm]
  have hNorm : ‖z‖ ≤ B := (mem_closedBall_zero_iff.mp (hR hz)).trans
    ((le_abs_self R).trans (by dsimp [B]; linarith))
  have hIdent : planeRescale (qₙ n) (ratioₙ n) z - planeRescale q ratio z =
      (qₙ n-q) + ((ratioₙ n-ratio : ℝ) : ℂ)*z := by
    simp only [planeRescale,Complex.real_smul,Complex.ofReal_sub]
    ring
  rw [hIdent]
  calc
    _ ≤ ‖qₙ n-q‖ + ‖((ratioₙ n-ratio : ℝ) : ℂ)*z‖ := norm_add_le _ _
    _ = ‖qₙ n-q‖ + |ratioₙ n-ratio| * ‖z‖ := by rw [norm_mul,norm_real,Real.norm_eq_abs]
    _ ≤ δ/2 + (δ/(2*B))*B := add_le_add hqn.le
      (mul_le_mul hrn.le hNorm (norm_nonneg _) (by positivity))
    _ = δ := by field_simp; ring

/-- For either actual native source geometry, the discarded boundary
line and the finite exceptional set are null; the rest is open. -/
theorem native_residual_old_good_domain
    {S : Set ℂ} (hS : S = univ ∨ S = boundaryHalfPlane) (Z : Finset ℂ) :
    IsOpen (interior S \ (Z : Set ℂ)) ∧
      (volume : Measure ℂ) (S \ (interior S \ (Z : Set ℂ))) = 0 := by
  refine ⟨isOpen_interior.sdiff Z.finite_toSet.isClosed,?_⟩
  have hZ : (volume : Measure ℂ) (Z : Set ℂ) = 0 := Z.measure_zero _
  rcases hS with rfl | rfl
  · simpa only [interior_univ,sdiff_sdiff_right_self,univ_inter] using hZ
  · have hHalf : (volume : Measure ℂ) (boundaryHalfPlane \ interior boundaryHalfPlane) = 0 := by
      apply measure_mono_null _ volume_setOf_im_eq_zero
      intro z hz
      change z.im = 0
      have hz₀ : 0 ≤ z.im := hz.1
      have hn := hz.2
      rw [show boundaryHalfPlane = {w : ℂ | 0 ≤ w.im} from rfl,interior_setOfPred_le_im] at hn
      exact le_antisymm (le_of_not_gt hn) hz₀
    have hSub : (boundaryHalfPlane \ (interior boundaryHalfPlane \ (Z : Set ℂ))) ⊆
        (boundaryHalfPlane \ interior boundaryHalfPlane) ∪ (Z : Set ℂ) := by
      intro z hz
      by_cases h : z ∈ interior boundaryHalfPlane
      · exact Or.inr (not_not.mp (fun hn ↦ hz.2 ⟨h,hn⟩))
      · exact Or.inl ⟨hz.1,h⟩
    exact measure_mono_null hSub (measure_union_null hHalf hZ)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.comparable_affine_readback_in_old_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.comparable_affine_readback_in_old_chart

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.comparable_affine_limit_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.comparable_affine_limit_reverse

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.comparable_affine_compact_test_in_old_regular_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.comparable_affine_compact_test_in_old_regular_window

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_residual_old_good_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_residual_old_good_domain
