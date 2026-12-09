module

public import JainFirst.NativeInterface.V2.OneNodeNeckGeometry
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.OneNodeNeckGeometry
import Mathlib.Analysis.Real.Sqrt

/-! Uniform collar bounds and the transition annulus for the one-node cutoff. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.StableStrip

set_option backward.isDefEq.respectTransparency false

private abbrev triangleRadius : ℝ := stableEndRadius normalizedTriangle

private theorem triangleRadius_pos : 0 < triangleRadius := stableEndRadius_pos normalizedTriangle

/-- A closed support collar with room around the corresponding half-strip. -/
def oneNodeOuterCollar (i : Fin 3) : Set ℂ :=
  closedBall (normalizedTriangle.puncture i) (3 * triangleRadius) ∩ closedDisc

theorem oneNodeOuterCollar_isCompact (i : Fin 3) : IsCompact (oneNodeOuterCollar i) :=
  (isCompact_closedBall _ _).inter_right isClosed_closedBall

theorem oneNodeOuterCollar_dist_other_mark {i j : Fin 3} (hij : i ≠ j) {z : ℂ}
    (hz : z ∈ oneNodeOuterCollar i) : 3 * stableEndRadius normalizedTriangle <
      dist z (normalizedTriangle.puncture j) := by
  have hr := mem_closedBall.mp hz.1
  have htriangle := dist_triangle (normalizedTriangle.puncture i) z (normalizedTriangle.puncture j)
  rw [dist_comm (normalizedTriangle.puncture i) z] at htriangle
  linarith [stableEndRadius_chord normalizedTriangle hij]

theorem oneNodeOuterCollar_separated :
    Pairwise fun i j : Fin 3 ↦ Disjoint (oneNodeOuterCollar i) (oneNodeOuterCollar j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro z hi hj
  exact (not_lt_of_ge (mem_closedBall.mp hj.1)) (oneNodeOuterCollar_dist_other_mark hij hi)

theorem oneNodeStableEnd_mapsTo_outerCollar (i : Fin 3) :
    MapsTo (stableEndChart normalizedTriangle i).toFun (endHalfStrip (decide (i = 0)))
      (oneNodeOuterCollar i) := by
  intro q hq
  refine ⟨mem_closedBall.mpr ?_, ((stableEndChart normalizedTriangle i).mapsTo_surface hq).1⟩
  rw [dist_comm]
  exact (stableEndChart_dist normalizedTriangle i hq).trans (by linarith [triangleRadius_pos])

private theorem offset_mul_one_sub {z : ℂ} (h1 : z ≠ 1) :
    oneNodeCayleyOffset z * (1 - z) =
      ((a : ℂ) + I) * (z - normalizedTriangle.puncture 1) := by
  have hden : 1 - z ≠ 0 := sub_ne_zero.mpr h1.symm
  have ha : (a : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  rw [triangle_puncture_1]
  change (I * (1 + z) / (1 - z) - (a : ℂ)) * (1 - z) =
    ((a : ℂ) + I) * (z - ((a : ℂ) - I) / ((a : ℂ) + I))
  field_simp
  ring

private theorem offset_norm_mul {z : ℂ} (h1 : z ≠ 1) :
    ‖oneNodeCayleyOffset z‖ * ‖1 - z‖ =
      ‖(a : ℂ) + I‖ * dist z (normalizedTriangle.puncture 1) := by
  have h := congrArg norm (offset_mul_one_sub h1)
  rw [norm_mul, norm_mul, ← dist_eq_norm z (normalizedTriangle.puncture 1)] at h
  exact h

private theorem one_le_norm_a_add_I : 1 ≤ ‖(a : ℂ) + I‖ := by
  have h : ((a : ℂ) + I).im = 1 := by simp
  rw [← h]
  exact (le_abs_self _).trans (Complex.abs_im_le_norm _)

private theorem norm_one_sub_le_two {z : ℂ} (hz : z ∈ closedDisc) : ‖1 - z‖ ≤ 2 := by
  have h := norm_sub_le (1 : ℂ) z
  rw [norm_one] at h
  linarith [mem_closedBall_zero_iff.1 hz]

private theorem dist_root_node_le_two {z : ℂ} (hz : z ∈ closedDisc) :
    dist z (normalizedTriangle.puncture 1) ≤ 2 := by
  have h := dist_triangle z 0 (normalizedTriangle.puncture 1)
  rw [dist_zero_right, dist_zero_left, mem_sphere_zero_iff_norm.1
    (normalizedTriangle.puncture_mem_discBoundary 1)] at h
  linarith [mem_closedBall_zero_iff.1 hz]

/-- The root external collar stays a fixed positive distance from zero in the
centered upper-half-plane coordinate, even up to the output puncture. -/
theorem oneNodeRootCollar_offset_lower {i : Fin 3} (hi : i ≠ 1) {z : ℂ}
    (hz : z ∈ oneNodeOuterCollar i) (h1 : z ≠ 1) :
    3 * stableEndRadius normalizedTriangle / 2 ≤ ‖oneNodeCayleyOffset z‖ := by
  have hlow := oneNodeOuterCollar_dist_other_mark hi hz
  have hprod := offset_norm_mul h1
  have hcmp := mul_le_mul_of_nonneg_right one_le_norm_a_add_I
    (dist_nonneg (x := z) (y := normalizedTriangle.puncture 1))
  have hupper := mul_le_mul_of_nonneg_left (norm_one_sub_le_two hz.2)
    (norm_nonneg (oneNodeCayleyOffset z))
  nlinarith only [hlow, hprod, hcmp, hupper]

private theorem childCollar_ne_one {i : Fin 3} (hi : i ≠ 0) {z : ℂ}
    (hz : z ∈ oneNodeOuterCollar i) : z ≠ 1 := by
  intro h
  have hdist := oneNodeOuterCollar_dist_other_mark hi hz
  rw [triangle_puncture_0, h, dist_self] at hdist
  linarith [triangleRadius_pos]

/-- A fixed finite Cayley offset bound for both external child collars. -/
theorem oneNodeChildCollar_offset_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 3), i ≠ 0 → ∀ z ∈ oneNodeOuterCollar i,
      ‖oneNodeCayleyOffset z‖ ≤ C := by
  refine ⟨2 * ‖(a : ℂ) + I‖ / (3 * triangleRadius), ?_, ?_⟩
  · positivity [triangleRadius_pos, one_le_norm_a_add_I]
  · intro i hi z hz
    have hlow := oneNodeOuterCollar_dist_other_mark hi hz
    rw [triangle_puncture_0, dist_comm, dist_eq_norm] at hlow
    have hprod := offset_norm_mul (childCollar_ne_one hi hz)
    have hl := mul_le_mul_of_nonneg_left hlow.le (norm_nonneg (oneNodeCayleyOffset z))
    have hu := mul_le_mul_of_nonneg_left (dist_root_node_le_two hz.2) (norm_nonneg ((a : ℂ) + I))
    apply (le_div_iff₀ (by positivity [triangleRadius_pos])).2
    nlinarith only [hl, hprod, hu]

theorem oneNodeRootEnd_offset_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ (i : Fin 3), i ≠ 1 →
      ∀ q ∈ endHalfStrip (decide (i = 0)),
        c ≤ ‖oneNodeCayleyOffset ((stableEndChart normalizedTriangle i).toFun q)‖ := by
  refine ⟨3 * triangleRadius / 2, by positivity [triangleRadius_pos], ?_⟩
  intro i hi q hq
  exact oneNodeRootCollar_offset_lower hi (oneNodeStableEnd_mapsTo_outerCollar i hq)
    (contour_ne_one ((stableEndChart normalizedTriangle i).mapsTo_surface hq))

theorem oneNodeChildEnd_offset_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 3), i ≠ 0 →
      ∀ q ∈ endHalfStrip (decide (i = 0)),
        ‖oneNodeCayleyOffset ((stableEndChart normalizedTriangle i).toFun q)‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := oneNodeChildCollar_offset_upper
  exact ⟨C, hC, fun i hi _ hq ↦ h i hi _ (oneNodeStableEnd_mapsTo_outerCollar i hq)⟩

private theorem child_image_collar_ne_one (s : ℝ) (hs : 0 < s) {i : Fin 3} (hi : i ≠ 0)
    {z : ℂ} (hz : z ∈ oneNodeOuterCollar i) : (oneNodeChildGauge s hs).toFun z ≠ 1 := by
  intro h
  exact childCollar_ne_one hi hz ((oneNodeChildGauge s hs).inverse.1.injOn hz.2
    (show (1 : ℂ) ∈ closedDisc by simp) (h.trans (childGauge_one s hs).symm))

/-- The external supports lie on strict opposite plateaus of the square-root
neck cutoff for a positive range of sewing scales. -/
theorem oneNodeOuterCollars_neckPlateaus (B : ℝ) (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s (hs : 0 < s), s < ε →
      (∀ (i : Fin 3), i ≠ 1 → ∀ z ∈ oneNodeOuterCollar i, z ≠ 1 →
        B * Real.sqrt s < ‖oneNodeCayleyOffset z‖) ∧
      (∀ (i : Fin 3), i ≠ 0 → ∀ z ∈ oneNodeOuterCollar i,
        ‖oneNodeCayleyOffset ((oneNodeChildGauge s hs).toFun z)‖ < Real.sqrt s) := by
  obtain ⟨C, hC, hbound⟩ := oneNodeChildCollar_offset_upper
  let c : ℝ := 3 * triangleRadius / 2
  have hc : 0 < c := by positivity [triangleRadius_pos]
  refine ⟨min ((c / B) ^ 2) ((1 / (C + 1)) ^ 2), by positivity, ?_⟩
  intro s hs hsmall
  have hroot : Real.sqrt s < c / B :=
    (Real.sqrt_lt hs.le (by positivity)).2 (hsmall.trans_le (min_le_left _ _))
  have hroot' : B * Real.sqrt s < c := by
    rw [mul_comm]
    exact (lt_div_iff₀ hB).1 hroot
  have hchild : Real.sqrt s < 1 / (C + 1) :=
    (Real.sqrt_lt hs.le (by positivity)).2 (hsmall.trans_le (min_le_right _ _))
  have hmul := (lt_div_iff₀ (by positivity : 0 < C + 1)).1 hchild
  have hsqrt := Real.sqrt_pos.mpr hs
  have hsq := Real.sq_sqrt hs.le
  constructor
  · intro i hi z hz h1
    exact hroot'.trans_le (oneNodeRootCollar_offset_lower hi hz h1)
  · intro i hi z hz
    rw [oneNodeChildGauge_offset s hs hz.2 (childCollar_ne_one hi hz), norm_mul, norm_real,
      Real.norm_eq_abs, abs_of_pos hs]
    have hmul' : Real.sqrt s * C < 1 := by nlinarith only [hmul, hsqrt]
    have hsmall' := mul_lt_mul_of_pos_left hmul' hsqrt
    calc
      s * ‖oneNodeCayleyOffset z‖ ≤ s * C := mul_le_mul_of_nonneg_left (hbound i hi z hz) hs.le
      _ = Real.sqrt s ^ 2 * C := by rw [hsq]
      _ < Real.sqrt s := by simpa only [pow_two, mul_assoc, mul_one] using hsmall'

/-- Enlarged root supports and transported child supports are disjoint
together with their closures for small positive sewing scales. -/
theorem oneNodeOuterCollars_separated_after_sewing :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s (hs : 0 < s), s < ε → ∀ (i j : Fin 3),
      i ≠ 1 → j ≠ 0 →
      Disjoint (oneNodeOuterCollar i) ((oneNodeChildGauge s hs).toFun '' oneNodeOuterCollar j) := by
  obtain ⟨ε, hε, h⟩ := oneNodeOuterCollars_neckPlateaus 2 (by norm_num)
  refine ⟨ε, hε, ?_⟩
  intro s hs hsmall i j hi hj
  rw [Set.disjoint_left]
  rintro _ hz ⟨w, hw, rfl⟩
  have hroot := (h s hs hsmall).1 i hi _ hz (child_image_collar_ne_one s hs hj hw)
  have hchild := (h s hs hsmall).2 j hj w hw
  linarith [Real.sqrt_nonneg s]

/-- The square-root cutoff's two potential supports lie in the actual component
images. Its transition annulus lies in the common thin neck. -/
theorem oneNodeSewing_neckCutoff_supports {O : Type} (X Y : Fin 3 → O) (B : ℝ) (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (u : SewingParameters 1 0), SewingPositive u →
      oneNodeScale (u.1 0) < ε → ∀ z ∈ (oneNodeParentDomain u).surface,
      (Real.sqrt (oneNodeScale (u.1 0)) ≤ ‖oneNodeCayleyOffset z‖ →
        z ∈ oneNodeSewingPatchImage X Y 0 u) ∧
      (‖oneNodeCayleyOffset z‖ ≤ B * Real.sqrt (oneNodeScale (u.1 0)) →
        z ∈ oneNodeSewingPatchImage X Y 1 u) ∧
      (Real.sqrt (oneNodeScale (u.1 0)) ≤ ‖oneNodeCayleyOffset z‖ →
        ‖oneNodeCayleyOffset z‖ ≤ B * Real.sqrt (oneNodeScale (u.1 0)) →
        z ∈ oneNodeNeckOverlap u) := by
  refine ⟨min ((1 / (2 * separation)) ^ 2) ((separation / (2 * B)) ^ 2),
    by positivity [separation_pos], ?_⟩
  intro u hu hsmall z hz
  let s := scaleAt u
  have hs : 0 < s := scaleAt_pos hu
  have hroot : Real.sqrt s < 1 / (2 * separation) :=
    (Real.sqrt_lt hs.le (by positivity [separation_pos])).2 (hsmall.trans_le (min_le_left _ _))
  have hchild : Real.sqrt s < separation / (2 * B) :=
    (Real.sqrt_lt hs.le (by positivity [separation_pos])).2 (hsmall.trans_le (min_le_right _ _))
  have hR : 2 * separation * s < Real.sqrt s := by
    have hmul := (lt_div_iff₀ (by positivity [separation_pos] : 0 < 2 * separation)).1 hroot
    have hmul' := mul_lt_mul_of_pos_left hmul (Real.sqrt_pos.mpr hs)
    calc
      2 * separation * s = Real.sqrt s ^ 2 * (2 * separation) := by rw [Real.sq_sqrt hs.le]; ring
      _ < Real.sqrt s := by simpa only [pow_two, mul_assoc, mul_one] using hmul'
  have hC' := (lt_div_iff₀ (by positivity : 0 < 2 * B)).1 hchild
  have hC : B * Real.sqrt s < separation / 2 := by nlinarith only [hC']
  have hr (h : Real.sqrt s ≤ ‖oneNodeCayleyOffset z‖) :
      z ∈ oneNodeSewingPatchImage X Y 0 u :=
    (rootImage_iff X Y hu).mpr ⟨hz, hR.trans_le h⟩
  have hc (h : ‖oneNodeCayleyOffset z‖ ≤ B * Real.sqrt s) :
      z ∈ oneNodeSewingPatchImage X Y 1 u :=
    (childImage_iff X Y hu).mpr ⟨hz, h.trans_lt hC⟩
  refine ⟨hr, hc, fun hlo hhi ↦ ?_⟩
  rw [← oneNodeSewingPatch_overlap X Y hu]
  exact ⟨hr hlo, hc hhi⟩

/-- The entire transition band lies arbitrarily deep in the root input
and child output ends in their centered Cayley coordinates. -/
theorem oneNodeChildGauge_neckBand (B ρ R : ℝ) (hB : 0 < B) (hρ : 0 < ρ) (hR : 0 < R) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s (hs : 0 < s), s < ε → ∀ z ∈ closedDisc, z ≠ 1 →
      Real.sqrt s ≤ ‖oneNodeCayleyOffset ((oneNodeChildGauge s hs).toFun z)‖ →
      ‖oneNodeCayleyOffset ((oneNodeChildGauge s hs).toFun z)‖ ≤ B * Real.sqrt s →
      ‖oneNodeCayleyOffset ((oneNodeChildGauge s hs).toFun z)‖ < ρ ∧
        R < ‖oneNodeCayleyOffset z‖ := by
  refine ⟨min ((ρ / B) ^ 2) ((1 / R) ^ 2), by positivity, ?_⟩
  intro s hs hsmall z hz h1 hlo hhi
  have hroot : Real.sqrt s < ρ / B :=
    (Real.sqrt_lt hs.le (by positivity)).2 (hsmall.trans_le (min_le_left _ _))
  have hchild : Real.sqrt s < 1 / R :=
    (Real.sqrt_lt hs.le (by positivity)).2 (hsmall.trans_le (min_le_right _ _))
  refine ⟨hhi.trans_lt ?_, ?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ hB).1 hroot
  · rw [oneNodeChildGauge_offset s hs hz h1, norm_mul, norm_real,
      Real.norm_eq_abs, abs_of_pos hs] at hlo
    have hmul := (lt_div_iff₀ hR).1 hchild
    have hmul' := mul_lt_mul_of_pos_left hmul (Real.sqrt_pos.mpr hs)
    have hsmall' : s * R < Real.sqrt s := by
      simpa only [← mul_assoc, ← pow_two, Real.sq_sqrt hs.le, mul_one] using hmul'
    exact lt_of_mul_lt_mul_left (hsmall'.trans_le hlo) hs.le

end JainFirst.NativeInterface.V2
