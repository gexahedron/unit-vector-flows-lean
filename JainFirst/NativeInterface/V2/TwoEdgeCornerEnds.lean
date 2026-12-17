module

public import JainFirst.NativeInterface.V2.TwoEdgeCornerPatches
public import JainFirst.NativeInterface.V2.OneNodeInheritedEnds
import all JainFirst.NativeInterface.V2.TwoEdgeCornerPatches
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeSecondInput
import all JainFirst.NativeInterface.V2.OneNodeCollarSupports
import all JainFirst.NativeInterface.V2.OneNodeNeckGeometry
import all JainFirst.NativeInterface.V2.QuadrilateralReflection
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.Floer.StableStripEnds
import all JainFirst.Floer.UnaryStripCharts

/-!
The five external ends use fixed half-strips on the three triangle
components. A fixed translation places each end in its thin collar and
inside a single cut-chart image for the whole positive parameter space.
-/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ComplexConjugate ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.TwoEdgeCorner

open Floer Floer.StableStrip Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false

private def cutShift (out : Bool) (r : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  q + (if out then -r else r, 0)

private theorem cutShift_mem {out : Bool} {r : ℝ} (hr : 0 ≤ r) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip out) : cutShift out r q ∈ endHalfStrip out := by
  cases out
  · exact ⟨add_nonneg hq.1 hr, by simpa [cutShift] using hq.2⟩
  · refine ⟨?_, by simpa [cutShift] using hq.2⟩
    change q.1 + -r ≤ 0
    linarith [show q.1 ≤ 0 from hq.1]

private theorem cutShift_interior {out : Bool} {r : ℝ} (hr : 0 ≤ r) {q : ℝ × ℝ}
    (hq : q ∈ interior (endHalfStrip out)) : cutShift out r q ∈ interior (endHalfStrip out) := by
  rw [mem_interior_endHalfStrip_iff] at hq ⊢
  cases out
  · exact ⟨add_pos_of_pos_of_nonneg hq.1 hr, by simpa [cutShift] using hq.2⟩
  · refine ⟨?_, by simpa [cutShift] using hq.2⟩
    change q.1 + -r < 0
    linarith [show q.1 < 0 from hq.1]

private theorem stableEndChart_cutShift {n : ℕ} (d : Domain n) (i : Fin (n + 1))
    (r : ℝ) (q : ℝ × ℝ) :
    (stableEndChart d i).toFun (cutShift (decide (i = 0)) r q) =
      endFun (d.puncture i) (stableEndCutoff d + r) (decide (i = 0)) q := by
  rw [stableEndChart_apply, endFun_eq, shiftedStripChart_apply]
  cases h : decide (i = 0)
  · simp only [cutShift, rectifiedPair, Bool.false_eq_true, ↓reduceIte, Prod.fst_add, Prod.snd_add,
      add_zero]
    rw [show q.1 + r + stableEndCutoff d = q.1 + (stableEndCutoff d + r) by ring]
  · simp only [cutShift, rectifiedPair, Prod.fst_add, Prod.snd_add, add_zero, ite_true]
    rw [show -(q.1 + -r) + stableEndCutoff d = -q.1 + (stableEndCutoff d + r) by ring]

private def deeperStableEnd {n : ℕ} (d : Domain n) (i : Fin (n + 1)) (r : ℝ) (hr : 0 ≤ r) :
    StripLikeEnd d i := by
  let A := stableEndChart d i
  let out : Bool := decide (i = 0)
  let g := cutShift out r
  have hg : ContDiff ℝ ∞ g := contDiff_id.add contDiff_const
  have gmem : MapsTo g (endHalfStrip out) (endHalfStrip out) := fun _ ↦ cutShift_mem hr
  refine
    { toFun := A.toFun ∘ g
      smooth := A.smooth.comp hg.contDiffOn gmem
      inj := A.inj.comp (fun _ _ _ _ h ↦ add_right_cancel h) gmem
      boundary := ?_
      mapsTo_surface := A.mapsTo_surface.comp gmem
      mapsTo_interior := fun _ h ↦ A.mapsTo_interior _ (cutShift_interior hr h)
      conformal := ?_
      tendsTo_puncture := ?_
      neighborhood := ?_ }
  · intro q hq ht
    exact A.boundary _ (gmem hq) (by simpa [g, cutShift] using ht)
  · intro q hq
    have hq' := cutShift_interior hr hq
    have hA := (A.smooth.contDiffAt (mem_interior_iff_mem_nhds.mp hq')).differentiableAt (by simp)
    have hderiv : HasFDerivAt g (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
      (hasFDerivAt_id q).add_const _
    have hc := hA.hasFDerivAt.comp q hderiv
    change fderiv ℝ (A.toFun ∘ g) q (0, 1) = I * fderiv ℝ (A.toFun ∘ g) q (1, 0)
    rw [hc.fderiv, ContinuousLinearMap.comp_id]
    exact A.conformal _ hq'
  · change TendstoUniformlyOn (fun s t ↦ (stableEndChart d i).toFun (cutShift out r (s, t))) _ _ _
    simp only [out, stableEndChart_cutShift]
    exact endFun_tendsto (puncture_norm d i) _ _
  · change (fun q ↦ (stableEndChart d i).toFun (cutShift out r q)) '' _ ∈ _
    simp only [out, stableEndChart_cutShift]
    exact endFun_neighborhood d i _

private def externalZone (i : Fin 3) : Set ℂ :=
  ![{z | 2 * separation < leftRadius z}, {z | leftRadius z < separation / 8},
    {z | rightRadius z < separation / 8}] i

private theorem puncture_ne_one {i : Fin 3} (hi : i ≠ 0) :
    normalizedTriangle.puncture i ≠ 1 := by
  rw [← triangle_puncture_0]
  exact (Floer.V4.polygonDomain_puncture_injective normalizedTriangle).ne hi

private theorem output_zone :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ normalizedTriangle.surface,
      dist z (normalizedTriangle.puncture 0) < ε → 2 * separation < leftRadius z := by
  let d := dist (1 : ℂ) (normalizedTriangle.puncture 1)
  have hd : 0 < d := dist_pos.mpr (puncture_ne_one (i := 1) (by decide)).symm
  have hsep : 0 < 4 * separation := by positivity [separation_pos]
  refine ⟨min (d / 2) (d / (4 * separation)), lt_min (half_pos hd) (div_pos hd hsep), ?_⟩
  intro z hz hnear
  rw [triangle_puncture_0] at hnear
  have hnear₁ := hnear.trans_le (min_le_left _ _)
  have hnear₂ := (lt_div_iff₀ hsep).mp (hnear.trans_le (min_le_right _ _))
  have htri : d ≤ dist z 1 + dist z (normalizedTriangle.puncture 1) := by
    rw [dist_comm z 1]
    exact dist_triangle 1 z (normalizedTriangle.puncture 1)
  have hfar : d / 2 < dist z (normalizedTriangle.puncture 1) := by linarith
  have h := offset_norm_mul (contour_ne_one hz)
  change leftRadius z * ‖1 - z‖ = _ at h
  rw [← dist_eq_norm (1 : ℂ) z, dist_comm (1 : ℂ) z] at h
  have hmul := mul_le_mul_of_nonneg_right one_le_norm_a_add_I
    (dist_nonneg (x := z) (y := normalizedTriangle.puncture 1))
  by_contra! hsmall
  have hcap := mul_le_mul_of_nonneg_right hsmall (dist_nonneg (x := z) (y := (1 : ℂ)))
  simp only [one_mul] at hmul
  linarith only [hnear₂, hfar, h, hmul, hcap]

private theorem externalZone_nhdsWithin (i : Fin 3) :
    externalZone i ∈ 𝓝[normalizedTriangle.surface] (normalizedTriangle.puncture i) := by
  fin_cases i
  · obtain ⟨ε, hε, h⟩ := output_zone
    exact Metric.mem_nhdsWithin_iff.mpr ⟨ε, hε, fun _ hz ↦ h _ hz.2 (mem_ball.mp hz.1)⟩
  · have hc : ContinuousAt leftRadius (normalizedTriangle.puncture 1) :=
      ((inverseCayley_continuousAt (puncture_ne_one (i := 1) (by decide))).sub continuousAt_const).norm
    have hzero : leftRadius (normalizedTriangle.puncture 1) = 0 := by
      rw [triangle_puncture_1, leftRadius_realCayley, sub_self, abs_zero]
    have hpos : leftRadius (normalizedTriangle.puncture 1) < separation / 8 := by
      rw [hzero]
      positivity [separation_pos]
    exact mem_nhdsWithin_of_mem_nhds (hc (Iio_mem_nhds hpos))
  · have hc : ContinuousAt rightRadius (normalizedTriangle.puncture 2) := by
      rw [show rightRadius = fun z ↦ ‖inverseCayley z - (b : ℂ)‖ from funext rightRadius_eq]
      exact ((inverseCayley_continuousAt (puncture_ne_one (i := 2) (by decide))).sub continuousAt_const).norm
    have hzero : rightRadius (normalizedTriangle.puncture 2) = 0 := by
      rw [triangle_puncture_2, rightRadius_realCayley, sub_self, abs_zero]
    have hpos : rightRadius (normalizedTriangle.puncture 2) < separation / 8 := by
      rw [hzero]
      positivity [separation_pos]
    exact mem_nhdsWithin_of_mem_nhds (hc (Iio_mem_nhds hpos))

private theorem exists_externalCutoff (i : Fin 3) :
    ∃ r : ℝ, 0 ≤ r ∧ MapsTo ((stableEndChart normalizedTriangle i).toFun ∘ cutShift (decide (i = 0)) r)
      (endHalfStrip (decide (i = 0))) (externalZone i) := by
  let A := stableEndChart normalizedTriangle i
  let out : Bool := decide (i = 0)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (externalZone_nhdsWithin i)
  have hnear := Metric.tendstoUniformlyOn_iff.mp A.tendsTo_puncture ε hε
  have hcomp (q : ℝ × ℝ) (hq : q ∈ endHalfStrip out)
      (hd : dist (normalizedTriangle.puncture i) (A.toFun q) < ε) : A.toFun q ∈ externalZone i :=
    hsub ⟨mem_ball.mpr (by simpa only [dist_comm] using hd), A.mapsTo_surface hq⟩
  change (∀ᶠ s in endFilter out, ∀ t ∈ Icc (0 : ℝ) 1,
    dist (normalizedTriangle.puncture i) (A.toFun (s, t)) < ε) at hnear
  change ∃ r : ℝ, 0 ≤ r ∧ MapsTo (A.toFun ∘ cutShift out r) (endHalfStrip out) (externalZone i)
  cases ho : out
  · rw [ho] at hnear
    obtain ⟨c, hc⟩ := eventually_atTop.mp hnear
    let r := max 0 c
    have hr : 0 ≤ r := le_max_left _ _
    refine ⟨r, hr, ?_⟩
    intro q hq
    have hq' : q ∈ endHalfStrip false := hq
    have hcut : c ≤ (cutShift false r q).1 := by
      change c ≤ q.1 + r
      exact (le_max_right 0 c).trans (le_add_of_nonneg_left hq'.1)
    have htime : (cutShift false r q).2 ∈ Icc (0 : ℝ) 1 := by simpa [cutShift] using hq'.2
    exact hcomp _ (ho.symm ▸ cutShift_mem hr hq') (hc _ hcut _ htime)
  · rw [ho] at hnear
    obtain ⟨c, hc⟩ := eventually_atBot.mp hnear
    let r := max 0 (-c)
    have hr : 0 ≤ r := le_max_left _ _
    refine ⟨r, hr, ?_⟩
    intro q hq
    have hq' : q ∈ endHalfStrip true := hq
    have hcut : (cutShift true r q).1 ≤ c := by
      change q.1 + -r ≤ c
      linarith [show q.1 ≤ 0 from hq'.1, le_max_right (0 : ℝ) (-c)]
    have htime : (cutShift true r q).2 ∈ Icc (0 : ℝ) 1 := by simpa [cutShift] using hq'.2
    exact hcomp _ (ho.symm ▸ cutShift_mem hr hq') (hc _ hcut _ htime)

/-- The fixed external chart on a triangle, shortened by a fixed length
translation. Its construction is independent of both gluing coordinates. -/
def externalComponentEnd (i : Fin 3) : StripLikeEnd normalizedTriangle i :=
  deeperStableEnd normalizedTriangle i (Classical.choose (exists_externalCutoff i))
    (Classical.choose_spec (exists_externalCutoff i)).1

private theorem externalComponentEnd_mapsTo_zone (i : Fin 3) :
    MapsTo (externalComponentEnd i).toFun (endHalfStrip (decide (i = 0))) (externalZone i) :=
  (Classical.choose_spec (exists_externalCutoff i)).2

private theorem externalComponentEnd_image_subset (i : Fin 3) :
    (externalComponentEnd i).toFun '' endHalfStrip (decide (i = 0)) ⊆
      (stableEndChart normalizedTriangle i).toFun '' endHalfStrip (decide (i = 0)) := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨_, cutShift_mem ((Classical.choose_spec (exists_externalCutoff i)).1) hq, rfl⟩

private theorem rightRadius_le_left_add (z : ℂ) : rightRadius z ≤ leftRadius z + separation := by
  rw [rightRadius_eq, leftRadius, realOffset]
  calc
    ‖inverseCayley z - (b : ℂ)‖ = ‖(inverseCayley z - (a : ℂ)) + ((a : ℂ) - (b : ℂ))‖ := by
      congr 1
      ring
    _ ≤ ‖inverseCayley z - (a : ℂ)‖ + ‖(a : ℂ) - (b : ℂ)‖ := norm_add_le _ _
    _ = ‖inverseCayley z - (a : ℂ)‖ + separation := by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr a_lt_b)]
      unfold separation
      ring

private theorem leftRadius_le_right_add (z : ℂ) : leftRadius z ≤ rightRadius z + separation := by
  rw [rightRadius_eq, leftRadius, realOffset]
  calc
    ‖inverseCayley z - (a : ℂ)‖ = ‖(inverseCayley z - (b : ℂ)) + ((b : ℂ) - (a : ℂ))‖ := by
      congr 1
      ring
    _ ≤ ‖inverseCayley z - (b : ℂ)‖ + ‖(b : ℂ) - (a : ℂ)‖ := norm_add_le _ _
    _ = ‖inverseCayley z - (b : ℂ)‖ + separation := by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr a_lt_b)]
      rfl

private theorem input_zone_bounds {i : Fin 3} (hi : i ≠ 0) {z : ℂ} (hz : z ∈ externalZone i) :
    leftRadius z < 2 * separation ∧ rightRadius z < 2 * separation ∧
      (leftRadius z ≤ separation / 8 ∨ rightRadius z ≤ separation / 8) := by
  fin_cases i
  · exact (hi rfl).elim
  · change leftRadius z < separation / 8 at hz
    exact ⟨by linarith [separation_pos], by linarith [rightRadius_le_left_add z, separation_pos], Or.inl hz.le⟩
  · change rightRadius z < separation / 8 at hz
    exact ⟨by linarith [leftRadius_le_right_add z, separation_pos], by linarith [separation_pos], Or.inr hz.le⟩

/-- The component carrying each of the five ordered persistent marks. -/
def externalVertex : Fin 5 → Fin 3 := ![0, 1, 1, 2, 2]

/-- The triangle marking corresponding to the persistent parent mark. -/
def externalMark : Fin 5 → Fin 3 := ![0, 1, 2, 1, 2]

private theorem externalMark_output (i : Fin 5) : externalMark i = 0 ↔ i = 0 := by
  fin_cases i <;> decide

private theorem externalMarks_ne_of_same_vertex {i j : Fin 5} (hij : i ≠ j)
    (hv : externalVertex i = externalVertex j) : externalMark i ≠ externalMark j :=
  (by decide : ∀ i j, i ≠ j → externalVertex i = externalVertex j → externalMark i ≠ externalMark j)
    i j hij hv

private theorem far_mem_rootThin {O : Type} (X Y Z : Fin 3 → O) {p : SewingParameters 2 0}
    (hp : SewingPositive p) {z : ℂ} (hz : z ∈ normalizedTriangle.surface)
    (hfar : 2 * separation < leftRadius z) : (p, z) ∈ (patch X Y Z 0).thin := by
  have hRfar : separation < rightRadius z := by linarith only [hfar, leftRadius_le_right_add z]
  have hL : (edgeParameter 0 p, z) ∈ rootRegion := by
    refine ⟨hz, ?_⟩
    change 2 * separation * |scale p 0| < leftRadius z
    rw [abs_of_pos (scale_pos hp 0)]
    linarith only [cut_lt_half p 0, hfar, separation_pos]
  have hR : (edgeParameter 1 p, conj z) ∈ rootRegion := by
    refine ⟨reflect_normalizedTriangle_surface hz, ?_⟩
    change 2 * separation * |scale p 1| < rightRadius z
    rw [abs_of_pos (scale_pos hp 1)]
    linarith only [cut_lt_half p 1, hRfar, separation_pos]
  exact ⟨⟨hL, hR⟩, Or.inr (Or.inr hfar.le)⟩

private theorem near_mem_childThin {q : SewingParameters 1 0} (hq : SewingPositive q)
    {z : ℂ} (hz : z ∈ normalizedTriangle.surface)
    (hcap : leftRadius z < 2 * separation)
    (hnear : leftRadius z ≤ separation / 8 ∨ rightRadius z ≤ separation / 8) :
    (q, z) ∈ childThin := by
  have hden : childDenominator (q, z) ≠ 0 :=
    add_I_ne_zero_of_im_nonneg (affine_im_nonneg a (scaleAt_pos hq).le
      (inverseCayley_im_nonneg hz.1 (contour_ne_one hz)))
  have hcut : |scaleAt q| * leftRadius z < separation / 2 := by
    rw [abs_of_pos (scaleAt_pos hq)]
    have hsmall := mul_lt_mul_of_pos_left hcap (scaleAt_pos hq)
    have hmed := mul_lt_mul_of_pos_left (scaleAt_lt q) (show 0 < 2 * separation by positivity [separation_pos])
    linarith only [hsmall, hmed]
  refine ⟨⟨hz, hcut, hden⟩, Or.inr ?_⟩
  rcases hnear with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa only [rightRadius_eq] using h)

private theorem zone_mem_leftThin {O : Type} (X Y Z : Fin 3 → O) {p : SewingParameters 2 0}
    (hp : SewingPositive p) {i : Fin 3} (hi : i ≠ 0) {z : ℂ}
    (hz : z ∈ normalizedTriangle.surface) (hzone : z ∈ externalZone i) :
    (p, z) ∈ (patch X Y Z 1).thin := by
  obtain ⟨hL, _, hnear⟩ := input_zone_bounds hi hzone
  exact near_mem_childThin (edgeParameter_positive hp 0) hz hL hnear

private theorem zone_mem_rightThin {O : Type} (X Y Z : Fin 3 → O) {p : SewingParameters 2 0}
    (hp : SewingPositive p) {i : Fin 3} (hi : i ≠ 0) {z : ℂ}
    (hz : z ∈ normalizedTriangle.surface) (hzone : z ∈ externalZone i) :
    (p, z) ∈ (patch X Y Z 2).thin := by
  obtain ⟨_, hR, hnear⟩ := input_zone_bounds hi hzone
  refine near_mem_childThin (edgeParameter_positive hp 1) (reflect_normalizedTriangle_surface hz) hR ?_
  rcases hnear with h | h
  · exact Or.inr (by rwa [rightRadius_conj])
  · exact Or.inl h

theorem externalEnd_mem_thin {O : Type} (X Y Z : Fin 3 → O) {p : SewingParameters 2 0}
    (hp : SewingPositive p) (i : Fin 5) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (externalMark i = 0))) :
    (p, (externalComponentEnd (externalMark i)).toFun q) ∈ (patch X Y Z (externalVertex i)).thin := by
  have hz := (externalComponentEnd (externalMark i)).mapsTo_surface hq
  have hzone := externalComponentEnd_mapsTo_zone (externalMark i) hq
  fin_cases i
  · exact far_mem_rootThin X Y Z hp hz hzone
  · exact zone_mem_leftThin X Y Z hp (by decide : (1 : Fin 3) ≠ 0) hz hzone
  · exact zone_mem_leftThin X Y Z hp (by decide : (2 : Fin 3) ≠ 0) hz hzone
  · exact zone_mem_rightThin X Y Z hp (by decide : (1 : Fin 3) ≠ 0) hz hzone
  · exact zone_mem_rightThin X Y Z hp (by decide : (2 : Fin 3) ≠ 0) hz hzone

private theorem gauge_external_puncture {p : SewingParameters 2 0} (hp : SewingPositive p) (i : Fin 5) :
    (sewingGauge (externalVertex i) p).toFun (normalizedTriangle.puncture (externalMark i)) =
      (parentDomain p).puncture i := by
  rw [parentDomain_positive hp, sewingGauge, dite_eq_left hp]
  fin_cases i
  · rfl
  · change (oneNodeChildGauge (scale p 0) (scale_pos hp 0)).toFun (normalizedTriangle.puncture 1) =
      (pentagon (scale p 0) (scale p 1) (scale_pos hp 0) (scale_pos hp 1) (scale_lt p 0) (scale_lt p 1)).puncture 1
    rw [triangle_puncture_1, childGauge_realCayley, sub_self, mul_zero, add_zero, pentagon_puncture_1]
  · change (oneNodeChildGauge (scale p 0) (scale_pos hp 0)).toFun (normalizedTriangle.puncture 2) =
      (pentagon (scale p 0) (scale p 1) (scale_pos hp 0) (scale_pos hp 1) (scale_lt p 0) (scale_lt p 1)).puncture 2
    rw [triangle_puncture_2, childGauge_realCayley, pentagon_puncture_2]
    rfl
  · change (rightGauge (scale p 1) (scale_pos hp 1)).toFun (normalizedTriangle.puncture 1) =
      (pentagon (scale p 0) (scale p 1) (scale_pos hp 0) (scale_pos hp 1) (scale_lt p 0) (scale_lt p 1)).puncture 3
    rw [triangle_puncture_1, rightGauge_realCayley, pentagon_puncture_3]
    congr 1
    unfold movingRight separation
    ring
  · change (rightGauge (scale p 1) (scale_pos hp 1)).toFun (normalizedTriangle.puncture 2) =
      (pentagon (scale p 0) (scale p 1) (scale_pos hp 0) (scale_pos hp 1) (scale_lt p 0) (scale_lt p 1)).puncture 4
    rw [triangle_puncture_2, rightGauge_realCayley, sub_self, mul_zero, add_zero, pentagon_puncture_4]

private theorem externalGauge_mem_own {O : Type} (X Y Z : Fin 3 → O)
    {p : SewingParameters 2 0} (hp : SewingPositive p) (i : Fin 5)
    {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (externalMark i = 0))) :
    (sewingGauge (externalVertex i) p).toFun ((externalComponentEnd (externalMark i)).toFun q) ∈
      patchImage X Y Z (externalVertex i) p := by
  have hr := patch_thin_subset_region X Y Z (externalVertex i) (externalEnd_mem_thin X Y Z hp i hq)
  exact ⟨_, hr, patch_eq_gauge X Y Z (externalVertex i) hp hr⟩

private theorem externalGauge_mapsTo_surface {O : Type} (X Y Z : Fin 3 → O)
    {p : SewingParameters 2 0} (hp : SewingPositive p) (i : Fin 5) :
    MapsTo ((sewingGauge (externalVertex i) p).toFun ∘ (externalComponentEnd (externalMark i)).toFun)
      (endHalfStrip (decide (externalMark i = 0))) (parentDomain p).surface := by
  intro q hq
  have hr := patch_thin_subset_region X Y Z (externalVertex i) (externalEnd_mem_thin X Y Z hp i hq)
  rw [Function.comp_apply, ← patch_eq_gauge X Y Z (externalVertex i) hp hr]
  exact patch_mapsTo X Y Z (externalVertex i) hp hr

/-- The five actual inherited strip-like ends on the common pentagon. -/
def inheritedEndChart {O : Type} (X Y Z : Fin 3 → O) (p : SewingParameters 2 0)
    (hp : SewingPositive p) (i : Fin 5) : StripLikeEnd (parentDomain p) i :=
  (externalComponentEnd (externalMark i)).transportMarked (sewingGauge (externalVertex i) p)
    (gauge_external_puncture hp i) (externalMark_output i) (externalGauge_mapsTo_surface X Y Z hp i)

theorem inheritedEndChart_apply {O : Type} (X Y Z : Fin 3 → O) (p : SewingParameters 2 0)
    (hp : SewingPositive p) (i : Fin 5) (q : ℝ × ℝ) :
    (inheritedEndChart X Y Z p hp i).toFun q =
      (sewingGauge (externalVertex i) p).toFun ((externalComponentEnd (externalMark i)).toFun q) := by
  rw [inheritedEndChart, Floer.StripLikeEnd.transportMarked_apply]

theorem inheritedEndChart_eq_patch {O : Type} (X Y Z : Fin 3 → O)
    {p : SewingParameters 2 0} (hp : SewingPositive p) (i : Fin 5)
    {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) :
    (inheritedEndChart X Y Z p hp i).toFun q =
      (patch X Y Z (externalVertex i)).embed p ((externalComponentEnd (externalMark i)).toFun q) := by
  have hq' : q ∈ endHalfStrip (decide (externalMark i = 0)) :=
    (decide_eq_decide.mpr (externalMark_output i)).symm ▸ hq
  have hr := patch_thin_subset_region X Y Z (externalVertex i) (externalEnd_mem_thin X Y Z hp i hq')
  rw [inheritedEndChart_apply, patch_eq_gauge X Y Z (externalVertex i) hp hr]

theorem inheritedEndChart_pullback {O : Type} (X Y Z : Fin 3 → O)
    {p : SewingParameters 2 0} (hp : SewingPositive p) (i : Fin 5)
    {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) :
    (sewingGauge (externalVertex i) p).invFun ((inheritedEndChart X Y Z p hp i).toFun q) =
      (externalComponentEnd (externalMark i)).toFun q := by
  have hq' : q ∈ endHalfStrip (decide (externalMark i = 0)) :=
    (decide_eq_decide.mpr (externalMark_output i)).symm ▸ hq
  rw [inheritedEndChart_apply]
  exact (sewingGauge (externalVertex i) p).inverse.1
    ((externalComponentEnd (externalMark i)).mapsTo_surface hq').1

private theorem root_end_avoids_other {O : Type} (X Y Z : Fin 3 → O)
    {p : SewingParameters 2 0} (hp : SewingPositive p) {z : ℂ}
    (hfar : 2 * separation < leftRadius z) (v : Fin 3) (hv : v ≠ 0) :
    (sewingGauge 0 p).toFun z ∉ patchImage X Y Z v p := by
  have h : (sewingGauge 0 p).toFun z = z := by rw [sewingGauge, dite_eq_left hp]; rfl
  rw [h]
  fin_cases v
  · exact (hv rfl).elim
  · intro hz
    have h := ((leftPatchImage_iff X Y Z hp).mp hz).2
    linarith only [hfar, h, separation_pos]
  · intro hz
    have h := ((rightPatchImage_iff X Y Z hp).mp hz).2
    linarith only [hfar, h, leftRadius_le_right_add z, separation_pos]

private theorem left_end_avoids_other {O : Type} (X Y Z : Fin 3 → O)
    {p : SewingParameters 2 0} (hp : SewingPositive p) {z : ℂ}
    (hz : z ∈ normalizedTriangle.surface) (hsmall : leftRadius z < 2 * separation)
    (hown : (sewingGauge 1 p).toFun z ∈ patchImage X Y Z 1 p)
    (v : Fin 3) (hv : v ≠ 1) : (sewingGauge 1 p).toFun z ∉ patchImage X Y Z v p := by
  fin_cases v
  · intro hz'
    have hlo := ((rootPatchImage_iff X Y Z hp).mp hz').2.1
    rw [leftGauge_radius hp hz] at hlo
    have hhi := mul_lt_mul_of_pos_left hsmall (scale_pos hp 0)
    linarith only [hlo, hhi]
  · exact (hv rfl).elim
  · exact fun hr ↦ Set.disjoint_left.mp (patchImage_children_disjoint X Y Z hp) hown hr

private theorem right_end_avoids_other {O : Type} (X Y Z : Fin 3 → O)
    {p : SewingParameters 2 0} (hp : SewingPositive p) {z : ℂ}
    (hz : z ∈ normalizedTriangle.surface) (hsmall : rightRadius z < 2 * separation)
    (hown : (sewingGauge 2 p).toFun z ∈ patchImage X Y Z 2 p)
    (v : Fin 3) (hv : v ≠ 2) : (sewingGauge 2 p).toFun z ∉ patchImage X Y Z v p := by
  fin_cases v
  · intro hz'
    have hlo := ((rootPatchImage_iff X Y Z hp).mp hz').2.2
    rw [rightGauge_radius hp hz] at hlo
    have hhi := mul_lt_mul_of_pos_left hsmall (scale_pos hp 1)
    linarith only [hlo, hhi]
  · exact fun hl ↦ Set.disjoint_left.mp (patchImage_children_disjoint X Y Z hp) hl hown
  · exact (hv rfl).elim

/-- A persistent parent end is disjoint from each of the other cut images. -/
theorem inheritedEndChart_avoids_other_patches {O : Type} (X Y Z : Fin 3 → O)
    {p : SewingParameters 2 0} (hp : SewingPositive p) (i : Fin 5) (v : Fin 3)
    (hv : v ≠ externalVertex i) :
    Disjoint ((inheritedEndChart X Y Z p hp i).toFun '' endHalfStrip (decide (i = 0)))
      (patchImage X Y Z v p) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩
  have hq' : q ∈ endHalfStrip (decide (externalMark i = 0)) :=
    (decide_eq_decide.mpr (externalMark_output i)).symm ▸ hq
  have hz := (externalComponentEnd (externalMark i)).mapsTo_surface hq'
  have hzone := externalComponentEnd_mapsTo_zone (externalMark i) hq'
  have hown := externalGauge_mem_own X Y Z hp i hq'
  rw [inheritedEndChart_apply]
  fin_cases i
  · exact root_end_avoids_other X Y Z hp hzone v hv
  · exact left_end_avoids_other X Y Z hp hz (input_zone_bounds (by decide : (1 : Fin 3) ≠ 0) hzone).1 hown v hv
  · exact left_end_avoids_other X Y Z hp hz (input_zone_bounds (by decide : (2 : Fin 3) ≠ 0) hzone).1 hown v hv
  · exact right_end_avoids_other X Y Z hp hz (input_zone_bounds (by decide : (1 : Fin 3) ≠ 0) hzone).2.1 hown v hv
  · exact right_end_avoids_other X Y Z hp hz (input_zone_bounds (by decide : (2 : Fin 3) ≠ 0) hzone).2.1 hown v hv

theorem inheritedEndChart_image_subset {O : Type} (X Y Z : Fin 3 → O)
    {p : SewingParameters 2 0} (hp : SewingPositive p) (i : Fin 5) :
    (inheritedEndChart X Y Z p hp i).toFun '' endHalfStrip (decide (i = 0)) ⊆
      patchImage X Y Z (externalVertex i) p := by
  rintro _ ⟨q, hq, rfl⟩
  have hq' : q ∈ endHalfStrip (decide (externalMark i = 0)) :=
    (decide_eq_decide.mpr (externalMark_output i)).symm ▸ hq
  rw [inheritedEndChart_apply]
  exact externalGauge_mem_own X Y Z hp i hq'

theorem inheritedEndChart_avoids_necks {O : Type} (X Y Z : Fin 3 → O)
    {p : SewingParameters 2 0} (hp : SewingPositive p) (i : Fin 5) (e : Fin 2) :
    Disjoint ((inheritedEndChart X Y Z p hp i).toFun '' endHalfStrip (decide (i = 0)))
      (neckOverlap p e) := by
  rw [← patchImage_overlap_eq_neck X Y Z hp]
  by_cases hi : externalVertex i = 0
  · exact (inheritedEndChart_avoids_other_patches X Y Z hp i e.succ (hi ▸ Fin.succ_ne_zero e)).mono_right
      inter_subset_right
  · exact (inheritedEndChart_avoids_other_patches X Y Z hp i 0 (Ne.symm hi)).mono_right
      inter_subset_left

/-- The actual inherited half-strips are pairwise disjoint for every positive
parameter of the chart. -/
theorem inheritedEndChart_separated {O : Type} (X Y Z : Fin 3 → O)
    {p : SewingParameters 2 0} (hp : SewingPositive p) :
    Pairwise fun i j : Fin 5 ↦
      Disjoint ((inheritedEndChart X Y Z p hp i).toFun '' endHalfStrip (decide (i = 0)))
        ((inheritedEndChart X Y Z p hp j).toFun '' endHalfStrip (decide (j = 0))) := by
  intro i j hij
  by_cases hv : externalVertex i = externalVertex j
  · rw [Set.disjoint_left]
    rintro z ⟨q, hq, hqz⟩ ⟨u, hu, huz⟩
    have hq' : q ∈ endHalfStrip (decide (externalMark i = 0)) :=
      (decide_eq_decide.mpr (externalMark_output i)).symm ▸ hq
    have hu' : u ∈ endHalfStrip (decide (externalMark j = 0)) :=
      (decide_eq_decide.mpr (externalMark_output j)).symm ▸ hu
    rw [inheritedEndChart_apply] at hqz huz
    rw [← hv] at huz
    have heq := (sewingGauge (externalVertex i) p).inverse.1.injOn
      ((externalComponentEnd (externalMark i)).mapsTo_surface hq').1
      ((externalComponentEnd (externalMark j)).mapsTo_surface hu').1 (hqz.trans huz.symm)
    exact Set.disjoint_left.mp (stableEndChart_separated normalizedTriangle
      (externalMarks_ne_of_same_vertex hij hv))
      (externalComponentEnd_image_subset _ ⟨q, hq', rfl⟩)
      (externalComponentEnd_image_subset _ ⟨u, hu', heq.symm⟩)
  · exact (inheritedEndChart_avoids_other_patches X Y Z hp i (externalVertex j) (Ne.symm hv)).mono_right
      (inheritedEndChart_image_subset X Y Z hp j)

/-- The ordered boundary labels on both sides of every external mark are
inherited through the two exact endpoint splices. -/
theorem externalEnd_ordered_labels {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (hZL : X 1 = Z 0) (hZR : X 2 = Z 2) (i : Fin 5) :
    let C := patch X Y Z (externalVertex i)
    FloerGeometry.sideLabels C.componentLabels (externalMark i) =
        FloerGeometry.sideLabels C.parentLabels i ∧
      C.componentLabels (externalMark i) = C.parentLabels i := by
  fin_cases i
  · exact ⟨rfl, rfl⟩
  · exact ⟨hYL.symm, rfl⟩
  · exact ⟨rfl, hYR.symm⟩
  · exact ⟨hZL.symm, rfl⟩
  · exact ⟨rfl, hZR.symm⟩

/-- The actual transported strip charts depend jointly smoothly on both
positive parameters and their closed half-strip coordinate. -/
theorem externalEnd_family_contDiffOn {O : Type} (X Y Z : Fin 3 → O) (i : Fin 5) :
    ContDiffOn ℝ ∞
      (fun w : SewingParameters 2 0 × (ℝ × ℝ) ↦
        (patch X Y Z (externalVertex i)).embed w.1 ((externalComponentEnd (externalMark i)).toFun w.2))
      ({p | SewingPositive p} ×ˢ endHalfStrip (decide (i = 0))) := by
  let C := patch X Y Z (externalVertex i)
  let A := externalComponentEnd (externalMark i)
  let S : Set (SewingParameters 2 0 × (ℝ × ℝ)) :=
    {p | SewingPositive p} ×ˢ endHalfStrip (decide (i = 0))
  have hout : decide (externalMark i = 0) = decide (i = 0) :=
    decide_eq_decide.mpr (externalMark_output i)
  have hproj : MapsTo Prod.snd S (endHalfStrip (decide (externalMark i = 0))) :=
    fun _ hw ↦ hout.symm ▸ hw.2
  let f : SewingParameters 2 0 × (ℝ × ℝ) → SewingParameters 2 0 × ℂ := fun w ↦ (w.1, A.toFun w.2)
  have hf : ContDiffOn ℝ ∞ f S :=
    contDiff_fst.contDiffOn.prodMk (A.smooth.comp contDiff_snd.contDiffOn hproj)
  have hmaps : MapsTo f S C.region := fun _ hw ↦ patch_thin_subset_region X Y Z (externalVertex i)
    (externalEnd_mem_thin X Y Z hw.1 i (hout.symm ▸ hw.2))
  exact (patch_contDiffOn X Y Z (externalVertex i)).comp hf hmaps

end JainFirst.NativeInterface.V2.TwoEdgeCorner
