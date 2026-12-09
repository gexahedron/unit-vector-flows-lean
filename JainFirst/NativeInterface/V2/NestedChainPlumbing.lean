module

public import JainFirst.NativeInterface.V2.AffineSewingCoordinates
public import JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeRecovery
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.V4.Coherence

/-!
# Recursive sewing of a chain of three triangles

Each child is attached at its parent's first input. The real affine scalings
centered at that mark have factors `s` and `t`. The five parent marks are
infinity, `a`, `a + s*t*(b-a)`, `a + s*(b-a)`, and `b`.
-/

open Complex Filter Function Metric Set Topology
open scoped BigOperators Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.NestedChainPlumbing

open Floer DomainTree

set_option backward.isDefEq.respectTransparency false

/-- A triangle is attached to the first input of its predecessor. -/
@[expose] def tree {O : Type} (X Y Z : Fin 3 → O) : DomainTree O where
  edges := 2
  arity := fun _ ↦ 2
  domain := fun _ ↦ normalizedTriangle
  labels := ![X, Y, Z]
  parent := Fin.castSucc
  slot := fun _ ↦ 0

theorem tree_valid {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (hZL : Y 0 = Z 0) (hZR : Y 1 = Z 2) :
    (tree X Y Z).Valid := by
  refine ⟨fun _ ↦ le_rfl, fun _ ↦ Fin.castSucc_lt_succ, ?_, ?_⟩
  · intro e f h _
    change e.castSucc = f.castSucc at h
    exact Fin.ext (congrArg (fun v : Fin 3 ↦ v.val) h)
  · intro e
    fin_cases e
    · exact ⟨hYL, hYR⟩
    · exact ⟨hZL, hZR⟩

/-- The ordered five labels obtained by inserting the innermost child first. -/
def parentLabels {O : Type} (X Y Z : Fin 3 → O) : Fin 5 → O := ![X 0, Z 1, Y 1, X 1, X 2]

private theorem movingMark_zero : movingMark 0 = a := by simp [movingMark]

private theorem movingMark_one : movingMark 1 = b := by simp [movingMark, separation]

private theorem continuous_movingMark : Continuous movingMark := by unfold movingMark; fun_prop

private theorem movingMark_atTop : Tendsto movingMark atTop atTop := by
  refine tendsto_atTop.2 fun x ↦ ?_
  filter_upwards [eventually_ge_atTop ((x - a) / separation)] with y hy
  have hh := (div_le_iff₀ separation_pos).mp hy
  unfold movingMark
  linarith

private theorem inv_tendsto_atTop {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (hpos : ∀ k, 0 < t k) :
    Tendsto (fun k ↦ (t k)⁻¹) atTop atTop :=
  tendsto_inv_nhdsGT_zero.comp <| tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hpos⟩

private theorem realBoundaryPoint_continuous : Continuous realBoundaryPoint := by
  unfold realBoundaryPoint
  have hne (x : ℝ) : (x : ℂ) + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (by simp)
  fun_prop

private theorem realPoint_moving_tendsto {s : ℕ → ℝ} {u : ℝ} (h : Tendsto s atTop (𝓝 u)) :
    Tendsto (fun k ↦ realBoundaryPoint (movingMark (s k))) atTop (𝓝 (realBoundaryPoint (movingMark u))) :=
  realBoundaryPoint_continuous.continuousAt.tendsto.comp (continuous_movingMark.continuousAt.tendsto.comp h)

private theorem realPoint_moving_atTop {s : ℕ → ℝ} (h : Tendsto s atTop atTop) :
    Tendsto (fun k ↦ realBoundaryPoint (movingMark (s k))) atTop (𝓝 1) :=
  realBoundaryPoint_tendsto_atTop.comp (movingMark_atTop.comp h)

private def triangleMarks : RealBoundaryMarks 1 where
  coordinate := ![a, b]
  ordered := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a_lt_b]

private def quadrilateralMarks (s : ℝ) (hs : 0 < s) (hs' : s < 1) : RealBoundaryMarks 2 where
  coordinate := ![a, movingMark s, b]
  ordered := by
    have hm := movingMark_mem hs hs'
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def, a_lt_b]

private theorem domain_eq_of_angle {n : ℕ} {d e : Domain n} (h : d.angle = e.angle) : d = e := by
  cases d
  cases e
  cases h
  rfl

private theorem triangleMarks_domain : triangleMarks.domain = normalizedTriangle := by
  apply domain_eq_of_angle
  funext j
  fin_cases j
  · rfl
  · exact boundaryCayleyAngle_a
  · exact boundaryCayleyAngle_b

private theorem quadrilateralMarks_domain (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    (quadrilateralMarks s hs hs').domain = gluedQuadrilateral s hs hs' := by
  apply domain_eq_of_angle
  funext j
  fin_cases j
  · rfl
  · exact boundaryCayleyAngle_a
  · rfl
  · exact boundaryCayleyAngle_b

private def expandedMarks (r s t : ℝ) (hr : 0 < r) (hrs : r < s) (hst : s < t) :
    RealBoundaryMarks 3 where
  coordinate := ![a, movingMark r, movingMark s, movingMark t]
  ordered := by
    have hA : a < movingMark r := by
      rw [← movingMark_zero]
      exact movingMark_strictMono hr
    have hRS := movingMark_strictMono hrs
    have hST := movingMark_strictMono hst
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def] <;> linarith

private def scale (p : SewingParameters 2 0) (e : Fin 2) : ℝ := oneNodeScale (p.1 e)

private theorem scale_pos {p : SewingParameters 2 0} (hp : SewingPositive p) (e : Fin 2) : 0 < scale p e :=
  oneNodeScale_pos (hp e)

private theorem scale_lt_one (p : SewingParameters 2 0) (e : Fin 2) : scale p e < 1 :=
  oneNodeScale_lt_one (p.1 e)

private theorem scale_tendsto {seq : ℕ → SewingParameters 2 0} {p : SewingParameters 2 0}
    (hlim : Tendsto seq atTop (𝓝 p)) (e : Fin 2) :
    Tendsto (fun k ↦ scale (seq k) e) atTop (𝓝 (scale p e)) :=
  TwoEdgeCorner.scale_tendsto hlim e

private theorem scale_parameter (r u : ℝ) :
    scale (TwoEdgeCorner.parameter r u) 0 = oneNodeScale r ∧
      scale (TwoEdgeCorner.parameter r u) 1 = oneNodeScale u := ⟨rfl, rfl⟩

private def rootMarks (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hs' : s < 1) (ht' : t < 1) :
    RealBoundaryMarks 3 :=
  expandedMarks (s*t) s 1 (mul_pos hs ht) (mul_lt_of_lt_one_right hs ht') hs'

private def middleMarks (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hs' : s < 1) (ht' : t < 1) :
    RealBoundaryMarks 3 :=
  expandedMarks t 1 s⁻¹ ht ht' (one_lt_inv_iff₀.mpr ⟨hs, hs'⟩)

private def leafMarks (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hs' : s < 1) (ht' : t < 1) :
    RealBoundaryMarks 3 :=
  expandedMarks 1 t⁻¹ (s*t)⁻¹ one_pos (one_lt_inv_iff₀.mpr ⟨ht, ht'⟩)
    (inv_lt_inv₀ ht (mul_pos hs ht) |>.mpr (mul_lt_of_lt_one_left ht hs'))

private def chartMarks (p : SewingParameters 2 0) (hp : SewingPositive p) : RealBoundaryMarks 3 :=
  rootMarks (scale p 0) (scale p 1) (scale_pos hp 0) (scale_pos hp 1) (scale_lt_one p 0) (scale_lt_one p 1)

/-- The actual sewn pentagon on the positive parameters. -/
def parentDomain (p : SewingParameters 2 0) : Domain 4 := by
  classical
  exact if hp : SewingPositive p then (chartMarks p hp).domain
    else (rootMarks (1/8) (1/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).domain

private theorem parentDomain_positive {p : SewingParameters 2 0} (hp : SewingPositive p) :
    parentDomain p = (chartMarks p hp).domain := by
  unfold parentDomain
  exact dite_eq_left hp

private theorem rootMarks_normalized (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hs' : s < 1) (ht' : t < 1) :
    (rootMarks s t hs ht hs' ht').domain ∈ NormalizedDomain 4 := by
  refine ⟨rfl, ?_, ?_⟩
  · change boundaryCayleyAngle (movingMark 1) = 4 * Real.pi / 3
    rw [movingMark_one, boundaryCayleyAngle_b]
  · intro i hi
    have he : i = 1 := Fin.ext hi
    subst i
    exact boundaryCayleyAngle_a

theorem parentDomain_normalized (p : SewingParameters 2 0) : parentDomain p ∈ NormalizedDomain 4 := by
  unfold parentDomain
  split <;> apply rootMarks_normalized

private def centered (s : ℝ) (hs : 0 < s) : BoundaryAffine :=
  ⟨s, hs, a - s * a⟩

private theorem centered_one (x : ℝ) : (centered 1 one_pos).apply x = x := by
  simp [centered, BoundaryAffine.apply]

private theorem centered_gauge (s : ℝ) (hs : 0 < s) :
    (centered s hs).gauge = oneNodeChildGauge s hs := rfl

private theorem centered_trans (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (centered t ht).trans (centered s hs) = centered (s*t) (mul_pos hs ht) := by
  have h : s * (a - t * a) + (a - s * a) = a - s * t * a := by ring
  unfold centered BoundaryAffine.trans
  simp only [h, mul_assoc]

private theorem gauge_comp (s t : ℝ) (hs : 0 < s) (ht : 0 < t) {z : ℂ} (hz : z ∈ closedDisc) :
    (oneNodeChildGauge (s*t) (mul_pos hs ht)).toFun z =
      (oneNodeChildGauge s hs).toFun ((oneNodeChildGauge t ht).toFun z) := by
  simpa only [centered_trans, centered_gauge] using
    BoundaryAffine.gauge_trans (centered t ht) (centered s hs) hz

private theorem gauge_relative_forward (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    {z : ℂ} (hz : z ∈ closedDisc) :
    (oneNodeChildGauge s hs).invFun ((oneNodeChildGauge (s*t) (mul_pos hs ht)).toFun z) =
      (oneNodeChildGauge t ht).toFun z := by
  rw [gauge_comp s t hs ht hz]
  exact (oneNodeChildGauge s hs).inverse.1 ((oneNodeChildGauge t ht).mapsTo_closed hz)

private theorem gauge_relative_backward (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    {z : ℂ} (hz : z ∈ closedDisc) :
    (oneNodeChildGauge (s*t) (mul_pos hs ht)).invFun ((oneNodeChildGauge s hs).toFun z) =
      (oneNodeChildGauge t ht).invFun z := by
  let y := (oneNodeChildGauge t ht).invFun z
  have hy : y ∈ closedDisc := (oneNodeChildGauge t ht).mapsTo_closed_inv hz
  have he := gauge_comp s t hs ht hy
  change _ = (oneNodeChildGauge s hs).toFun
    ((oneNodeChildGauge t ht).toFun ((oneNodeChildGauge t ht).invFun z)) at he
  rw [(oneNodeChildGauge t ht).inverse.2 hz] at he
  rw [← he]
  exact (oneNodeChildGauge (s*t) (mul_pos hs ht)).inverse.1 hy

/-- The common parent is seen through the successive affine rescalings. -/
def sewingGauge (v : Fin 3) (p : SewingParameters 2 0) : DiscAutomorphism := by
  classical
  exact if hp : SewingPositive p then
    ![oneNodeChildGauge 1 one_pos,
      oneNodeChildGauge (scale p 0) (scale_pos hp 0),
      oneNodeChildGauge (scale p 0 * scale p 1) (mul_pos (scale_pos hp 0) (scale_pos hp 1))] v
    else DiscAutomorphism.refl

private theorem centered_at_a (s : ℝ) (hs : 0 < s) : (centered s hs).apply a = a := by
  unfold centered BoundaryAffine.apply
  ring

private theorem centered_at_mark (s x : ℝ) (hs : 0 < s) :
    (centered s hs).apply (movingMark x) = movingMark (s*x) := by
  unfold centered BoundaryAffine.apply movingMark
  ring

private def middleChartMarks (p : SewingParameters 2 0) (hp : SewingPositive p) : RealBoundaryMarks 3 :=
  middleMarks (scale p 0) (scale p 1) (scale_pos hp 0) (scale_pos hp 1) (scale_lt_one p 0) (scale_lt_one p 1)

private def leafChartMarks (p : SewingParameters 2 0) (hp : SewingPositive p) : RealBoundaryMarks 3 :=
  leafMarks (scale p 0) (scale p 1) (scale_pos hp 0) (scale_pos hp 1) (scale_lt_one p 0) (scale_lt_one p 1)

private theorem middle_coordinates {p : SewingParameters 2 0} (hp : SewingPositive p) (i : Fin 4) :
    (chartMarks p hp).coordinate i =
      (centered (scale p 0) (scale_pos hp 0)).apply ((middleChartMarks p hp).coordinate i) := by
  let s := scale p 0
  let t := scale p 1
  have hs : 0 < s := scale_pos hp 0
  fin_cases i
  · exact (centered_at_a s hs).symm
  · exact (centered_at_mark s t hs).symm
  · change movingMark s = (centered s hs).apply (movingMark 1)
    rw [centered_at_mark, mul_one]
  · change movingMark 1 = (centered s hs).apply (movingMark s⁻¹)
    rw [centered_at_mark, mul_inv_cancel₀ hs.ne']

private theorem leaf_coordinates {p : SewingParameters 2 0} (hp : SewingPositive p) (i : Fin 4) :
    (chartMarks p hp).coordinate i =
      (centered (scale p 0 * scale p 1) (mul_pos (scale_pos hp 0) (scale_pos hp 1))).apply
        ((leafChartMarks p hp).coordinate i) := by
  let s := scale p 0
  let t := scale p 1
  have ht : 0 < t := scale_pos hp 1
  have hst : 0 < s*t := mul_pos (scale_pos hp 0) ht
  fin_cases i
  · exact (centered_at_a (s*t) hst).symm
  · change movingMark (s*t) = (centered (s*t) hst).apply (movingMark 1)
    rw [centered_at_mark, mul_one]
  · change movingMark s = (centered (s*t) hst).apply (movingMark t⁻¹)
    rw [centered_at_mark, mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]
  · change movingMark 1 = (centered (s*t) hst).apply (movingMark (s*t)⁻¹)
    rw [centered_at_mark, mul_inv_cancel₀ hst.ne']

private theorem triangle_punctures :
    triangleMarks.domain.puncture = ![1, realBoundaryPoint a, realBoundaryPoint b] := by
  funext i
  fin_cases i
  · exact triangleMarks.puncture_zero
  · exact triangleMarks.puncture_succ (0 : Fin 2)
  · exact triangleMarks.puncture_succ (1 : Fin 2)

private theorem quadrilateral_punctures (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    (quadrilateralMarks s hs hs').domain.puncture =
      ![1, realBoundaryPoint a, realBoundaryPoint (movingMark s), realBoundaryPoint b] := by
  funext i
  fin_cases i
  · exact (quadrilateralMarks s hs hs').puncture_zero
  · exact (quadrilateralMarks s hs hs').puncture_succ (0 : Fin 3)
  · exact (quadrilateralMarks s hs hs').puncture_succ (1 : Fin 3)
  · exact (quadrilateralMarks s hs hs').puncture_succ (2 : Fin 3)

private theorem expanded_punctures (r s t : ℝ) (hr : 0 < r) (hrs : r < s) (hst : s < t) :
    (expandedMarks r s t hr hrs hst).domain.puncture =
      ![1, realBoundaryPoint a, realBoundaryPoint (movingMark r),
        realBoundaryPoint (movingMark s), realBoundaryPoint (movingMark t)] := by
  funext i
  fin_cases i
  · exact (expandedMarks r s t hr hrs hst).puncture_zero
  · exact (expandedMarks r s t hr hrs hst).puncture_succ (0 : Fin 4)
  · exact (expandedMarks r s t hr hrs hst).puncture_succ (1 : Fin 4)
  · exact (expandedMarks r s t hr hrs hst).puncture_succ (2 : Fin 4)
  · exact (expandedMarks r s t hr hrs hst).puncture_succ (3 : Fin 4)

private theorem triangle_intervals : triangleMarks.interval = ![Ioi b, Iio a, Ioo a b] := by
  funext i
  fin_cases i <;> rfl

private theorem quadrilateral_intervals (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    (quadrilateralMarks s hs hs').interval = ![Ioi b, Iio a, Ioo a (movingMark s), Ioo (movingMark s) b] := by
  funext i
  fin_cases i <;> rfl

private theorem expanded_intervals (r s t : ℝ) (hr : 0 < r) (hrs : r < s) (hst : s < t) :
    (expandedMarks r s t hr hrs hst).interval =
      ![Ioi (movingMark t), Iio a, Ioo a (movingMark r),
        Ioo (movingMark r) (movingMark s), Ioo (movingMark s) (movingMark t)] := by
  funext i
  fin_cases i <;> rfl

private theorem eventually_lt_of_tendsto_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) (x : ℝ) :
    ∀ᶠ k in atTop, x < f k :=
  ((tendsto_atTop.1 hf) (x + 1)).mono fun _ hk ↦ (lt_add_one x).trans_le hk

private theorem projectedComponentLimit {O : Type} {m : ℕ} (P : Fin 5 → O) (W : Fin (m + 2) → O)
    (seq : ℕ → SewingParameters 2 0) (hseq : ∀ k, SewingPositive (seq k))
    (ms : ℕ → RealBoundaryMarks 3) (d : RealBoundaryMarks m) (s : ℕ → ℝ) (hs : ∀ k, 0 < s k)
    (hcoords : ∀ k i, (chartMarks (seq k) (hseq k)).coordinate i =
      (centered (s k) (hs k)).apply ((ms k).coordinate i))
    (π : Fin 5 → Fin (m + 2)) (j : Fin (m + 2) → Fin 5) (hπ : ∀ i, π (j i) = i) (h0 : π 0 = 0)
    (hmark : ∀ i, Tendsto (fun k ↦ (ms k).domain.puncture i) atTop (𝓝 (d.domain.puncture (π i))))
    (hside : ∀ i x, x ∈ d.interval i → ∀ᶠ k in atTop, x ∈ (ms k).interval (j i))
    (hlabel : ∀ i, FloerGeometry.sideLabels P (j i) = FloerGeometry.sideLabels W i) :
    Floer.V4.ComponentLimit P W (fun k ↦ parentDomain (seq k)) d.domain
      (fun k ↦ oneNodeChildGauge (s k) (hs k)) π := by
  have hd : (fun k ↦ (chartMarks (seq k) (hseq k)).domain) = fun k ↦ parentDomain (seq k) :=
    funext fun k ↦ (parentDomain_positive (hseq k)).symm
  have h := RealBoundaryMarks.componentLimit_of_affine P W
    (fun k ↦ chartMarks (seq k) (hseq k)) ms d (fun k ↦ centered (s k) (hs k))
    hcoords π j (fun i ↦ ⟨j i, hπ i⟩) h0 hmark hside hlabel
  rw [hd] at h
  simpa only [centered_gauge] using h

private theorem rootComponentLimit {O : Type} (X Y Z : Fin 3 → O)
    (seq : ℕ → SewingParameters 2 0) (hseq : ∀ k, SewingPositive (seq k))
    (hs : Tendsto (fun k ↦ scale (seq k) 0) atTop (𝓝 0))
    (hst : Tendsto (fun k ↦ scale (seq k) 0 * scale (seq k) 1) atTop (𝓝 0)) :
    Floer.V4.ComponentLimit (parentLabels X Y Z) X (fun k ↦ parentDomain (seq k)) normalizedTriangle
      (fun _ ↦ oneNodeChildGauge 1 one_pos) ![0,1,1,1,2] := by
  rw [← triangleMarks_domain]
  let π : Fin 5 → Fin 3 := ![0,1,1,1,2]
  let j : Fin 3 → Fin 5 := ![0,1,4]
  refine projectedComponentLimit _ X seq hseq (fun k ↦ chartMarks (seq k) (hseq k)) triangleMarks
    (fun _ ↦ 1) (fun _ ↦ one_pos) (fun k i ↦ (centered_one _).symm)
    π j (fun i ↦ by fin_cases i <;> rfl) rfl ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [π, triangle_punctures, chartMarks, rootMarks, expanded_punctures, movingMark_one]
    · simpa only [movingMark_zero] using realPoint_moving_tendsto hst
    · simpa only [movingMark_zero] using realPoint_moving_tendsto hs
  · intro i x hx
    fin_cases i <;> simp [-Filter.eventually_atTop, -Filter.eventually_const, -Filter.eventually_and,
      j, triangle_intervals, chartMarks, rootMarks,
      expanded_intervals, movingMark_one] at hx ⊢
    · exact Eventually.of_forall fun _ ↦ hx
    · exact Eventually.of_forall fun _ ↦ hx
    · have h := continuous_movingMark.continuousAt.tendsto.comp hs
      rw [movingMark_zero] at h
      filter_upwards [h.eventually_lt_const hx.1] with k hk
      exact ⟨hk, hx.2⟩
  · intro i
    fin_cases i <;> rfl

private theorem middleComponentLimit {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2)
    (seq : ℕ → SewingParameters 2 0) (hseq : ∀ k, SewingPositive (seq k))
    (hs : Tendsto (fun k ↦ scale (seq k) 0) atTop (𝓝 0))
    (ht : Tendsto (fun k ↦ scale (seq k) 1) atTop (𝓝 0)) :
    Floer.V4.ComponentLimit (parentLabels X Y Z) Y (fun k ↦ parentDomain (seq k)) normalizedTriangle
      (fun k ↦ oneNodeChildGauge (scale (seq k) 0) (scale_pos (hseq k) 0)) ![0,1,1,2,0] := by
  rw [← triangleMarks_domain]
  let π : Fin 5 → Fin 3 := ![0,1,1,2,0]
  let j : Fin 3 → Fin 5 := ![4,1,3]
  have hsInf := inv_tendsto_atTop hs (fun k ↦ scale_pos (hseq k) 0)
  refine projectedComponentLimit _ Y seq hseq (fun k ↦ middleChartMarks (seq k) (hseq k)) triangleMarks
    (fun k ↦ scale (seq k) 0) (fun k ↦ scale_pos (hseq k) 0)
    (fun k ↦ middle_coordinates (hseq k)) π j
    (fun i ↦ by fin_cases i <;> rfl) rfl ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [π, triangle_punctures, middleChartMarks, middleMarks, expanded_punctures, movingMark_one]
    · simpa only [movingMark_zero] using realPoint_moving_tendsto ht
    · exact realPoint_moving_atTop hsInf
  · intro i x hx
    fin_cases i <;> simp [-Filter.eventually_atTop, -Filter.eventually_const, -Filter.eventually_and,
      j, triangle_intervals, middleChartMarks, middleMarks,
      expanded_intervals, movingMark_one] at hx ⊢
    · filter_upwards [eventually_lt_of_tendsto_atTop (movingMark_atTop.comp hsInf) x] with k hk
      exact ⟨hx, hk⟩
    · exact Eventually.of_forall fun _ ↦ hx
    · have h := continuous_movingMark.continuousAt.tendsto.comp ht
      rw [movingMark_zero] at h
      filter_upwards [h.eventually_lt_const hx.1] with k hk
      exact ⟨hk, hx.2⟩
  · intro i
    fin_cases i
    · exact hYR
    · exact hYL
    · rfl

private theorem leafComponentLimit {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hZL : Y 0 = Z 0) (hZR : Y 1 = Z 2)
    (seq : ℕ → SewingParameters 2 0) (hseq : ∀ k, SewingPositive (seq k))
    (ht : Tendsto (fun k ↦ scale (seq k) 1) atTop (𝓝 0))
    (hst : Tendsto (fun k ↦ scale (seq k) 0 * scale (seq k) 1) atTop (𝓝 0)) :
    Floer.V4.ComponentLimit (parentLabels X Y Z) Z (fun k ↦ parentDomain (seq k)) normalizedTriangle
      (fun k ↦ oneNodeChildGauge (scale (seq k) 0 * scale (seq k) 1)
        (mul_pos (scale_pos (hseq k) 0) (scale_pos (hseq k) 1))) ![0,1,2,0,0] := by
  rw [← triangleMarks_domain]
  let π : Fin 5 → Fin 3 := ![0,1,2,0,0]
  let j : Fin 3 → Fin 5 := ![3,1,2]
  have htInf := inv_tendsto_atTop ht (fun k ↦ scale_pos (hseq k) 1)
  have hstInf := inv_tendsto_atTop hst (fun k ↦ mul_pos (scale_pos (hseq k) 0) (scale_pos (hseq k) 1))
  refine projectedComponentLimit _ Z seq hseq (fun k ↦ leafChartMarks (seq k) (hseq k)) triangleMarks
    (fun k ↦ scale (seq k) 0 * scale (seq k) 1)
    (fun k ↦ mul_pos (scale_pos (hseq k) 0) (scale_pos (hseq k) 1))
    (fun k ↦ leaf_coordinates (hseq k)) π j
    (fun i ↦ by fin_cases i <;> rfl) rfl ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [π, triangle_punctures, leafChartMarks, leafMarks, expanded_punctures, movingMark_one]
    · exact realPoint_moving_atTop htInf
    · simpa using realPoint_moving_atTop hstInf
  · intro i x hx
    fin_cases i <;> simp [-Filter.eventually_atTop, -Filter.eventually_const, -Filter.eventually_and,
      j, triangle_intervals, leafChartMarks, leafMarks,
      expanded_intervals, movingMark_one] at hx ⊢
    · filter_upwards [eventually_lt_of_tendsto_atTop (movingMark_atTop.comp htInf) x] with k hk
      exact ⟨hx, hk⟩
    · exact Eventually.of_forall fun _ ↦ hx
    · exact Eventually.of_forall fun _ ↦ hx
  · intro i
    fin_cases i
    · exact hZR
    · exact hYL.trans hZL
    · rfl

private theorem quadrilateralMarks_merged (u : ℝ) (hu : 0 < u) :
    (quadrilateralMarks (oneNodeScale u) (oneNodeScale_pos hu) (oneNodeScale_lt_one u)).domain =
      TwoEdgeCorner.leftMergedDomain u := by
  rw [quadrilateralMarks_domain]
  exact (oneNodeParentDomain_pos (oneNodeParameter u) (fun _ ↦ hu)).symm

private theorem rootMergedComponentLimit {O : Type} (X Y Z : Fin 3 → O)
    (u : ℝ) (hu : 0 < u)
    (seq : ℕ → SewingParameters 2 0) (hseq : ∀ k, SewingPositive (seq k))
    (hs : Tendsto (fun k ↦ scale (seq k) 0) atTop (𝓝 (oneNodeScale u)))
    (hst : Tendsto (fun k ↦ scale (seq k) 0 * scale (seq k) 1) atTop (𝓝 0)) :
    Floer.V4.ComponentLimit (parentLabels X Y Z) (oneNodeParentLabels X Y)
      (fun k ↦ parentDomain (seq k)) (TwoEdgeCorner.leftMergedDomain u)
      (fun _ ↦ oneNodeChildGauge 1 one_pos) ![0,1,1,2,3] := by
  rw [← quadrilateralMarks_merged u hu]
  let d := quadrilateralMarks (oneNodeScale u) (oneNodeScale_pos hu) (oneNodeScale_lt_one u)
  let π : Fin 5 → Fin 4 := ![0,1,1,2,3]
  let j : Fin 4 → Fin 5 := ![0,1,3,4]
  refine projectedComponentLimit _ _ seq hseq (fun k ↦ chartMarks (seq k) (hseq k)) d
    (fun _ ↦ 1) (fun _ ↦ one_pos) (fun k i ↦ (centered_one _).symm)
    π j (fun i ↦ by fin_cases i <;> rfl) rfl ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [d, π, quadrilateral_punctures, chartMarks, rootMarks, expanded_punctures, movingMark_one]
    · simpa only [movingMark_zero] using realPoint_moving_tendsto hst
    · exact realPoint_moving_tendsto hs
  · intro i x hx
    have hS := continuous_movingMark.continuousAt.tendsto.comp hs
    have hST := continuous_movingMark.continuousAt.tendsto.comp hst
    rw [movingMark_zero] at hST
    fin_cases i <;> simp [-Filter.eventually_atTop, -Filter.eventually_const, -Filter.eventually_and,
      d, j, quadrilateral_intervals, chartMarks,
      rootMarks, expanded_intervals, movingMark_one] at hx ⊢
    · exact Eventually.of_forall fun _ ↦ hx
    · exact Eventually.of_forall fun _ ↦ hx
    · filter_upwards [hST.eventually_lt_const hx.1, hS.eventually_const_lt hx.2] with k hk hk'
      exact ⟨hk, hk'⟩
    · filter_upwards [hS.eventually_lt_const hx.1] with k hk
      exact ⟨hk, hx.2⟩
  · intro i
    fin_cases i <;> rfl

private theorem middleMergedComponentLimit {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (u : ℝ) (hu : 0 < u)
    (seq : ℕ → SewingParameters 2 0) (hseq : ∀ k, SewingPositive (seq k))
    (hs : Tendsto (fun k ↦ scale (seq k) 0) atTop (𝓝 0))
    (ht : Tendsto (fun k ↦ scale (seq k) 1) atTop (𝓝 (oneNodeScale u))) :
    Floer.V4.ComponentLimit (parentLabels X Y Z) (oneNodeParentLabels Y Z)
      (fun k ↦ parentDomain (seq k)) (TwoEdgeCorner.leftMergedDomain u)
      (fun k ↦ oneNodeChildGauge (scale (seq k) 0) (scale_pos (hseq k) 0)) ![0,1,2,3,0] := by
  rw [← quadrilateralMarks_merged u hu]
  let d := quadrilateralMarks (oneNodeScale u) (oneNodeScale_pos hu) (oneNodeScale_lt_one u)
  let π : Fin 5 → Fin 4 := ![0,1,2,3,0]
  let j : Fin 4 → Fin 5 := ![4,1,2,3]
  have hsInf := inv_tendsto_atTop hs (fun k ↦ scale_pos (hseq k) 0)
  refine projectedComponentLimit _ _ seq hseq (fun k ↦ middleChartMarks (seq k) (hseq k)) d
    (fun k ↦ scale (seq k) 0) (fun k ↦ scale_pos (hseq k) 0)
    (fun k ↦ middle_coordinates (hseq k)) π j
    (fun i ↦ by fin_cases i <;> rfl) rfl ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [d, π, quadrilateral_punctures, middleChartMarks, middleMarks,
      expanded_punctures, movingMark_one]
    · exact realPoint_moving_tendsto ht
    · exact realPoint_moving_atTop hsInf
  · intro i x hx
    have hT := continuous_movingMark.continuousAt.tendsto.comp ht
    fin_cases i <;> simp [-Filter.eventually_atTop, -Filter.eventually_const, -Filter.eventually_and,
      d, j, quadrilateral_intervals, middleChartMarks,
      middleMarks, expanded_intervals, movingMark_one] at hx ⊢
    · filter_upwards [eventually_lt_of_tendsto_atTop (movingMark_atTop.comp hsInf) x] with k hk
      exact ⟨hx, hk⟩
    · exact Eventually.of_forall fun _ ↦ hx
    · filter_upwards [hT.eventually_const_lt hx.2] with k hk
      exact ⟨hx.1, hk⟩
    · filter_upwards [hT.eventually_lt_const hx.1] with k hk
      exact ⟨hk, hx.2⟩
  · intro i
    fin_cases i
    · exact hYR
    · exact hYL
    · rfl
    · rfl

private theorem relativeForwardLimit (s t : ℕ → ℝ) (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k)
    (hzero : Tendsto t atTop (𝓝 0)) (K : Set ℂ) (hK : IsCompact K)
    (hKS : K ⊆ normalizedTriangle.surface) :
    TendstoUniformlyOn (fun k z ↦ (oneNodeChildGauge (s k) (hs k)).invFun
      ((oneNodeChildGauge (s k * t k) (mul_pos (hs k) (ht k))).toFun z))
      (fun _ ↦ normalizedTriangle.puncture 1) atTop K :=
  (childGauge_tendsto_root_node t ht hzero K hK hKS).congr
    (Eventually.of_forall fun k _ hz ↦ (gauge_relative_forward _ _ (hs k) (ht k) (hKS hz).1).symm)

private theorem relativeBackwardLimit (s t : ℕ → ℝ) (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k)
    (hzero : Tendsto t atTop (𝓝 0)) (K : Set ℂ) (hK : IsCompact K)
    (hKS : K ⊆ normalizedTriangle.surface) :
    TendstoUniformlyOn (fun k z ↦ (oneNodeChildGauge (s k * t k) (mul_pos (hs k) (ht k))).invFun
      ((oneNodeChildGauge (s k) (hs k)).toFun z))
      (fun _ ↦ normalizedTriangle.puncture 0) atTop K :=
  (childGauge_inv_tendsto_child_node t ht hzero K hK hKS).congr
    (Eventually.of_forall fun k _ hz ↦ (gauge_relative_backward _ _ (hs k) (ht k) (hKS hz).1).symm)

/-- Both relative rescalings collapse at the prescribed flags when both nodes survive. -/
theorem treeConformalLimit_origin {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (hZL : Y 0 = Z 0) (hZR : Y 1 = Z 2)
    (seq : ℕ → SewingParameters 2 0) (hseq : ∀ k, SewingPositive (seq k))
    (hlim : Tendsto seq atTop (𝓝 (TwoEdgeCorner.parameter 0 0))) :
    TreeConformalLimit (parentLabels X Y Z) (fun k ↦ parentDomain (seq k)) (tree X Y Z)
      (fun v k ↦ sewingGauge v (seq k)) := by
  let s (k : ℕ) := scale (seq k) 0
  let t (k : ℕ) := scale (seq k) 1
  have hs : ∀ k, 0 < s k := fun k ↦ scale_pos (hseq k) 0
  have ht : ∀ k, 0 < t k := fun k ↦ scale_pos (hseq k) 1
  have hzS : Tendsto s atTop (𝓝 0) := by
    simpa only [s, (scale_parameter 0 0).1, oneNodeScale_zero] using scale_tendsto hlim 0
  have hzT : Tendsto t atTop (𝓝 0) := by
    simpa only [t, (scale_parameter 0 0).2, oneNodeScale_zero] using scale_tendsto hlim 1
  have hzST : Tendsto (fun k ↦ s k * t k) atTop (𝓝 0) := by simpa only [zero_mul] using hzS.mul hzT
  simp only [sewingGauge, dite_eq_left (hseq _)]
  refine ⟨tree_valid X Y Z hYL hYR hZL hZR, by simp [tree], ?_, ?_⟩
  · intro v
    fin_cases v
    · exact ⟨3, 1, rfl, rfl, ![0,1,1,1,2], rootComponentLimit X Y Z seq hseq hzS hzST⟩
    · exact ⟨3, 1, rfl, rfl, ![0,1,1,2,0], middleComponentLimit X Y Z hYL hYR seq hseq hzS hzT⟩
    · exact ⟨3, 1, rfl, rfl, ![0,1,2,0,0], leafComponentLimit X Y Z hYL hZL hZR seq hseq hzT hzST⟩
  · intro e
    fin_cases e
    · constructor
      · intro K hK hKS
        change TendstoUniformlyOn (fun k z ↦ (oneNodeChildGauge 1 one_pos).invFun
          ((oneNodeChildGauge (s k) (hs k)).toFun z)) (fun _ ↦ normalizedTriangle.puncture 1) atTop K
        simpa only [one_mul] using relativeForwardLimit (fun _ ↦ 1) s (fun _ ↦ one_pos) hs hzS K hK hKS
      · intro K hK hKS
        change TendstoUniformlyOn (fun k z ↦ (oneNodeChildGauge (s k) (hs k)).invFun
          ((oneNodeChildGauge 1 one_pos).toFun z)) (fun _ ↦ normalizedTriangle.puncture 0) atTop K
        simpa only [one_mul] using relativeBackwardLimit (fun _ ↦ 1) s (fun _ ↦ one_pos) hs hzS K hK hKS
    · exact ⟨relativeForwardLimit s t hs ht hzT, relativeBackwardLimit s t hs ht hzT⟩

/-- On the positive cell the actual pentagon's angles vary continuously. -/
theorem parentDomain_tendsto_positive {seq : ℕ → SewingParameters 2 0} {p : SewingParameters 2 0}
    (hseq : ∀ k, SewingPositive (seq k)) (hp : SewingPositive p) (hlim : Tendsto seq atTop (𝓝 p)) :
    Tendsto (fun k ↦ parentDomain (seq k)) atTop (𝓝 (parentDomain p)) := by
  have hI : IsInducing (fun d : Domain 4 ↦ d.angle) := ⟨rfl⟩
  apply hI.tendsto_nhds_iff.mpr
  rw [tendsto_pi_nhds]
  intro i
  change Tendsto (fun k ↦ (parentDomain (seq k)).angle i) atTop (𝓝 ((parentDomain p).angle i))
  simp only [parentDomain, dite_eq_left (hseq _), dite_eq_left hp]
  have hB : Continuous boundaryCayleyAngle := continuous_boundaryCayleyAngle
  have hm : Continuous (boundaryCayleyAngle ∘ movingMark) := hB.comp continuous_movingMark
  fin_cases i
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact hm.continuousAt.tendsto.comp ((scale_tendsto hlim 0).mul (scale_tendsto hlim 1))
  · exact hm.continuousAt.tendsto.comp (scale_tendsto hlim 0)
  · exact tendsto_const_nhds

end JainFirst.NativeInterface.V2.NestedChainPlumbing

