module

public import JainFirst.Floer.AffineNeckHamiltonian
public import JainFirst.Floer.CenteredCayleyEndCharts
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.CenteredCayleyEndCharts
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.Cards.ClassInvariant3Germ

/-! Actual stable end charts with a common output frame and prescribed radii. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer Floer.UnaryStrip Floer.CayleyEnds

variable {n : ℕ}

def affineOutputAnchor (d : Domain n) (hn : 1 ≤ n) : ℝ :=
  finiteCoordinate d ⟨0,hn⟩

/-- Positive input cap radii and an exterior output radius. The doubled
input radii leave room for smooth cutoffs before the other ends. -/
structure AffineEndRadii (d : Domain n) (hn : 1 ≤ n) where
  input : Fin n → ℝ
  input_pos : ∀ i, 0 < input i
  input_separated : ∀ i j, i ≠ j →
    2 * input i + 2 * input j < ‖(finiteCoordinate d i : ℂ) - (finiteCoordinate d j : ℂ)‖
  output : ℝ
  output_wide : ∀ i, ‖(finiteCoordinate d i : ℂ) - (affineOutputAnchor d hn : ℂ)‖ + 2 * input i < output

namespace AffineEndRadii

variable {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

def center (_R : AffineEndRadii d hn) (i : Fin (n + 1)) : ℝ :=
  Fin.cases (affineOutputAnchor d hn) (finiteCoordinate d) i

def radius (i : Fin (n + 1)) : ℝ := Fin.cases R.output R.input i

private theorem output_pos : 0 < R.output :=
  (add_pos_of_nonneg_of_pos (norm_nonneg _) (mul_pos two_pos (R.input_pos ⟨0,hn⟩))).trans
    (R.output_wide ⟨0,hn⟩)

theorem radius_pos (i : Fin (n + 1)) : 0 < R.radius i :=
  Fin.cases R.output_pos R.input_pos i

/-- The explicit map in the original disc, using the common output frame. -/
def strip (i : Fin (n + 1)) (p : ℝ × ℝ) : ℂ :=
  (outputFrame d).invFun (centeredStrip (R.center i) (R.radius i) p)

private theorem strip_frame (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    (outputFrame d).toFun (R.strip i p) = centeredStrip (R.center i) (R.radius i) p :=
  (outputFrame d).inverse.2 ((centeredStrip_closed_ne_one (R.center i) (R.radius_pos i) hp).1)

theorem strip_coordinate (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    outputHalfPlaneCoordinate d (R.strip i p) =
      (R.center i : ℂ) + (R.radius i : ℂ) * stripExp p.1 p.2 := by
  unfold outputHalfPlaneCoordinate
  rw [R.strip_frame i hp]
  exact halfPlaneCoordinate_centeredStrip _ (R.radius_pos i) hp

private theorem strip_displacement (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    ‖outputHalfPlaneCoordinate d (R.strip i p) - (R.center i : ℂ)‖ = R.radius i * Real.exp (-Real.pi * p.1) := by
  rw [R.strip_coordinate i hp, add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos (R.radius_pos i), norm_stripExp]

theorem input_displacement (j : Fin n) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip false) :
    ‖outputHalfPlaneCoordinate d (R.strip j.succ p) - (finiteCoordinate d j : ℂ)‖ ≤ R.input j := by
  have he : Real.exp (-Real.pi * p.1) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) hp.1)
  change ‖outputHalfPlaneCoordinate d (R.strip j.succ p) - (R.center j.succ : ℂ)‖ ≤ _
  rw [R.strip_displacement j.succ hp.2]
  exact (mul_le_mul_of_nonneg_left he (R.input_pos j).le).trans_eq (mul_one _)

theorem output_displacement {p : ℝ × ℝ} (hp : p ∈ endHalfStrip true) :
    R.output ≤ ‖outputHalfPlaneCoordinate d (R.strip 0 p) - (affineOutputAnchor d hn : ℂ)‖ := by
  have he : 1 ≤ Real.exp (-Real.pi * p.1) :=
    Real.one_le_exp_iff.2 (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr Real.pi_pos.le) hp.1)
  change _ ≤ ‖outputHalfPlaneCoordinate d (R.strip 0 p) - (R.center 0 : ℂ)‖
  rw [R.strip_displacement 0 hp.2]
  exact (mul_one R.output).symm.trans_le (mul_le_mul_of_nonneg_left he R.output_pos.le)

private theorem framed_finite_mark (i : Fin n) :
    outputHalfPlaneCoordinate d (d.puncture i.succ) = (finiteCoordinate d i : ℂ) := by
  unfold outputHalfPlaneCoordinate
  rw [outputFrame_input]
  exact inverseCayley_cayley (z := (finiteCoordinate d i : ℂ)) (by rw [ofReal_im])

private theorem strip_mapsTo_surface (i : Fin (n + 1)) :
    MapsTo (R.strip i) (endHalfStrip (decide (i = 0))) d.surface := by
  intro p hp
  have hz := centeredStrip_closed_ne_one (R.center i) (R.radius_pos i) hp.2
  refine ⟨(outputFrame d).mapsTo_closed_inv hz.1, ?_⟩
  rintro ⟨j, h⟩
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
  · have hEq := congrArg (outputFrame d).toFun h
    rw [outputFrame_output, R.strip_frame i hp.2] at hEq
    exact hz.2 hEq.symm
  · have hEq : outputHalfPlaneCoordinate d (R.strip i p) = (finiteCoordinate d j : ℂ) := by
      rw [← h, framed_finite_mark j]
    cases i using Fin.cases with
    | zero =>
      have hd := R.output_displacement hp
      rw [hEq] at hd
      linarith [R.output_wide j, R.input_pos j]
    | succ i =>
      by_cases hi : i = j
      · subst j
        have hc := R.strip_coordinate i.succ hp.2
        rw [hEq] at hc
        change (finiteCoordinate d i : ℂ) =
          (finiteCoordinate d i : ℂ) + (R.input i : ℂ) * stripExp p.1 p.2 at hc
        have hn : (R.input i : ℂ) * stripExp p.1 p.2 = 0 := by linear_combination -hc
        exact mul_ne_zero (ofReal_ne_zero.mpr (R.input_pos i).ne') (stripExp_ne_zero _ _) hn
      · have hd := R.input_displacement i hp
        rw [hEq] at hd
        linarith [R.input_separated j i (fun h ↦ hi h.symm), R.input_pos i, R.input_pos j]

/-- The actual half-strip using this common-coordinate radius. -/
def chart (i : Fin (n + 1)) : StripLikeEnd d i := by
  let j : Fin 2 := if i = 0 then 0 else 1
  let A := scaleGauge (R.center i) (R.radius i) (R.radius_pos i) j
  let F := A.gauge.trans (outputFrame d).symm
  have hOut : (j = 0) ↔ (i = 0) := by by_cases h : i = 0 <;> simp [j,h]
  refine (canonicalEndChart j).transportMarked F ?_ hOut ?_
  · cases i using Fin.cases with
    | zero =>
      change (outputFrame d).invFun ((scaleGauge (R.center 0) (R.radius 0) (R.radius_pos 0) 0).gauge.toFun
        (canonicalDomain.puncture 0)) = d.puncture 0
      rw [puncture_zero, BoundaryAffine.gauge_one, ← outputFrame_output d]
      exact (outputFrame d).inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary 0))
    | succ k =>
      change (outputFrame d).invFun ((scaleGauge (R.center k.succ) (R.radius k.succ) (R.radius_pos k.succ) 1).gauge.toFun
        (canonicalDomain.puncture 1)) = d.puncture k.succ
      rw [scaleGauge_input]
      change (outputFrame d).invFun (realBoundaryPoint (finiteCoordinate d k)) = d.puncture k.succ
      rw [← outputFrame_input]
      exact (outputFrame d).inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary k.succ))
  · intro p hp
    change (outputFrame d).invFun (A.gauge.toFun ((canonicalEndChart j).toFun p)) ∈ d.surface
    rw [scaleGauge_strip (R.center i) (R.radius i) (R.radius_pos i) j hp.2]
    exact R.strip_mapsTo_surface i ((decide_eq_decide.mpr hOut) ▸ hp)

theorem chart_apply (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    (R.chart i).toFun p = R.strip i p := by
  unfold chart StripLikeEnd.transportMarked
  change (outputFrame d).invFun ((scaleGauge (R.center i) (R.radius i) (R.radius_pos i)
      (if i = 0 then 0 else 1)).gauge.toFun ((canonicalEndChart (if i = 0 then 0 else 1)).toFun p)) = _
  rw [scaleGauge_strip]
  · rfl
  · exact hp

private theorem output_input_disjoint (j : Fin n) {w : ℂ}
    (hOut : R.output ≤ ‖w - (affineOutputAnchor d hn : ℂ)‖)
    (hIn : ‖w - (finiteCoordinate d j : ℂ)‖ ≤ R.input j) : False := by
  have hu := norm_add_le (w - (finiteCoordinate d j : ℂ)) ((finiteCoordinate d j : ℂ) - (affineOutputAnchor d hn : ℂ))
  rw [sub_add_sub_cancel] at hu
  linarith [R.output_wide j,R.input_pos j]

theorem chart_separated : Pairwise fun i j ↦
    Disjoint ((R.chart i).toFun '' endHalfStrip (decide (i = 0)))
      ((R.chart j).toFun '' endHalfStrip (decide (j = 0))) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro z ⟨p,hp,hpz⟩ ⟨q,hq,hqz⟩
  rw [R.chart_apply i hp.2] at hpz
  rw [R.chart_apply j hq.2] at hqz
  cases i using Fin.cases with
  | zero =>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
    · exact hij rfl
    · have hO := R.output_displacement hp
      have hI := R.input_displacement j hq
      rw [hpz] at hO
      rw [hqz] at hI
      exact R.output_input_disjoint j hO hI
  | succ i =>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
    · have hO := R.output_displacement hq
      have hI := R.input_displacement i hp
      rw [hqz] at hO
      rw [hpz] at hI
      exact R.output_input_disjoint i hO hI
    · have hP := R.input_displacement i hp
      have hQ := R.input_displacement j hq
      rw [hpz] at hP
      rw [hqz] at hQ
      let w := outputHalfPlaneCoordinate d z
      have hd := norm_add_le ((finiteCoordinate d i : ℂ) - w) (w - (finiteCoordinate d j : ℂ))
      rw [sub_add_sub_cancel, norm_sub_rev (finiteCoordinate d i : ℂ) w] at hd
      linarith [R.input_separated i j (fun h ↦ hij (congrArg Fin.succ h)), R.input_pos i,R.input_pos j]

end AffineEndRadii
end JainFirst.NativeInterface.V2.MarkedAffineSplice
