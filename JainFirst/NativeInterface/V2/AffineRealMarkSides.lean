module

public import JainFirst.NativeInterface.V2.AffineSewingCoordinates
public import JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.NestedChainPlumbing
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.Floer.V5.Cards.ClassInvariantDomains
import all JainFirst.Floer.Disc
import all JainFirst.Floer.Polygon
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
The output frame identifies every actual open side with its real interval.
An apparent limit at infinity escapes every bounded real interval.
-/

open Complex Filter Function Metric Set TauCeti
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

/-- The actual increasing finite coordinates of a marked domain. -/
def realBoundaryMarks (d : PolygonDomain (n + 1)) : RealBoundaryMarks n :=
  ⟨finiteCoordinate d, coordinate_strictMono d⟩

private theorem framedMarks_angle (d : PolygonDomain (n + 1)) (i : Fin (n + 1 + 1)) :
    (realBoundaryMarks d).domain.angle i = d.angle i - d.angle 0 := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change 0 = d.angle 0 - d.angle 0
    exact (sub_self _).symm
  · change boundaryCayleyAngle (finiteCoordinate d j) = d.angle j.succ - d.angle 0
    exact boundaryCayleyAngle_coordinate (angle_gap_mem d j)

private theorem framedMarks_sideStart (d : PolygonDomain (n + 1)) (i : Fin (n + 1 + 1)) :
    Floer.V5.sideStart (realBoundaryMarks d).domain i = Floer.V5.sideStart d i - d.angle 0 := by
  unfold Floer.V5.sideStart
  split
  · rw [framedMarks_angle]
    ring
  · exact framedMarks_angle d _

private theorem outputFrame_phase (d : PolygonDomain (n + 1)) (t : ℝ) :
    (outputFrame d).toFun (phase t) = phase (t - d.angle 0) := by
  rw [DomainTree.outputFrame_toFun_eq]
  change (phase (d.angle 0))⁻¹ * phase t = _
  rw [mul_comm, ← div_eq_mul_inv, ← phase_sub]

/-- A side preceding any finite input and the wrapped output side use exactly
the corresponding ordered real interval. -/
theorem outputFrame_side_eq_image (d : PolygonDomain (n + 1)) (i : Fin (n + 1 + 1)) :
    (outputFrame d).toFun '' d.side i = realBoundaryPoint '' (realBoundaryMarks d).interval i := by
  let M := realBoundaryMarks d
  rw [← M.side_eq_image i]
  change (outputFrame d).toFun '' (phase '' Ioo (Floer.V5.sideStart d i) (d.angle i)) =
    phase '' Ioo (Floer.V5.sideStart M.domain i) (M.domain.angle i)
  rw [framedMarks_sideStart d i, framedMarks_angle d i]
  ext z
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t-d.angle 0, ⟨sub_lt_sub_right ht.1 _, sub_lt_sub_right ht.2 _⟩,
      (outputFrame_phase d t).symm⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨phase (t+d.angle 0), ⟨t+d.angle 0, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩, ?_⟩
    rw [outputFrame_phase, add_sub_cancel_right]

theorem realBoundaryPoint_ne_one (x : ℝ) : realBoundaryPoint x ≠ 1 :=
  (bijOn_sub_I_div_add_I_im_nonneg.mapsTo (show 0 ≤ (x : ℂ).im by simp)).2

theorem tendsto_real_of_tendsto_realBoundaryPoint {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (realBoundaryPoint ∘ f) atTop (𝓝 (realBoundaryPoint a))) : Tendsto f atTop (𝓝 a) := by
  have hg : ContinuousAt (fun z : ℂ ↦ (inverseCayley z).re) (realBoundaryPoint a) :=
    Complex.continuous_re.continuousAt.comp (inverseCayley_continuousAt (realBoundaryPoint_ne_one a))
  have hm (x : ℝ) : (inverseCayley (realBoundaryPoint x)).re = x := by
    change (inverseCayley (cayley (x : ℂ))).re = x
    rw [inverseCayley_cayley (by simp), ofReal_re]
  have H := hg.tendsto.comp h
  simpa only [Function.comp_def, hm] using H

theorem eventually_avoids_Icc_of_tendsto_realBoundaryPoint_one {f : ℕ → ℝ} {a b : ℝ}
    (h : Tendsto (realBoundaryPoint ∘ f) atTop (𝓝 1)) : ∀ᶠ k in atTop, f k ∉ Icc a b := by
  let K := realBoundaryPoint '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image NestedChainPlumbing.realBoundaryPoint_continuous
  have h1 : (1 : ℂ) ∈ Kᶜ := by
    rintro ⟨x,_,hx⟩
    exact realBoundaryPoint_ne_one x hx
  filter_upwards [h.eventually (hK.isClosed.isOpen_compl.mem_nhds h1)] with k hk
  exact fun h ↦ hk (mem_image_of_mem _ h)

namespace RealBoundaryMarks

private theorem eventually_lt_of_escape_left {f g : ℕ → ℝ} {y : ℝ}
    (hf : Tendsto (realBoundaryPoint ∘ f) atTop (𝓝 1)) (hg : Tendsto g atTop (𝓝 y))
    (hlt : ∀ k, f k < g k) (x : ℝ) : ∀ᶠ k in atTop, f k < x := by
  filter_upwards [eventually_avoids_Icc_of_tendsto_realBoundaryPoint_one (a := x) (b := y+1) hf,
    hg.eventually (Iio_mem_nhds (lt_add_of_pos_right y zero_lt_one))] with k hK hgk
  exact lt_of_not_ge fun h ↦ hK ⟨h, ((hlt k).trans hgk).le⟩

private theorem eventually_lt_of_escape_right {f g : ℕ → ℝ} {y : ℝ}
    (hf : Tendsto (realBoundaryPoint ∘ f) atTop (𝓝 1)) (hg : Tendsto g atTop (𝓝 y))
    (hlt : ∀ k, g k < f k) (x : ℝ) : ∀ᶠ k in atTop, x < f k := by
  filter_upwards [eventually_avoids_Icc_of_tendsto_realBoundaryPoint_one (a := y-1) (b := x) hf,
    hg.eventually (Ioi_mem_nhds (sub_lt_self y zero_lt_one))] with k hK hgk
  exact lt_of_not_ge fun h ↦ hK ⟨(hgk.trans (hlt k)).le, h⟩

private theorem inputInterval_upper {s : ℕ} {m : RealBoundaryMarks s} {i : Fin (s+1)} {x : ℝ}
    (hx : x ∈ m.interval i.succ) : x < m.coordinate i := by
  simp only [interval, Fin.cases_succ] at hx
  split at hx
  · exact hx
  · exact hx.2

private theorem inputInterval_lower {s : ℕ} {m : RealBoundaryMarks s} {i t : Fin (s+1)} {x : ℝ}
    (hx : x ∈ m.interval i.succ) (ht : t < i) : m.coordinate t < x := by
  have hNe : i.val ≠ 0 := by
    change t.val < i.val at ht
    omega
  have h : t ≤ previous i := by
    change t.val ≤ i.val - 1
    change t.val < i.val at ht
    omega
  change x ∈ (if i.val = 0 then Iio (m.coordinate i) else Ioo (m.coordinate (previous i)) (m.coordinate i)) at hx
  rw [ite_eq_right hNe] at hx
  exact (m.ordered.monotone h).trans_lt hx.1

/-- The side preceding the first mark of a finite cluster contains every
strict interior point of the limiting corresponding interval, eventually. -/
theorem interval_preceding_first_cluster {r s : ℕ}
    (pulled : ℕ → RealBoundaryMarks r) (m : RealBoundaryMarks s) (π : Fin (r+2) → Fin (s+2))
    (hπ : ∀ f : Fin (r+1), Tendsto (fun k ↦ (pulled k).domain.puncture f.succ) atTop
      (𝓝 (m.domain.puncture (π f.succ))))
    (i : Fin (s+1)) (j : Fin (r+1)) (hj : π j.succ = i.succ)
    (hfirst : ∀ f < j, π f.succ ≠ i.succ) {x : ℝ} (hx : x ∈ m.interval i.succ) :
    ∀ᶠ k in atTop, x ∈ (pulled k).interval j.succ := by
  have hU' := hπ j
  rw [hj, m.puncture_succ] at hU'
  simp only [RealBoundaryMarks.puncture_succ] at hU'
  have hU := tendsto_real_of_tendsto_realBoundaryPoint hU'
  have hUpper := hU.eventually (Ioi_mem_nhds (inputInterval_upper hx))
  by_cases h0 : j.val = 0
  · filter_upwards [hUpper] with k hk
    simpa only [interval, Fin.cases_succ, ite_eq_left h0, mem_Iio] using hk
  · let f := previous j
    have hf : f < j := Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.zero_lt_one
    have hL := hπ f
    simp only [RealBoundaryMarks.puncture_succ] at hL
    have H : ∀ᶠ k in atTop, (pulled k).coordinate f < x := by
      cases hh : π f.succ using Fin.cases with
      | zero =>
        rw [hh, m.puncture_zero] at hL
        exact eventually_lt_of_escape_left hL hU (fun k ↦ (pulled k).ordered hf) x
      | succ t =>
        rw [hh, m.puncture_succ] at hL
        have hT := tendsto_real_of_tendsto_realBoundaryPoint hL
        have hle : m.coordinate t ≤ m.coordinate i := le_of_tendsto_of_tendsto hT hU
          (Eventually.of_forall fun k ↦ ((pulled k).ordered hf).le)
        have hne : t ≠ i := fun ht ↦ hfirst f hf (hh.trans (congrArg Fin.succ ht))
        have ht := lt_of_le_of_ne (m.ordered.le_iff_le.1 hle) hne
        exact hT.eventually (Iio_mem_nhds (inputInterval_lower hx ht))
    filter_upwards [H,hUpper] with k hk hku
    simpa only [interval, Fin.cases_succ, ite_eq_right h0, mem_Ioo, f] using And.intro hk hku

/-- The side after a finite mark, with the wrap only after the final mark. -/
def sideAfter (j : Fin (r+1)) : Fin (r+2) :=
  if h : j.val+1 < r+1 then (⟨j.val+1,h⟩ : Fin (r+1)).succ else 0

theorem sideLabels_sideAfter {O : Type} (X : Fin (r+2) → O) (j : Fin (r+1)) :
    FloerGeometry.sideLabels X (sideAfter j) = X j.succ := by
  unfold sideAfter
  split
  · rfl
  · rename_i h
    have hj : (Fin.last (r+1) : Fin (r+2)) = j.succ := Fin.ext (by have := j.isLt; simp only [Fin.val_last, Fin.val_succ]; omega)
    exact congrArg X hj

/-- The interval after the last mark of the final finite cluster contains
every strict interior point of the target's wrapped output side, eventually. -/
theorem interval_after_last_cluster {r s : ℕ}
    (pulled : ℕ → RealBoundaryMarks r) (m : RealBoundaryMarks s) (π : Fin (r+2) → Fin (s+2))
    (hπ : ∀ f : Fin (r+1), Tendsto (fun k ↦ (pulled k).domain.puncture f.succ) atTop
      (𝓝 (m.domain.puncture (π f.succ))))
    (j : Fin (r+1)) (hj : π j.succ = (Fin.last s).succ)
    (hlast : ∀ f, j < f → π f.succ ≠ (Fin.last s).succ) {x : ℝ} (hx : x ∈ m.interval 0) :
    ∀ᶠ k in atTop, x ∈ (pulled k).interval (sideAfter j) := by
  have hL' := hπ j
  rw [hj, m.puncture_succ] at hL'
  simp only [RealBoundaryMarks.puncture_succ] at hL'
  have hL := tendsto_real_of_tendsto_realBoundaryPoint hL'
  change m.coordinate (Fin.last s) < x at hx
  have hLower := hL.eventually (Iio_mem_nhds hx)
  by_cases h0 : j.val+1 < r+1
  · let f : Fin (r+1) := ⟨j.val+1,h0⟩
    have hf : j < f := Nat.lt_succ_self _
    have hZero : π f.succ = 0 := by
      cases hh : π f.succ using Fin.cases with
      | zero => rfl
      | succ t =>
        have hT := hπ f
        rw [hh, m.puncture_succ] at hT
        simp only [RealBoundaryMarks.puncture_succ] at hT
        have h := tendsto_real_of_tendsto_realBoundaryPoint hT
        have hle := le_of_tendsto_of_tendsto hL h (Eventually.of_forall fun k ↦ ((pulled k).ordered hf).le)
        have ht : t = Fin.last s := le_antisymm (Fin.le_last _) (m.ordered.le_iff_le.1 hle)
        exact (hlast f hf (hh.trans (congrArg Fin.succ ht))).elim
    have hU := hπ f
    rw [hZero, m.puncture_zero] at hU
    simp only [RealBoundaryMarks.puncture_succ] at hU
    have H := eventually_lt_of_escape_right hU hL (fun k ↦ (pulled k).ordered hf) x
    have hp : previous f = j := Fin.ext (by simp [previous, f])
    have hf₀ : f.val ≠ 0 := Nat.succ_ne_zero _
    have hNext : sideAfter j = f.succ := by
      unfold sideAfter
      rw [dite_eq_left h0]
    filter_upwards [hLower,H] with k hk hku
    rw [hNext]
    change x ∈ (if f.val = 0 then Iio ((pulled k).coordinate f)
      else Ioo ((pulled k).coordinate (previous f)) ((pulled k).coordinate f))
    rw [ite_eq_right hf₀, hp]
    exact ⟨hk,hku⟩
  · have hj' : j = Fin.last r := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    filter_upwards [hLower] with k hk
    simpa only [hj', sideAfter, dite_eq_right (show ¬ (Fin.last r).val+1 < r+1 by simp), interval,
      Fin.cases_zero, mem_Ioi] using hk

end RealBoundaryMarks

/-- The limiting interval endpoints determine the actual labelled parent side
of every point on a stable reference side. -/
theorem labelledSides_of_affine_clusterExtrema {O : Type} {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (X : Fin (n+1) → O) (Y : Fin (m+1) → O)
    (ds : ℕ → PolygonDomain n) (d : PolygonDomain m) (φ : ℕ → DiscAutomorphism)
    (π : Fin (n+1) → Fin (m+1)) (F : ℕ → BoundaryAffine) (c : ℕ → Fin n → ℝ)
    (hOrder : ∀ k, StrictMono (c k))
    (hCoordinates : ∀ k j, finiteCoordinate (ds k) j = (F k).apply (c k j))
    (hForward : ∀ k x, (outputFrame (ds k)).toFun ((φ k).toFun ((outputFrame d).invFun (realBoundaryPoint x))) =
      realBoundaryPoint ((F k).apply x))
    (hPull : ∀ k j, (outputFrame d).toFun ((φ k).invFun ((ds k).puncture j.succ)) = realBoundaryPoint (c k j))
    (hπ : ∀ j, Tendsto (fun k ↦ (φ k).invFun ((ds k).puncture j)) atTop (𝓝 (d.puncture (π j))))
    (hfirst : ∀ i : Fin m, ∃ j : Fin n, π j.succ = i.succ ∧
      (∀ f : Fin n, f < j → π f.succ ≠ i.succ) ∧ X j.castSucc = Y i.castSucc)
    (hlast : ∀ i : Fin m, i.val+1 = m → ∃ j : Fin n, π j.succ = i.succ ∧
      (∀ f : Fin n, j < f → π f.succ ≠ i.succ) ∧ X j.succ = Y (Fin.last m)) :
    ∀ i z, z ∈ d.side i → ∀ᶠ k in atTop,
      ∃ j, (φ k).toFun z ∈ (ds k).side j ∧ FloerGeometry.sideLabels X j = FloerGeometry.sideLabels Y i := by
  cases n with
  | zero => omega
  | succ r =>
    cases m with
    | zero => omega
    | succ s =>
      let P (k : ℕ) : RealBoundaryMarks r := ⟨c k, hOrder k⟩
      let M := realBoundaryMarks d
      have hMark (i : Fin (s+2)) : (outputFrame d).toFun (d.puncture i) = M.domain.puncture i := by
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · rw [outputFrame_output, M.puncture_zero]
        · rw [outputFrame_input, M.puncture_succ]
          rfl
      have hπ' (i : Fin (r+1)) : Tendsto (fun k ↦ (P k).domain.puncture i.succ) atTop
          (𝓝 (M.domain.puncture (π i.succ))) := by
        have H := (DomainTree.outputFrame_toFun_continuous d).continuousAt.tendsto.comp (hπ i.succ)
        rw [hMark] at H
        exact H.congr (fun k ↦ (hPull k i).trans ((P k).puncture_succ i).symm)
      intro i z hz
      have hzC := (d.side_subset_surface i hz).1
      have hx₀ := mem_image_of_mem (outputFrame d).toFun hz
      rw [outputFrame_side_eq_image] at hx₀
      obtain ⟨x,hx,he⟩ := hx₀
      have hzF : (outputFrame d).invFun (realBoundaryPoint x) = z := by
        rw [he, (outputFrame d).inverse.1 hzC]
      have hSide (k : ℕ) (j : Fin (r+2)) (hj : x ∈ (P k).interval j) : (φ k).toFun z ∈ (ds k).side j := by
        have hI := ((P k).mem_interval_iff (m' := realBoundaryMarks (ds k))
          (F k).strictMono_apply (hCoordinates k) j x).2 hj
        have H := mem_image_of_mem realBoundaryPoint hI
        rw [← outputFrame_side_eq_image] at H
        obtain ⟨w,hw,hW⟩ := H
        have hF := hForward k x
        rw [hzF] at hF
        have hwz := (outputFrame (ds k)).inverse.1.injOn ((ds k).side_subset_surface j hw).1
          ((φ k).mapsTo_closed hzC) (hW.trans hF.symm)
        rwa [← hwz]
      cases i using Fin.cases with
      | zero =>
        obtain ⟨j,hj,hEnd,hLabel⟩ := hlast (Fin.last s) (by simp)
        filter_upwards [RealBoundaryMarks.interval_after_last_cluster P M π hπ' j hj hEnd hx] with k hk
        refine ⟨RealBoundaryMarks.sideAfter j, hSide k _ hk, ?_⟩
        rw [RealBoundaryMarks.sideLabels_sideAfter]
        exact hLabel
      | succ i =>
        obtain ⟨j,hj,hStart,hLabel⟩ := hfirst i
        filter_upwards [RealBoundaryMarks.interval_preceding_first_cluster P M π hπ' i j hj hStart hx] with k hk
        exact ⟨j.succ, hSide k _ hk, hLabel⟩

end JainFirst.NativeInterface.V2

