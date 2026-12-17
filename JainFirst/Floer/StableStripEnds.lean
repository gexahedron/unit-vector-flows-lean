module

public import JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.Cards.ClassInvariant3Germ
import all JainFirst.Floer.Cards.ClassInvariant3Log
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.StableExtraction3Automorphisms
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
An actual disjoint system of marked-disc ends. Use the unary input chart at
each mark and rectify the output by the holomorphic half-turn of the strip.
The common cutoff depends on positive angular and chord gaps.
-/

open Complex Filter Function Metric Set TauCeti Topology
open scoped BigOperators ContDiff Topology

public noncomputable section

namespace JainFirst.Floer.StableStrip

open Floer Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false

private def previousAngle {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) : ℝ :=
  if i.val = 0 then d.angle (Fin.last n) - 2 * Real.pi
    else d.angle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

private def angularGap {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) : ℝ :=
  d.angle i - previousAngle d i

private theorem angularGap_pos {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    0 < angularGap d i := by
  unfold angularGap previousAngle
  split_ifs with h
  · linarith [d.angle_lt (Fin.last n), d.angle_nonneg i]
  · apply sub_pos.mpr
    apply d.ordered
    exact Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one

private def chordSq {n : ℕ} (d : PolygonDomain n) (i j : Fin (n + 1)) : ℝ :=
  Complex.normSq (d.puncture i - d.puncture j)

private def cutoffWeight {n : ℕ} (d : PolygonDomain n) : ℝ :=
  1 + (∑ i, (angularGap d i)⁻¹) + ∑ i, ∑ j, (chordSq d i j)⁻¹

private theorem one_le_cutoffWeight {n : ℕ} (d : PolygonDomain n) : 1 ≤ cutoffWeight d := by
  have ha : 0 ≤ ∑ i, (angularGap d i)⁻¹ :=
    Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (angularGap_pos d i)).le
  have hc : 0 ≤ ∑ i, ∑ j, (chordSq d i j)⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      inv_nonneg.mpr (Complex.normSq_nonneg _)
  unfold cutoffWeight
  linarith

private theorem cutoffWeight_pos {n : ℕ} (d : PolygonDomain n) : 0 < cutoffWeight d :=
  zero_lt_one.trans_le (one_le_cutoffWeight d)

/-- The radius parameter in the Cayley coordinate of each end. -/
def stableEndRadius {n : ℕ} (d : PolygonDomain n) : ℝ := 1 / (16 * cutoffWeight d)

/-- A common length cutoff for all the ends of the marked polygon. -/
def stableEndCutoff {n : ℕ} (d : PolygonDomain n) : ℝ :=
  Real.log (16 * cutoffWeight d) / Real.pi

private theorem exp_neg_stableEndCutoff {n : ℕ} (d : PolygonDomain n) :
    Real.exp (-Real.pi * stableEndCutoff d) = stableEndRadius d := by
  have ha : 0 < 16 * cutoffWeight d := mul_pos (by norm_num) (cutoffWeight_pos d)
  rw [stableEndCutoff, show -Real.pi * (Real.log (16 * cutoffWeight d) / Real.pi) =
    -Real.log (16 * cutoffWeight d) by field_simp [Real.pi_ne_zero],
    Real.exp_neg, Real.exp_log ha, stableEndRadius, one_div]

theorem stableEndRadius_pos {n : ℕ} (d : PolygonDomain n) : 0 < stableEndRadius d :=
  one_div_pos.mpr (mul_pos (by norm_num) (cutoffWeight_pos d))

private theorem stableEndRadius_le_of_inv_le {n : ℕ} (d : PolygonDomain n) {a : ℝ} (ha : 0 < a)
    (hw : a⁻¹ ≤ cutoffWeight d) : stableEndRadius d ≤ a / 16 := by
  unfold stableEndRadius
  apply (div_le_iff₀ (mul_pos (by norm_num) (cutoffWeight_pos d))).mpr
  calc
    1 = a⁻¹ * a := (inv_mul_cancel₀ ha.ne').symm
    _ ≤ cutoffWeight d * a := mul_le_mul_of_nonneg_right hw ha.le
    _ = a / 16 * (16 * cutoffWeight d) := by ring

theorem stableEndRadius_three_mul_lt_two {n : ℕ} (d : PolygonDomain n) :
    3 * stableEndRadius d < 2 := by
  have h := stableEndRadius_le_of_inv_le d (a := 1) one_pos
    (by rw [inv_one]; exact one_le_cutoffWeight d)
  linarith

private theorem stableEndRadius_le_angularGap {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    stableEndRadius d ≤ angularGap d i / 16 := by
  apply stableEndRadius_le_of_inv_le d (angularGap_pos d i)
  have hi : (angularGap d i)⁻¹ ≤ ∑ j, (angularGap d j)⁻¹ :=
    Finset.single_le_sum (f := fun j ↦ (angularGap d j)⁻¹)
      (fun j _ ↦ (inv_pos.mpr (angularGap_pos d j)).le) (Finset.mem_univ i)
  have hc : 0 ≤ ∑ j, ∑ k, (chordSq d j k)⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Complex.normSq_nonneg _)
  unfold cutoffWeight
  linarith

private theorem puncture_inj {n : ℕ} (d : PolygonDomain n) : Injective d.puncture := by
  intro i j h
  apply d.ordered.injective
  exact Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
    ⟨d.angle_nonneg i, d.angle_lt i⟩ ⟨d.angle_nonneg j, d.angle_lt j⟩ (Subtype.ext h)

private theorem stableEndRadius_le_chordSq {n : ℕ} (d : PolygonDomain n) {i j : Fin (n + 1)} (hij : i ≠ j) :
    stableEndRadius d ≤ chordSq d i j / 16 := by
  have hne : d.puncture i - d.puncture j ≠ 0 :=
    sub_ne_zero.mpr ((puncture_inj d).ne hij)
  have hpos : 0 < chordSq d i j := by
    unfold chordSq
    rw [Complex.normSq_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  apply stableEndRadius_le_of_inv_le d hpos
  have hj : (chordSq d i j)⁻¹ ≤ ∑ k, (chordSq d i k)⁻¹ :=
    Finset.single_le_sum (f := fun k ↦ (chordSq d i k)⁻¹)
      (fun _ _ ↦ inv_nonneg.mpr (Complex.normSq_nonneg _)) (Finset.mem_univ j)
  have hi : (∑ k, (chordSq d i k)⁻¹) ≤ ∑ l, ∑ k, (chordSq d l k)⁻¹ :=
    Finset.single_le_sum (f := fun l ↦ ∑ k, (chordSq d l k)⁻¹)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Complex.normSq_nonneg _))
      (Finset.mem_univ i)
  have ha : 0 ≤ ∑ k, (angularGap d k)⁻¹ :=
    Finset.sum_nonneg fun k _ ↦ (inv_pos.mpr (angularGap_pos d k)).le
  unfold cutoffWeight
  linarith

private theorem puncture_norm {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    ‖d.puncture i‖ = 1 := mem_sphere_zero_iff_norm.1 (d.puncture_mem_discBoundary i)

/-- A common radius bound with room for enlarged end neighborhoods. -/
theorem stableEndRadius_chord {n : ℕ} (d : PolygonDomain n) {i j : Fin (n + 1)} (hij : i ≠ j) :
    6 * stableEndRadius d < dist (d.puncture i) (d.puncture j) := by
  let t := dist (d.puncture i) (d.puncture j)
  have hp : 0 < t := dist_pos.mpr ((puncture_inj d).ne hij)
  have ht : t ≤ 2 := by
    have h := dist_triangle (d.puncture i) 0 (d.puncture j)
    change dist (d.puncture i) (d.puncture j) ≤ 2
    simpa only [dist_zero_right, dist_zero_left, puncture_norm,
      show (1 : ℝ) + 1 = 2 by norm_num] using h
  have hr := stableEndRadius_le_chordSq d hij
  change stableEndRadius d ≤ Complex.normSq (d.puncture i - d.puncture j) / 16 at hr
  rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm] at hr
  have hsq : t ^ 2 ≤ 2 * t := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right ht hp.le
  change 6 * stableEndRadius d < t
  change stableEndRadius d ≤ t ^ 2 / 16 at hr
  nlinarith only [hr, hsq, hp]

/-- Use the positive end coordinates at either an input or an output. -/
def rectifiedPair (out : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if out then (-p.1, 1 - p.2) else p

private theorem rectifiedPair_involutive (out : Bool) : Involutive (rectifiedPair out) := by
  cases out <;> intro p <;> ext <;> simp [rectifiedPair]

private theorem rectifiedPair_mem (out : Bool) (p : ℝ × ℝ) :
    rectifiedPair out p ∈ endHalfStrip false ↔ p ∈ endHalfStrip out := by
  cases out
  · rfl
  · change (0 ≤ -p.1 ∧ 1 - p.2 ∈ Icc 0 1) ↔ p.1 ≤ 0 ∧ p.2 ∈ Icc 0 1
    constructor <;> rintro ⟨h, hlo, hhi⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

private theorem rectifiedPair_time {p : ℝ × ℝ} (out : Bool) (ht : p.2 ∈ Icc (0 : ℝ) 1) :
    (rectifiedPair out p).2 ∈ Icc (0 : ℝ) 1 := by
  cases out
  · exact ht
  · exact ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

private theorem rectifiedPair_time_interior {p : ℝ × ℝ} (out : Bool)
    (ht : p.2 ∈ Ioo (0 : ℝ) 1) : (rectifiedPair out p).2 ∈ Ioo (0 : ℝ) 1 := by
  cases out
  · exact ht
  · exact ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩

private theorem rectifiedPair_complex (out : Bool) (p : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (rectifiedPair out p) =
      stripRectification out (Complex.equivRealProdCLM.symm p) := by
  have h := (stripRectification_stripPoint out p.1 p.2).symm
  cases out <;> simpa [rectifiedPair, Complex.equivRealProdCLM_symm_apply, stripPoint] using h

private def endComplex (ζ : ℂ) (a : ℝ) (out : Bool) (z : ℂ) : ℂ :=
  -ζ * shiftedComplexChart a (stripRectification out z)

private def endFun (ζ : ℂ) (a : ℝ) (out : Bool) : ℝ × ℝ → ℂ :=
  endComplex ζ a out ∘ Complex.equivRealProdCLM.symm

private theorem endFun_eq (ζ : ℂ) (a : ℝ) (out : Bool) (p : ℝ × ℝ) :
    endFun ζ a out p = -ζ * shiftedStripChart a (rectifiedPair out p) := by
  simp only [endFun, endComplex, Function.comp_apply, shiftedStripChart, rectifiedPair_complex]

private theorem analyticAt_endComplex (ζ : ℂ) (a : ℝ) (out : Bool) {p : ℝ × ℝ}
    (ht : p.2 ∈ Icc (0 : ℝ) 1) :
    AnalyticAt ℂ (endComplex ζ a out) (Complex.equivRealProdCLM.symm p) := by
  have hr : AnalyticAt ℂ (stripRectification out) (Complex.equivRealProdCLM.symm p) := by
    cases out
    · change AnalyticAt ℂ id _
      exact analyticAt_id
    · change AnalyticAt ℂ (fun z : ℂ ↦ -z + I) _
      fun_prop
  have h := analyticAt_shiftedComplexChart a (p := rectifiedPair out p) (rectifiedPair_time out ht)
  rw [rectifiedPair_complex] at h
  exact analyticAt_const.mul (h.comp hr)

private theorem shiftedInput_neighborhood (a : ℝ) :
    shiftedStripChart a '' endHalfStrip false ∈ 𝓝[canonicalDomain.surface] (-1 : ℂ) := by
  let C := canonicalEndChart 1
  let K := Icc (0 : ℝ) (max 0 (a - 1)) ×ˢ Icc (0 : ℝ) 1
  have hsub : K ⊆ endHalfStrip false := fun _ hp ↦ ⟨hp.1.1, hp.2⟩
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hclosed := (hK.image_of_continuousOn (C.smooth.continuousOn.mono hsub)).isClosed
  have hexclude : (-1 : ℂ) ∉ C.toFun '' K := by
    rintro ⟨p, hp, hz⟩
    exact (C.mapsTo_surface (hsub hp)).2 ⟨1, puncture_one.trans hz.symm⟩
  have hN : C.toFun '' endHalfStrip false ∈ 𝓝[canonicalDomain.surface] (-1 : ℂ) := by
    simpa only [puncture_one, show decide ((1 : Fin 2) = 0) = false by decide] using C.neighborhood
  filter_upwards [hN, nhdsWithin_le_nhds (hclosed.isOpen_compl.mem_nhds hexclude)] with z hz hzc
  obtain ⟨p, hp, hpz⟩ := hz
  have hlen : a - 1 ≤ p.1 := by
    by_contra! h
    exact hzc ⟨p, ⟨⟨hp.1, h.le.trans (le_max_right _ _)⟩, hp.2⟩, hpz⟩
  refine ⟨(p.1 + 1 - a, p.2), ⟨by change 0 ≤ p.1 + 1 - a; linarith, hp.2⟩, ?_⟩
  rw [shiftedStripChart_apply, sub_add_cancel]
  simpa only [C, canonicalEndChart_apply, endOffset,
    ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] using hpz

private theorem shiftedStripChart_surface (a : ℝ) {p : ℝ × ℝ} (ht : p.2 ∈ Icc (0 : ℝ) 1) :
    shiftedStripChart a p ∈ canonicalDomain.surface := by
  rw [shiftedStripChart_apply]
  exact fullStripChart_mapsTo ht

private theorem rotate_end_dist {ζ : ℂ} (hζ : ‖ζ‖ = 1) (z : ℂ) :
    dist ζ (-ζ * z) = dist (-1 : ℂ) z := by
  rw [dist_eq_norm, dist_eq_norm]
  rw [show ζ - -ζ * z = -ζ * (-1 - z) by ring, norm_mul, norm_neg, hζ, one_mul]

private theorem cayley_dist_input {w : ℂ} (hw : 0 ≤ w.im) :
    dist (-1 : ℂ) (toDisc w) ≤ 2 * ‖w‖ := by
  have hden := add_I_ne_zero_of_im_nonneg hw
  have hlo : 1 ≤ ‖w + I‖ :=
    (show 1 ≤ (w + I).im by simp only [add_im, I_im]; linarith).trans
      ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  rw [dist_comm, dist_eq_norm, sub_neg_eq_add,
    show toDisc w + 1 = 2 * w / (w + I) by unfold toDisc; field_simp; ring,
    norm_div, norm_mul, Complex.norm_two]
  exact div_le_self (by positivity) hlo

private theorem endFun_dist {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip (decide (i = 0))) :
    dist (d.puncture i) (endFun (d.puncture i) (stableEndCutoff d) (decide (i = 0)) p) ≤
      2 * stableEndRadius d := by
  let q := rectifiedPair (decide (i = 0)) p
  have hq : q ∈ endHalfStrip false := (rectifiedPair_mem _ _).mpr hp
  rw [endFun_eq, rotate_end_dist (puncture_norm d i)]
  change dist (-1 : ℂ) (shiftedStripChart (stableEndCutoff d) q) ≤ _
  rw [shiftedStripChart_apply, fullStripChart]
  refine (cayley_dist_input (stripExp_im_nonneg hq.2)).trans ?_
  rw [norm_stripExp, ← exp_neg_stableEndCutoff d]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  nlinarith only [Real.pi_pos, show 0 ≤ q.1 from hq.1]

private theorem endFun_tendsto {ζ : ℂ} (hζ : ‖ζ‖ = 1) (a : ℝ) (out : Bool) :
    TendstoUniformlyOn (fun s t ↦ endFun ζ a out (s, t)) (fun _ ↦ ζ)
      (endFilter out) (Icc (0 : ℝ) 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have h := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_input a) ε hε
  cases out
  · exact h.mono fun s hs t ht ↦ by
      rw [endFun_eq, rotate_end_dist hζ]
      exact hs t ht
  · have hneg : Tendsto (fun s : ℝ ↦ -s) atBot atTop := tendsto_neg_atBot_atTop
    exact (hneg.eventually h).mono fun s hs t ht ↦ by
      rw [endFun_eq, rotate_end_dist hζ]
      exact hs (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

private theorem endFun_neighborhood {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) (a : ℝ) :
    endFun (d.puncture i) a (decide (i = 0)) '' endHalfStrip (decide (i = 0)) ∈
      𝓝[d.surface] (d.puncture i) := by
  let ζ := d.puncture i
  let g := StableExtraction.rotationDisc (-ζ) (by rw [norm_neg]; exact puncture_norm d i)
  have hcenter : g.toFun (-1 : ℂ) = ζ := by
    change -ζ * -1 = ζ
    ring
  have hcenterInv : g.invFun ζ = -1 := by
    rw [← hcenter, g.inverse.1 (show (-1 : ℂ) ∈ closedDisc by simp)]
  have hζ : ζ ∈ closedDisc := sphere_subset_closedBall (d.puncture_mem_discBoundary i)
  have ht : Tendsto g.invFun (𝓝[d.surface] ζ) (𝓝 (-1 : ℂ)) := by
    rw [← hcenterInv]
    exact ((g.continuous_inv ζ hζ).mono (show d.surface ⊆ closedDisc from fun _ hz ↦ hz.1)).tendsto
  have hnot : ∀ᶠ z in 𝓝[d.surface] ζ, g.invFun z ≠ 1 := by
    have hne : (-1 : ℂ) ∉ {(1 : ℂ)} :=
      fun h ↦ (show (-1 : ℂ) ≠ 1 by norm_num) (Set.mem_singleton_iff.mp h)
    exact ht.eventually (isClosed_singleton.isOpen_compl.mem_nhds hne)
  have hmem : ∀ᶠ z in 𝓝[d.surface] ζ, g.invFun z ∈ canonicalDomain.surface := by
    filter_upwards [hnot, self_mem_nhdsWithin (s := d.surface) (a := ζ)] with z h1 hz
    refine mem_canonicalSurface.mpr ⟨g.mapsTo_closed_inv hz.1, h1, ?_⟩
    intro h
    have he := g.inverse.2 hz.1
    rw [h, hcenter] at he
    exact hz.2 ⟨i, he⟩
  have hwithin := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht hmem
  filter_upwards [hwithin.eventually (shiftedInput_neighborhood a), self_mem_nhdsWithin] with z hz hzd
  obtain ⟨q, hq, hqz⟩ := hz
  let out : Bool := decide (i = 0)
  refine ⟨rectifiedPair out q, ?_, ?_⟩
  · apply (rectifiedPair_mem out _).mp
    rw [rectifiedPair_involutive]
    exact hq
  · rw [endFun_eq, rectifiedPair_involutive]
    exact (congrArg g.toFun hqz).trans (g.inverse.2 hzd.1)

/-- Actual strip-like ends at all the indexed punctures of a marked polygon. -/
def stableEndChart {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) : StripLikeEnd d i := by
  let ζ := d.puncture i
  let a := stableEndCutoff d
  let out : Bool := decide (i = 0)
  have hζ := puncture_norm d i
  have hne : ζ ≠ 0 := norm_pos_iff.mp (hζ ▸ one_pos)
  let g := StableExtraction.rotationDisc (-ζ) (by rw [norm_neg]; exact hζ)
  refine
    { toFun := endFun ζ a out
      smooth := ?_
      inj := ?_
      boundary := ?_
      mapsTo_surface := ?_
      mapsTo_interior := ?_
      conformal := ?_
      tendsTo_puncture := endFun_tendsto hζ a out
      neighborhood := endFun_neighborhood d i a }
  · intro p hp
    exact (((analyticAt_endComplex ζ a out hp.2).restrictScalars (𝕜 := ℝ)).contDiffAt.comp p
      Complex.equivRealProdCLM.symm.contDiff.contDiffAt).contDiffWithinAt
  · intro p hp q hq he
    rw [endFun_eq, endFun_eq] at he
    have he' := mul_left_cancel₀ (neg_ne_zero.mpr hne) he
    rw [shiftedStripChart_apply, shiftedStripChart_apply] at he'
    have hp' : ((rectifiedPair out p).1 + a, (rectifiedPair out p).2) ∈ closedStrip :=
      rectifiedPair_time out hp.2
    have hq' : ((rectifiedPair out q).1 + a, (rectifiedPair out q).2) ∈ closedStrip :=
      rectifiedPair_time out hq.2
    have hr := fullStripChart_injOn hp' hq' he'
    have ht := congrArg (fun z : ℝ × ℝ ↦ z.2) hr
    exact (rectifiedPair_involutive out).injective
      (Prod.ext (add_right_cancel (congrArg Prod.fst hr)) ht)
  · intro p _ ht
    rw [endFun_eq]
    apply g.boundary
    apply shiftedStripChart_boundary
    cases out <;> rcases ht with ht | ht <;> simp [rectifiedPair, ht]
  · intro p hp
    have hc := shiftedStripChart_surface a (rectifiedPair_time out hp.2)
    refine ⟨endFun_eq ζ a out p ▸ g.mapsTo_closed hc.1, ?_⟩
    rintro ⟨j, hj⟩
    by_cases hji : j = i
    · subst j
      have he : -ζ * shiftedStripChart a (rectifiedPair out p) = -ζ * (-1) := by
        rw [← endFun_eq, ← hj]
        change ζ = -ζ * (-1)
        ring
      exact (mem_canonicalSurface.mp hc).2.2 (mul_left_cancel₀ (neg_ne_zero.mpr hne) he)
    · have hb := endFun_dist d i hp
      have hbad := stableEndRadius_chord d (show i ≠ j from fun h ↦ hji h.symm)
      have habs := stableEndRadius_pos d
      rw [← hj] at hb
      linarith
  · intro p hp
    rw [endFun_eq]
    exact g.interior (shiftedStripChart_interior a
      (rectifiedPair_time_interior out ((mem_interior_endHalfStrip_iff _ _).mp hp).2))
  · intro p hp
    have ht : p.2 ∈ Icc (0 : ℝ) 1 :=
      Ioo_subset_Icc_self ((mem_interior_endHalfStrip_iff _ _).mp hp).2
    have h := ((analyticAt_endComplex ζ a out ht).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p
      Complex.equivRealProdCLM.symm.hasFDerivAt
    rw [endFun, h.fderiv]
    simp [ContinuousLinearMap.comp_apply, Complex.equivRealProdCLM_symm_apply, smul_eq_mul]

theorem stableEndChart_apply {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) (p : ℝ × ℝ) :
    (stableEndChart d i).toFun p = -d.puncture i *
      fullStripChart ((rectifiedPair (decide (i = 0)) p).1 + stableEndCutoff d,
        (rectifiedPair (decide (i = 0)) p).2) := by
  change endFun (d.puncture i) (stableEndCutoff d) (decide (i = 0)) p = _
  rw [endFun_eq, shiftedStripChart_apply]

theorem stableEndChart_dist {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip (decide (i = 0))) :
    dist (d.puncture i) ((stableEndChart d i).toFun p) ≤ 2 * stableEndRadius d :=
  endFun_dist d i hp

/-- The actual end images of the polygon are pairwise disjoint. -/
theorem stableEndChart_separated {n : ℕ} (d : PolygonDomain n) :
    Pairwise fun i j : Fin (n + 1) ↦
      Disjoint ((stableEndChart d i).toFun '' endHalfStrip (decide (i = 0)))
        ((stableEndChart d j).toFun '' endHalfStrip (decide (j = 0))) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro z ⟨p, hp, hpz⟩ ⟨q, hq, hqz⟩
  have hi := endFun_dist d i hp
  have hj := endFun_dist d j hq
  change endFun (d.puncture i) (stableEndCutoff d) (decide (i = 0)) p = z at hpz
  change endFun (d.puncture j) (stableEndCutoff d) (decide (j = 0)) q = z at hqz
  rw [hpz] at hi
  rw [hqz, dist_comm] at hj
  have htri := dist_triangle (d.puncture i) z (d.puncture j)
  linarith [stableEndRadius_chord d hij, stableEndRadius_pos d]


end JainFirst.Floer.StableStrip
