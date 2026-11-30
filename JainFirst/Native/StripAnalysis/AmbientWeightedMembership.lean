module

public import JainFirst.Native.StripAnalysis.AmbientWeightedTopology
public import JainFirst.Native.StripAnalysis.TailC1Composition
import all JainFirst.Native.StripAnalysis.AmbientWeightedTopology
import all JainFirst.Floer.Strip
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Actual compactified strips with both end jets have finite ambient weighted norm. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E H M V A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

local notation "Point" => (ℝ × ℝ)
local notation "S" => closedStrip
local notation "T" => Icc (0 : ℝ) 1
local notation "End" out:max => ite (out = true) (atBot : Filter ℝ) atTop
local notation "μ" => (volume.restrict openStrip : Measure Point)

/-- A common smooth ambient reference with the two specified constant ends. -/
def ambientChordBackground (weak strong : A) (z : Point) : A :=
  weak + Real.smoothTransition z.1 • (strong - weak)

theorem ambientChordBackground_contDiff (weak strong : A) :
    ContDiff ℝ ∞ (ambientChordBackground weak strong) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const)

private theorem ambientChordBackground_plateau (a b : A) (out : Bool) :
    ∀ᶠ s : ℝ in End out, ∀ t : ℝ, ambientChordBackground a b =ᶠ[𝓝 (s, t)]
      (fun _ ↦ if out then a else b) := by
  cases out
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs t
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hs)] with p hp
    have h : 1 ≤ p.1 := le_of_lt hp
    simp [ambientChordBackground, Real.smoothTransition.one_of_one_le h, add_comm a]
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs t
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds hs)] with p hp
    have h : p.1 ≤ 0 := le_of_lt hp
    simp [ambientChordBackground, Real.smoothTransition.zero_of_nonpos h]

omit [IsManifold I ∞ M] in
private theorem exists_ambient_end_C1 (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (v : Point → M) (hv : ContMDiffOn 𝓘(ℝ, Point) I ∞ v S)
    (out : Bool) (x : M) {ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞}
    (hxs : x ∈ ψ.source) (hx₀ : ψ x = 0) {rate C : ℝ} (hr : 0 < rate) (hC : 0 < C)
    (hEnd : ∀ᶠ s : ℝ in End out, ∀ t ∈ T, v (s, t) ∈ ψ.source ∧
      ‖ψ (v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ ≤ C * Real.exp (-rate * |s|)) :
    ∃ B > 0, ∀ᶠ s : ℝ in End out, ∀ t ∈ T,
      ‖i (v (s, t)) - i x‖ + ‖fderivWithin ℝ (i ∘ v) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  have h₀ : (0 : V) ∈ ψ.target := hx₀ ▸ ψ.map_source hxs
  have hψ₀ : ψ.symm 0 = x := (congrArg ψ.symm hx₀).symm.trans (ψ.left_inv hxs)
  let g := i ∘ ψ.symm
  have hg' := hi.contMDiffAt.comp 0 (ψ.symm.contMDiffOn.contMDiffAt (ψ.open_target.mem_nhds h₀))
  have hg : ContDiffAt ℝ 1 g 0 := hg'.contDiffAt.of_le (by simp)
  have habs : Tendsto (fun s : ℝ ↦ |s|) (End out) atTop := by
    cases out
    · exact tendsto_abs_atTop_atTop
    · exact tendsto_abs_atBot_atTop
  have hρ : Tendsto (fun s : ℝ ↦ Real.exp (-rate * |s|)) (End out) (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (habs.const_mul_atTop hr)
  have hEnd' : ∀ᶠ s : ℝ in End out, ∀ t ∈ T,
      DifferentiableWithinAt ℝ (ψ ∘ v) S (s, t) ∧
      ‖(ψ ∘ v) (s, t) - (0 : V)‖ + ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ ≤
        C * Real.exp (-rate * |s|) := by
    filter_upwards [hEnd] with s hs t ht
    refine ⟨?_, by simpa only [Function.comp_apply, sub_zero] using (hs t ht).2⟩
    have hd := ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds (hs t ht).1)
    have hd' := (hd.comp_contMDiffWithinAt (s, t) (hv (s, t) ht)).contDiffWithinAt
    exact hd'.differentiableWithinAt (by simp)
  obtain ⟨B, hB, hb⟩ := exists_closedStrip_tail_C1_comp g hg hρ hC hEnd'
  refine ⟨B, hB, ?_⟩
  filter_upwards [hEnd, hb] with s hs hb t ht
  have hs' : g ∘ (ψ ∘ v) =ᶠ[𝓝[S] (s, t)] i ∘ v := by
    filter_upwards [(hv.continuousOn (s, t) ht).preimage_mem_nhdsWithin
      (ψ.open_source.mem_nhds (hs t ht).1)] with z hz
    change i (ψ.symm (ψ (v z))) = i (v z)
    exact congrArg i (ψ.left_inv hz)
  have hb' : ‖(g ∘ (ψ ∘ v)) (s, t) - g 0‖ + ‖fderivWithin ℝ (g ∘ (ψ ∘ v)) S (s, t)‖ ≤
      B * Real.exp (-rate * |s|) := hb t ht
  rwa [hs'.fderivWithin_eq_of_mem ht, hs'.eq_of_nhdsWithin ht, show g 0 = i x from congrArg i hψ₀]
    at hb'

omit [IsManifold I ∞ M] in
/-- Closed-strip smoothness and genuine centered first-jet bounds give membership in the
literal ambient growing weighted jet over the same fixed chord reference. -/
theorem memLp_ambientStripJet_of_centeredEnds (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (u : C(ChordInterval × ChordInterval, M))
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) S) (endValue : Bool → M)
    {δ rate : ℝ} (hr : 0 < rate) (hδ : δ < rate)
    (hEnd : ∀ out : Bool, ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞,
      endValue out ∈ ψ.source ∧ ψ (endValue out) = 0 ∧
      ∃ C > 0, ∀ᶠ s : ℝ in End out, ∀ t ∈ T, stripMap u (s, t) ∈ ψ.source ∧
        ‖ψ (stripMap u (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap u) S (s, t)‖ ≤
          C * Real.exp (-rate * |s|)) :
    MemLp (ambientStripJet i (ambientChordBackground (i (endValue true)) (i (endValue false))) δ u)
      4 μ := by
  let bg := ambientChordBackground (i (endValue true)) (i (endValue false))
  let f : Point → A := (i ∘ stripMap u) - bg
  have hf : ContDiffOn ℝ 1 f S :=
    (((hi.comp_contMDiffOn hu).contDiffOn).sub
      (ambientChordBackground_contDiff _ _).contDiffOn).of_le (by simp)
  have ht (out : Bool) : ∃ B > 0, ∀ᶠ s : ℝ in End out, ∀ t ∈ T,
      ‖(f (s, t), fderivWithin ℝ f S (s, t) (1, 0), fderivWithin ℝ f S (s, t) (0, 1))‖ ≤
        B * Real.exp (-rate * |s|) := by
    obtain ⟨ψ, hxs, hx₀, C, hC, hEnd⟩ := hEnd out
    obtain ⟨B, hB, hnear⟩ := exists_ambient_end_C1 i hi (stripMap u) hu out (endValue out) hxs hx₀ hr hC hEnd
    refine ⟨B, hB, ?_⟩
    filter_upwards [hnear, ambientChordBackground_plateau (i (endValue true)) (i (endValue false)) out]
      with s hs hbg t ht
    have hb : bg =ᶠ[𝓝 (s, t)] (fun _ ↦ i (endValue out)) := by
      cases out <;> simpa only [Bool.false_eq_true, ite_false, ite_true] using hbg t
    have hfe : f =ᶠ[𝓝 (s, t)] (fun q ↦ i (stripMap u q) - i (endValue out)) :=
      hb.mono fun z hz ↦ congrArg (fun a ↦ i (stripMap u z) - a) hz
    have hD : fderivWithin ℝ f S (s, t) = fderivWithin ℝ (i ∘ stripMap u) S (s, t) := by
      rw [hfe.fderivWithin_eq_of_nhds, show (fun q ↦ i (stripMap u q) - i (endValue out)) =
        (fun q ↦ (i ∘ stripMap u) q - i (endValue out)) from rfl, fderivWithin_sub_const]
    rw [hfe.eq_of_nhds, hD]
    set D := fderivWithin ℝ (i ∘ stripMap u) S (s, t)
    have hD₁ : ‖D (1, 0)‖ ≤ ‖D‖ := by simpa [Prod.norm_def] using D.le_opNorm (1, 0)
    have hD₂ : ‖D (0, 1)‖ ≤ ‖D‖ := by simpa [Prod.norm_def] using D.le_opNorm (0, 1)
    apply le_trans _ (hs t ht)
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (max_le (hD₁.trans (le_add_of_nonneg_left (norm_nonneg _)))
        (hD₂.trans (le_add_of_nonneg_left (norm_nonneg _))))
  obtain ⟨a, ha, ha'⟩ := ht true
  obtain ⟨b, hb, hb'⟩ := ht false
  obtain ⟨sa, hsa⟩ := eventually_atBot.1 (show ∀ᶠ s in atBot, _ from ha')
  obtain ⟨sb, hsb⟩ := eventually_atTop.1 (show ∀ᶠ s in atTop, _ from hb')
  unfold ambientStripJet
  change MemLp (NativeInterface.V2.stripJet δ f) 4 μ
  apply memLp_stripJet_of_exp_decay hδ f hf (C := a + b) (R := max (-sa) sb) _ 4
  intro z hz hR
  rw [← neg_mul]
  rcases le_total 0 z.1 with hnon | hnon
  · have hs : sb ≤ z.1 := (le_max_right _ _).trans (by simpa only [abs_of_nonneg hnon] using hR)
    exact (hsb z.1 hs z.2 hz).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) (Real.exp_nonneg _))
  · have hs : z.1 ≤ sa := by
      have h := (le_max_left _ _).trans hR
      rwa [abs_of_nonpos hnon, neg_le_neg_iff] at h
    exact (hsa z.1 hs z.2 hz).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb.le) (Real.exp_nonneg _))

end JainFirst.Native.StripAnalysis
