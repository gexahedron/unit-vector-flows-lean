module

public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Analysis.StripExponentialLp
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.StripCompactnessHamiltonianEnds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A true bounded support window for fixed chord neighborhoods on one
completed spatial chart. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- This cutoff includes the entire prescribed closed longitudinal window. -/
def relativeWindowCutoff (L : ℝ) (z : Point) : ℝ :=
  Real.smoothTransition (L + 1 - |z.1|)

theorem relativeWindowCutoff_eq_one {L : ℝ} {z : Point} (h : |z.1| ≤ L) :
    relativeWindowCutoff L z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem relativeWindowCutoff_eq_zero {L : ℝ} {z : Point} (h : L + 1 ≤ |z.1|) :
    relativeWindowCutoff L z = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

/-- The fixed compact longitudinal cutoff times the actual growing weight
belongs to the same L⁴ target over the open strip. -/
theorem memLp_relativeWindowWeight (δ L : ℝ) :
    MemLp (fun z : Point ↦ Real.exp (δ * |z.1|) * relativeWindowCutoff L z) 4 μ := by
  have hw : Continuous (fun z : Point ↦ Real.exp (δ * |z.1|) * relativeWindowCutoff L z) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).mul
      (Real.smoothTransition.continuous.comp (continuous_const.sub continuous_fst.abs))
  apply JainFirst.Analysis.memLp_strip_of_exp_decay hw.continuousOn
    (a := (1 : ℝ)) (C := 0) (R := L + 1) one_pos _ 4
  intro z _ hz
  rw [relativeWindowCutoff_eq_zero hz, mul_zero, norm_zero, zero_mul]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

omit [IsManifold I ∞ M] in
/-- One completed chart radius and one bounded longitudinal window work for every
nearby state. Both actual compactified end graphs are used in the neighborhood premise. -/
theorem exists_spatialStripTube_uniformEndWindow (S : SpatialStripTube I (M := M) δ planes)
    {U : Set (ℝ × M)} (hU : IsOpen U)
    (hEnd : ∀ (t : ChordInterval),
      ((t : ℝ), S.map 0 (chordStart, t)) ∈ U ∧ ((t : ℝ), S.map 0 (chordFinish, t)) ∈ U) :
    ∃ L r : ℝ, 0 ≤ L ∧ 0 < r ∧ ∀ (b : StripW1p δ planes 4), b ∈ S.region →
      ‖S.fullBoundedValue b‖ < r → ∀ w ∈ closedStrip, L ≤ |w.1| →
        (w.2, stripMap (S.map b) w) ∈ U := by
  let F (q : Square × E) : ℝ × M := ((q.1.2 : ℝ), S.compactTube q)
  let B : Set (Square × E) := univ ×ˢ ball 0 S.radius
  let A := B ∩ F ⁻¹' U
  let K : Set Square := ({chordStart, chordFinish} : Set ChordInterval) ×ˢ univ
  have hK : IsCompact K := (isCompact_singleton.insert _).prod isCompact_univ
  have hF : ContinuousOn F B := (continuous_subtype_val.comp
    (continuous_snd.comp continuous_fst)).continuousOn.prodMk S.compactTube_continuous
  have hA : IsOpen A := hF.isOpen_inter_preimage (isOpen_univ.prod isOpen_ball) hU
  have hKA : K ×ˢ ({0} : Set E) ⊆ A := by
    rintro ⟨⟨s, t⟩, x⟩ h
    have hx : x = 0 := h.2
    subst x
    refine ⟨⟨mem_univ _, mem_ball_self S.radius_pos⟩, ?_⟩
    change ((t : ℝ), S.compactTube ((s, t), 0)) ∈ U
    rw [← S.map_zero]
    rcases (show s = chordStart ∨ s = chordFinish from h.1.1) with rfl | rfl
    · exact (hEnd t).1
    · exact (hEnd t).2
  obtain ⟨N, W, hN, hW, hKN, h0W, hNW⟩ :=
    generalized_tube_lemma hK isCompact_singleton hA hKA
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds (h0W rfl))
  have hs (s : ChordInterval) (h : s ∈ ({chordStart, chordFinish} : Set ChordInterval)) :
      ∃ V : Set ChordInterval, V ∈ 𝓝 s ∧ V ×ˢ (univ : Set ChordInterval) ⊆ N := by
    obtain ⟨V, U', hV, _, hsV, hU', hNU⟩ := generalized_tube_lemma
      (show IsCompact ({s} : Set ChordInterval) from isCompact_singleton)
      (show IsCompact (univ : Set ChordInterval) from isCompact_univ) hN
      (fun _ hx ↦ hKN ⟨(mem_singleton_iff.1 hx.1).symm ▸ h, hx.2⟩)
    exact ⟨V, hV.mem_nhds (hsV (mem_singleton s)), (prod_mono Subset.rfl hU').trans hNU⟩
  obtain ⟨V₀, hV₀, hV₀N⟩ := hs chordStart (by simp)
  obtain ⟨V₁, hV₁, hV₁N⟩ := hs chordFinish (by simp)
  obtain ⟨l₀, hl₀⟩ := eventually_atBot.1
    (stripParameter_tendsto_atBot.eventually hV₀)
  obtain ⟨l₁, hl₁⟩ := eventually_atTop.1
    (stripParameter_tendsto_atTop.eventually hV₁)
  let L := max 0 (max (-l₀) l₁)
  have hL₀ : 0 ≤ L := le_max_left _ _
  refine ⟨L, r, hL₀, hr, fun b hb hbSmall w hw hL ↦ ?_⟩
  have hNs : (stripParameter w.1, chordParameter w.2) ∈ N := by
    rcases le_total 0 w.1 with h | h
    · have hle : l₁ ≤ w.1 := (le_max_right (-l₀) l₁).trans
        ((le_max_right 0 _).trans (by simpa only [abs_of_nonneg h] using hL))
      exact hV₁N ⟨hl₁ w.1 hle, mem_univ _⟩
    · have hle : -l₀ ≤ |w.1| := (le_max_left (-l₀) l₁).trans ((le_max_right 0 _).trans hL)
      rw [abs_of_nonpos h, neg_le_neg_iff] at hle
      exact hV₀N ⟨hl₀ w.1 hle, mem_univ _⟩
  have hxb : S.fullBoundedValue b w ∈ ball (0 : E) r := mem_ball_zero_iff.2
    (((S.fullBoundedValue b).norm_coe_le_norm w).trans_lt hbSmall)
  have hmem := (hNW (show ((stripParameter w.1, chordParameter w.2), S.fullBoundedValue b w) ∈
    N ×ˢ W from ⟨hNs, hrW hxb⟩)).2
  change (((chordParameter w.2 : ChordInterval) : ℝ),
    S.compactTube ((stripParameter w.1, chordParameter w.2), S.fullBoundedValue b w)) ∈ U at hmem
  rw [S.fullBoundedValue_apply, S.compactTube_pullback,
    show closedStripValuePoint w = ⟨w, hw⟩ from Subtype.ext (closedStripValuePoint_coe hw),
    ← S.stripMap_eq_tube hb hw, congrArg Subtype.val (projIcc_of_mem zero_le_one hw)] at hmem
  exact hmem

end JainFirst.Floer.V4
