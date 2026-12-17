module

public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
public import JainFirst.Native.StripAnalysis.TailC1Composition
public import JainFirst.Native.StripAnalysis.TwoEndDecay
import all JainFirst.Native.BlockF2TraceBound

/-!
# Quantitative physical profiles of compactified frame matrices

A smooth finite-dimensional matrix readout and finite products preserve
the same physical end rate. Decay on the two tails bounds the first
derivative over the entire closed strip.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4
open Native.StripAnalysis
open Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => closedStrip
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
local notation "mid" => stripTransportMidpoint

variable {V W X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The actual matrix is constant along the compactified end face, and
its physical first jet has the given rate on the entire closed width. -/
def CobordismFixedBoundaryMatrixProfile (m : C(Square, V)) (positive : Bool) (ρ : ℝ → ℝ) : Prop :=
  (∀ t, m (side positive, t) = m (side positive, mid)) ∧
  ∃ B > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
    ‖stripMap m (s, t) - m (side positive, mid)‖ +
      ‖fderivWithin ℝ (stripMap m) S (s, t)‖ ≤ B * ρ s

/-- A constant frame is already its literal limiting frame. -/
theorem CobordismFixedBoundaryMatrixProfile.const (x : V)
    (positive : Bool) {ρ : ℝ → ℝ} (hρ : ∀ᶠ s in tail positive, 0 ≤ ρ s) :
    CobordismFixedBoundaryMatrixProfile (ContinuousMap.const Square x) positive ρ := by
  refine ⟨fun _ ↦ rfl, 1, one_pos, ?_⟩
  filter_upwards [hρ] with s hs t _
  have he : stripMap (ContinuousMap.const Square x) = fun _ : Point ↦ x := rfl
  simpa only [he, ContinuousMap.const_apply, sub_self, norm_zero, fderivWithin_const_apply, zero_add, one_mul] using hs

/-- Apply an actual smooth fixed matrix readout to both the tail and its
literal limiting matrix, retaining the same quantitative rate. -/
theorem CobordismFixedBoundaryMatrixProfile.comp
    {m : C(Square, V)} {positive : Bool} {ρ : ℝ → ℝ}
    (h : CobordismFixedBoundaryMatrixProfile m positive ρ)
    (hm : ContDiffOn ℝ ∞ (stripMap m) S) (g : V → W) (hg : ContDiff ℝ ∞ g)
    (hρ : Tendsto ρ (tail positive) (𝓝 0)) :
    CobordismFixedBoundaryMatrixProfile
      ((⟨g, hg.continuous⟩ : C(V, W)).comp m) positive ρ := by
  obtain ⟨hend, B, hB, h⟩ := h
  have h' : ∀ᶠ s in tail positive, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (stripMap m) S (s, t) ∧
      ‖stripMap m (s, t) - m (side positive, mid)‖ + ‖fderivWithin ℝ (stripMap m) S (s, t)‖ ≤ B * ρ s :=
    h.mono (fun s hs t ht ↦ ⟨hm.differentiableOn (by simp) _ ht, hs t ht⟩)
  refine ⟨fun t ↦ congrArg g (hend t), ?_⟩
  exact exists_closedStrip_tail_C1_comp g (hg.contDiffAt.of_le (by simp)) hρ hB h'

/-- The product estimates use both actual derivatives, without replacing
them by componentwise weak representatives. -/
theorem CobordismFixedBoundaryMatrixProfile.prodMk
    {m : C(Square, V)} {n : C(Square, W)} {positive : Bool} {ρ : ℝ → ℝ}
    (hm : CobordismFixedBoundaryMatrixProfile m positive ρ)
    (hn : CobordismFixedBoundaryMatrixProfile n positive ρ)
    (hm' : ContDiffOn ℝ ∞ (stripMap m) S) (hn' : ContDiffOn ℝ ∞ (stripMap n) S) :
    CobordismFixedBoundaryMatrixProfile (m.prodMk n) positive ρ := by
  obtain ⟨hEndM, B, hB, hTailM⟩ := hm
  obtain ⟨hEndN, C, hC, hTailN⟩ := hn
  refine ⟨fun t ↦ Prod.ext (hEndM t) (hEndN t), B + C, add_pos hB hC, ?_⟩
  filter_upwards [hTailM, hTailN] with s hM hN t ht
  let z : Point := (s, t)
  let a := m (side positive, mid)
  let b := n (side positive, mid)
  let A := fderivWithin ℝ (stripMap m) S z
  let D := fderivWithin ℝ (stripMap n) S z
  have hd : fderivWithin ℝ (stripMap (m.prodMk n)) S z = A.prod D :=
    (((hm'.differentiableOn (by simp) z ht).hasFDerivWithinAt).prodMk
      (hn'.differentiableOn (by simp) z ht).hasFDerivWithinAt).fderivWithin (uniqueDiffOn_closedStrip z ht)
  let v := stripMap m z - a
  let w := stripMap n z - b
  have hdNorm : ‖A.prod D‖ ≤ ‖A‖ + ‖D‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖(A x, D x)‖ ≤ (‖A‖ + ‖D‖) * ‖x‖
    rw [Prod.norm_def]
    exact max_le ((A.le_opNorm x).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (norm_nonneg D)) (norm_nonneg _)))
      ((D.le_opNorm x).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (norm_nonneg A)) (norm_nonneg _)))
  change ‖(v, w)‖ + ‖fderivWithin ℝ (stripMap (m.prodMk n)) S z‖ ≤ _
  rw [hd, Prod.norm_def, add_mul]
  have hv : max ‖v‖ ‖w‖ ≤ ‖v‖ + ‖w‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg w)) (le_add_of_nonneg_left (norm_nonneg v))
  have hM' : ‖v‖ + ‖A‖ ≤ B * ρ s := hM t ht
  have hN' : ‖w‖ + ‖D‖ ≤ C * ρ s := hN t ht
  linarith

variable {E E' W' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- The genuine product-frame operation preserves quantitative rates in
operator norm, not only after evaluation on a fixed tangent vector. -/
theorem CobordismFixedBoundaryMatrixProfile.prodMap
    {m : C(Square, E →L[ℝ] W)} {n : C(Square, E' →L[ℝ] W')}
    {positive : Bool} {ρ : ℝ → ℝ}
    (hm : CobordismFixedBoundaryMatrixProfile m positive ρ)
    (hn : CobordismFixedBoundaryMatrixProfile n positive ρ)
    (hm' : ContDiffOn ℝ ∞ (stripMap m) S) (hn' : ContDiffOn ℝ ∞ (stripMap n) S)
    (hρ : Tendsto ρ (tail positive) (𝓝 0)) :
    ∃ (g : C(Square, (E × E') →L[ℝ] W × W')),
      (∀ q, g q = (m q).prodMap (n q)) ∧ CobordismFixedBoundaryMatrixProfile g positive ρ := by
  let G (p : (E →L[ℝ] W) × (E' →L[ℝ] W')) := p.1.prodMap p.2
  have hG : ContDiff ℝ ∞ G := contDiff_clm_apply_iff.2 fun z ↦
    (contDiff_fst.clm_apply contDiff_const).prodMk (contDiff_snd.clm_apply contDiff_const)
  exact ⟨(⟨G, hG.continuous⟩ : C(_, _)).comp (m.prodMk n), fun _ ↦ rfl,
    (hm.prodMk hn hm' hn').comp (hm'.prodMk hn') G hG hρ⟩

/-- A two-ended quantitative matrix profile gives a uniform physical
operator norm bound on its true closed-strip derivative. -/
theorem exists_cobordismFixedBoundary_boundedMatrixDerivative
    (m : C(Square, V)) (hm : ContDiffOn ℝ ∞ (stripMap m) S)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ positive : Bool, CobordismFixedBoundaryMatrixProfile m positive (fun s ↦ Real.exp (-r * |s|))) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ S, ‖fderivWithin ℝ (stripMap m) S z‖ ≤ B := by
  let D := fderivWithin ℝ (stripMap m) S
  have hD : ContinuousOn D S := (hm.fderivWithin (m := 1) uniqueDiffOn_closedStrip (by simp)).continuousOn
  obtain ⟨B, _, h₀⟩ := (h false).2
  obtain ⟨C, _, h₁⟩ := (h true).2
  obtain ⟨a, ha⟩ := eventually_atBot.1 h₀
  obtain ⟨b, hb⟩ := eventually_atTop.1 h₁
  let R := max |a| |b|
  have hR₀ : -R ≤ a := by
    have := (neg_abs_le a)
    dsimp [R]
    linarith [le_max_left |a| |b|]
  have hR₁ : b ≤ R := (le_abs_self b).trans (le_max_right _ _)
  obtain ⟨K, hK, hBounds⟩ := exists_global_strip_expDecay_of_tailBounds D hD hr
    (R := R) (C₀ := B) (C₁ := C)
    (fun z hz hfar ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (ha z.1 (hfar.le.trans hR₀) z.2 hz))
    (fun z hz hfar ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hb z.1 (hR₁.trans hfar.le) z.2 hz))
  exact ⟨K, hK, fun z hz ↦ (hBounds z hz).trans (mul_le_of_le_one_right hK
    (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (abs_nonneg _))))⟩

/-- The two compactified parameters use opposite notation for the physical
tail selected by the Floer chord versus the positive geometric end. -/
theorem cobordismFixedBoundary_exponentialMatrixRate_tendsto
    {r : ℝ} (hr : 0 < r) (positive : Bool) :
    Tendsto (fun s : ℝ ↦ Real.exp (-r * |s|)) (tail positive) (𝓝 0) := by
  have hAbs : Tendsto (fun s : ℝ ↦ |s|) (tail positive) atTop := by
    cases positive
    · exact tendsto_abs_atBot_atTop
    · exact tendsto_abs_atTop_atTop
  simpa only [Function.comp_def, neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hAbs.const_mul_atTop hr)

end JainFirst.Pairwise
