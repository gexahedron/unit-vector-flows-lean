module

public import JainFirst.Pairwise.CobordismFixedBoundaryCertifiedAmbientFrame
public import JainFirst.Pairwise.CobordismFixedBoundaryWeightedIndex
import all JainFirst.Native.BlockF2TraceBound

/-!
# Physical translation in the actual native weighted kernel

Positive geometric decay and one certified frame supply the genuine
background bounds and the weighted kernel vector, with no supplied
decay or first-jet hypothesis. Any Fredholm and onto derivative of
this very section has strictly positive index.
-/

@[expose] public noncomputable section

open Filter Function Manifold Module Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4
open Native.StripAnalysis
open Native.Slice.Block (uniqueDiffOn_closedStrip)
open NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => closedStrip
local notation "F" out => ite (out = true) (atBot : Filter ℝ) atTop
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem fixedBoundary_globalExponential_of_eventually
    {V : Type} [NormedAddCommGroup V] (f : Point → V) (hf : ContinuousOn f S)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ out : Bool, ∃ B > (0 : ℝ), ∀ᶠ s in F out, ∀ t ∈ Width,
      ‖f (s, t)‖ ≤ B * Real.exp (-r * |s|)) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ S, ‖f z‖ ≤ B * Real.exp (-r * |z.1|) := by
  obtain ⟨C, _, hc⟩ := h true
  obtain ⟨D, _, hd⟩ := h false
  obtain ⟨a, ha⟩ := eventually_atBot.1 hc
  obtain ⟨b, hb⟩ := eventually_atTop.1 hd
  let R := max |a| |b|
  have hR₀ : -R ≤ a := by
    have := neg_abs_le a
    dsimp [R]
    linarith [le_max_left |a| |b|]
  have hR₁ : b ≤ R := (le_abs_self b).trans (le_max_right _ _)
  exact exists_global_strip_expDecay_of_tailBounds f hf hr (R := R)
    (fun z hz hfar ↦ ha z.1 (hfar.le.trans hR₀) z.2 hz)
    (fun z hz hfar ↦ hb z.1 (hR₁.trans hfar.le) z.2 hz)

/-- Quantitative actual coordinate and rotation profiles bound the first
spatial background of the native nonlinear section. -/
theorem exists_cobordismFixedBoundary_boundedActualFeatures
    {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (u : C(Square, M))
    (A : CobordismFixedBoundaryAmbientFrame i u)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) S)
    {x : Bool → M} {r : ℝ} (hr : 0 ≤ r)
    (hJet : ∀ out : Bool, CobordismFixedBoundaryEndReadoutJets I (stripMap u) (x out) out r)
    {K : ℝ} (hK : 0 ≤ K) (hMatrix : ∀ z ∈ S, ‖fderivWithin ℝ (stripMap A.matrix) S z‖ ≤ K) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ S,
      ‖fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures i u A.matrix) S z‖ ≤ B := by
  let f := i ∘ stripMap u
  let m := stripMap A.matrix
  have hf : ContDiffOn ℝ ∞ f S := (i.contMDiff.comp_contMDiffOn hu).contDiffOn
  have hDf : ContinuousOn (fderivWithin ℝ f S) S :=
    (hf.fderivWithin (m := 1) uniqueDiffOn_closedStrip (by simp)).continuousOn
  have hD (out : Bool) : ∃ B > (0 : ℝ), ∀ᶠ s in F out, ∀ t ∈ Width,
      ‖fderivWithin ℝ f S (s, t)‖ ≤ B * Real.exp (-r * |s|) := by
    obtain ⟨B, hB, h⟩ := (hJet out).firstJet i i.contMDiff hu
    exact ⟨B, hB, h.mono fun s hs t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht).2⟩
  obtain ⟨C, hC, hCf⟩ := fixedBoundary_globalExponential_of_eventually _ hDf hr hD
  have hDfBound (z : Point) (hz : z ∈ S) : ‖fderivWithin ℝ f S z‖ ≤ C :=
    (hCf z hz).trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (abs_nonneg _))))
  let L := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hEq : EqOn (cobordismFixedBoundary_physicalFeatures i u A.matrix) (fun z ↦ (z.2, f z, m z)) S := by
    intro z hz
    change ((chordParameter z.2).val, f z, m z) = (z.2, f z, m z)
    have ht : (chordParameter z.2).val = z.2 := congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
    rw [ht]
  refine ⟨1 + C + K, by linarith, fun z hz ↦ ?_⟩
  let Df := fderivWithin ℝ f S z
  let Dm := fderivWithin ℝ m S z
  have hD : fderivWithin ℝ (fun z ↦ (z.2, f z, m z)) S z = L.prod (Df.prod Dm) :=
    (hasFDerivAt_snd.hasFDerivWithinAt.prodMk
      (((hf.differentiableOn (by simp) z hz).hasFDerivWithinAt).prodMk
        ((A.matrix_smooth.differentiableOn (by simp)) z hz).hasFDerivWithinAt)).fderivWithin
        (uniqueDiffOn_closedStrip z hz)
  rw [fderivWithin_congr' hEq hz, hD]
  apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
  intro x
  have h₀ : ‖L x‖ ≤ ‖x‖ := by dsimp [L]; rw [Prod.norm_def]; exact le_max_right _ _
  have h₁ : ‖Df x‖ ≤ C * ‖x‖ :=
    (Df.le_opNorm x).trans (mul_le_mul_of_nonneg_right (hDfBound z hz) (norm_nonneg _))
  have h₂ : ‖Dm x‖ ≤ K * ‖x‖ :=
    (Dm.le_opNorm x).trans (mul_le_mul_of_nonneg_right (hMatrix z hz) (norm_nonneg _))
  change ‖(L x, Df x, Dm x)‖ ≤ (1 + C + K) * ‖x‖
  change max ‖L x‖ (max ‖Df x‖ ‖Dm x‖) ≤ (1 + C + K) * ‖x‖
  have h₀' : ‖L x‖ ≤ 1 * ‖x‖ := by rw [one_mul]; exact h₀
  exact max_le (h₀'.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)))
    (max_le (h₁.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)))
      (h₂.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))))

/-- All true derivatives of the shortest-rate native physical longitudinal
jet are bounded by one convergent exponential on the original strip. -/
theorem exists_cobordismFixedBoundary_actualLongitudinalDecay
    {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (u : C(Square, M))
    (A : CobordismFixedBoundaryAmbientFrame i u)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) S)
    {x : Bool → M} {r : ℝ} (hr : 0 ≤ r)
    (hJet : ∀ out : Bool, CobordismFixedBoundaryEndReadoutJets I (stripMap u) (x out) out r)
    {K : ℝ} (hK : 0 ≤ K) (hMatrix : ∀ z ∈ S, ‖fderivWithin ℝ (stripMap A.matrix) S z‖ ≤ K) :
    ∃ B > (0 : ℝ), ∀ z ∈ S,
      ‖(cobordismFixedBoundary_longitudinalField u A.frame z,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u A.frame) S z ds,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u A.frame) S z dt)‖ ≤
        B * Real.exp (-r * |z.1|) := by
  let V := cobordismFixedBoundary_ambientVelocity i u
  let f := i ∘ stripMap u
  have hf : ContDiffOn ℝ ∞ f S := (i.contMDiff.comp_contMDiffOn hu).contDiffOn
  have hV : ContDiffOn ℝ ∞ V S := (hf.fderivWithin uniqueDiffOn_closedStrip (by simp)).clm_apply contDiffOn_const
  have hDV : ContinuousOn (fderivWithin ℝ V S) S := (hV.fderivWithin (m := 1) uniqueDiffOn_closedStrip
    (by simp)).continuousOn
  have hV₀ (out : Bool) : ∃ B > (0 : ℝ), ∀ᶠ s in F out, ∀ t ∈ Width,
      ‖V (s, t)‖ ≤ B * Real.exp (-r * |s|) := by
    obtain ⟨B, hB, h⟩ := (hJet out).ambientTranslation i hu
    exact ⟨B, hB, h.mono fun s hs t ht ↦ (hs t ht).1⟩
  have hV₁ (out : Bool) : ∃ B > (0 : ℝ), ∀ᶠ s in F out, ∀ t ∈ Width,
      ‖fderivWithin ℝ V S (s, t)‖ ≤ B * Real.exp (-r * |s|) := by
    obtain ⟨B, hB, h⟩ := (hJet out).ambientTranslation i hu
    exact ⟨B, hB, h.mono fun s hs t ht ↦ (hs t ht).2⟩
  obtain ⟨B, hB, h₀⟩ := fixedBoundary_globalExponential_of_eventually _ hV.continuousOn hr hV₀
  obtain ⟨C, hC, h₁⟩ := fixedBoundary_globalExponential_of_eventually _ hDV hr hV₁
  have H (z : Point) (hz : z ∈ S) :
      ‖V z‖ ≤ (B + C) * Real.exp (-r * |z.1|) ∧
        ‖fderivWithin ℝ V S z‖ ≤ (B + C) * Real.exp (-r * |z.1|) :=
    ⟨(h₀ z hz).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)),
      (h₁ z hz).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))⟩
  obtain ⟨D, hD, hJet⟩ := exists_cobordismFixedBoundary_longitudinal_decay_of_ambientJets i u A hu
    (R := 0) (rate := r) (C := B + C) hK
    (fun z hz _ ↦ by simpa only [neg_mul] using H z hz) (fun z hz _ ↦ hMatrix z hz)
  exact ⟨D, hD, fun z hz ↦ by
    have h := hJet z hz (abs_nonneg _)
    simpa only [neg_mul] using h⟩

end JainFirst.Pairwise
