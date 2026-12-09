module

public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact

/-!
# Uniform full jets under a fixed smooth physical readout

A fixed smooth readout preserves uniform first-jet convergence when the
base jet is bounded. The bound is needed only at the base neck: uniform
convergence supplies a single nearby compact jet carrier. Companion lemmas
bound the actual exterior readouts and combine them with a finite middle
window. These facts will apply the original moving physical gauge without
adding any continuity hypothesis on that gauge-transformed family.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

section Readout

variable {A X Y : Type} [TopologicalSpace A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Compactified composition with the same fixed smooth physical readout. -/
def smoothReadoutMap (H : X → Y) (hH : ContDiff ℝ ∞ H) (f : C(Square, X)) : C(Square, Y) :=
  ⟨fun q ↦ H (f q), hH.continuous.comp f.continuous⟩

def smoothReadoutJet (H : X → Y) (j : X × (Point →L[ℝ] X)) : Y × (Point →L[ℝ] Y) :=
  (H j.1, (fderiv ℝ H j.1).comp j.2)

theorem continuous_smoothReadoutJet (H : X → Y) (hH : ContDiff ℝ ∞ H) :
    Continuous (smoothReadoutJet H) :=
  (hH.continuous.comp continuous_fst).prodMk
    (((hH.continuous_fderiv (by simp)).comp continuous_fst).clm_comp continuous_snd)

theorem featureJet_smoothReadoutMap (H : X → Y) (hH : ContDiff ℝ ∞ H)
    (f : C(Square, X)) (hf : ContDiffOn ℝ ∞ (stripMap f) Floer.closedStrip)
    {z : Point} (hz : z ∈ Floer.closedStrip) :
    featureJet (smoothReadoutMap H hH f) z = smoothReadoutJet H (featureJet f z) := by
  refine Prod.ext rfl ?_
  exact (((hH.differentiable (by simp)) (stripMap f z)).hasFDerivAt.comp_hasFDerivWithinAt z
    ((hf.differentiableOn (by simp)) z hz).hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_closedStrip_sections z hz)

/-- Only the original base jet needs a bound. The nearby bound follows from
uniform convergence, before applying uniform continuity on the compact jet ball. -/
theorem tendstoUniformlyOn_featureJet_smoothReadout [FiniteDimensional ℝ X]
    (H : X → Y) (hH : ContDiff ℝ ∞ H)
    (f : A → C(Square, X)) (hf : ∀ a, ContDiffOn ℝ ∞ (stripMap (f a)) Floer.closedStrip)
    (a : A) (hBound : ∃ B, ∀ z ∈ Floer.closedStrip, ‖featureJet (f a) z‖ ≤ B)
    (hj : TendstoUniformlyOn (fun a' ↦ featureJet (f a')) (featureJet (f a))
      (𝓝 a) Floer.closedStrip) :
    TendstoUniformlyOn (fun a' ↦ featureJet (smoothReadoutMap H hH (f a')))
      (featureJet (smoothReadoutMap H hH (f a))) (𝓝 a) Floer.closedStrip := by
  obtain ⟨B,hB⟩ := hBound
  let K := closedBall (0 : X × (Point →L[ℝ] X)) (B + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  obtain ⟨η,hη,hUniform⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (continuous_smoothReadoutJet H hH).continuousOn) ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hj 1 one_pos,
    Metric.tendstoUniformlyOn_iff.1 hj η hη] with a' hOne hη' z hz
  rw [featureJet_smoothReadoutMap H hH (f a) (hf a) hz,
    featureJet_smoothReadoutMap H hH (f a') (hf a') hz]
  have hBase : featureJet (f a) z ∈ K := by
    change dist (featureJet (f a) z) 0 ≤ B + 1
    rw [dist_zero_right]
    exact (hB z hz).trans (by linarith : B ≤ B + 1)
  have hNear : featureJet (f a') z ∈ K := by
    change dist (featureJet (f a') z) 0 ≤ B + 1
    rw [dist_zero_right]
    have hd : ‖featureJet (f a') z - featureJet (f a) z‖ ≤ 1 := by
      rw [← dist_eq_norm, dist_comm]
      exact (hOne z hz).le
    have hn := norm_add_le (featureJet (f a') z - featureJet (f a) z) (featureJet (f a) z)
    rw [sub_add_cancel] at hn
    exact hn.trans (by linarith [hB z hz])
  exact hUniform _ hBase _ hNear (hη' z hz)

end Readout

section Bounds

variable {Q X Y : Type}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Compactified values together with the actual derivative bound give a
bound for the full feature jet in the original product norm. -/
theorem exists_featureJet_bound_of_derivative_bound
    (f : C(Square, X))
    (hD : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap f) Floer.closedStrip z‖ ≤ B) :
    ∃ B, ∀ z ∈ Floer.closedStrip, ‖featureJet f z‖ ≤ B := by
  obtain ⟨BD,hBD⟩ := hD
  obtain ⟨BV,hBV⟩ := (isCompact_range f.continuous).exists_bound_of_continuousOn
    (f := id) continuousOn_id
  refine ⟨max BV BD, fun z hz ↦ norm_prod_le_iff.2 ⟨?_,?_⟩⟩
  · exact (hBV _ (mem_range_self (stripParameter z.1,chordParameter z.2))).trans
      (le_max_left _ _)
  · exact (hBD z hz).trans (le_max_right _ _)

/-- The product first jet has the original maximum norm, including the
continuous-linear-map derivative slot. -/
theorem exists_featureJet_prodMk_bound
    (f : C(Square, X)) (hf : ContDiffOn ℝ ∞ (stripMap f) Floer.closedStrip)
    (g : C(Square, Y)) (hg : ContDiffOn ℝ ∞ (stripMap g) Floer.closedStrip)
    (hBf : ∃ B, ∀ z ∈ Floer.closedStrip, ‖featureJet f z‖ ≤ B)
    (hBg : ∃ B, ∀ z ∈ Floer.closedStrip, ‖featureJet g z‖ ≤ B) :
    ∃ B, ∀ z ∈ Floer.closedStrip, ‖featureJet (f.prodMk g) z‖ ≤ B := by
  obtain ⟨Bf,hBf⟩ := hBf
  obtain ⟨Bg,hBg⟩ := hBg
  refine ⟨max Bf Bg, fun z hz ↦ ?_⟩
  have hD := (((hf.differentiableOn (by simp)) z hz).hasFDerivWithinAt.prodMk
    (((hg.differentiableOn (by simp)) z hz).hasFDerivWithinAt)).fderivWithin
      (uniqueDiffOn_closedStrip_sections z hz)
  have hf' := norm_prod_le_iff.1 (hBf z hz)
  have hg' := norm_prod_le_iff.1 (hBg z hz)
  apply norm_prod_le_iff.2
  constructor
  · exact norm_prod_le_iff.2 ⟨hf'.1.trans (le_max_left _ _), hg'.1.trans (le_max_right _ _)⟩
  · change ‖fderivWithin ℝ (stripMap (f.prodMk g)) Floer.closedStrip z‖ ≤ _
    rw [hD, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact max_le_max hf'.2 hg'.2

/-- A fixed exterior alignment and a bounded actual input jet have bounded
full readout jet by compactness, without requiring global derivative bounds
for the nonlinear readout away from the actual jet carrier. -/
theorem exists_readoutFirstJet_bound [FiniteDimensional ℝ Q] [FiniteDimensional ℝ X]
    (H : Q × (ℝ × X) → Y) (hH : ContDiff ℝ ∞ H) (q : Q)
    (J : Point → X × (Point →L[ℝ] X))
    (hB : ∃ B, ∀ z ∈ Floer.closedStrip, ‖J z‖ ≤ B) :
    ∃ B, ∀ z ∈ Floer.closedStrip, ‖readoutFirstJet H (q,z.2,J z)‖ ≤ B := by
  obtain ⟨B,hB⟩ := hB
  let K := ({q} : Set Q) ×ˢ (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : X × (Point →L[ℝ] X)) B)
  have hK : IsCompact K := isCompact_singleton.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (continuous_readoutFirstJet H hH).continuousOn
  refine ⟨C, fun z hz ↦ hC (q,z.2,J z) ⟨by simp, hz, ?_⟩⟩
  simpa only [mem_closedBall, dist_zero_right] using hB z hz

/-- Bounded exact exterior jets and the smooth finite middle window give
a bound for the actual complete first jet on the whole closed strip. -/
theorem exists_featureJet_bound_of_exteriors
    (f : C(Square, X)) (hf : ContDiffOn ℝ ∞ (stripMap f) Floer.closedStrip)
    (JL JR : Point → X × (Point →L[ℝ] X)) (l r : ℝ)
    (hL : ∀ z ∈ Floer.closedStrip, z.1 < l → featureJet f z = JL z)
    (hR : ∀ z ∈ Floer.closedStrip, r < z.1 → featureJet f z = JR z)
    (hBL : ∃ B, ∀ z ∈ Floer.closedStrip, ‖JL z‖ ≤ B)
    (hBR : ∃ B, ∀ z ∈ Floer.closedStrip, ‖JR z‖ ≤ B) :
    ∃ B, ∀ z ∈ Floer.closedStrip, ‖featureJet f z‖ ≤ B := by
  obtain ⟨BL,hBL⟩ := hBL
  obtain ⟨BR,hBR⟩ := hBR
  have hCont : ContinuousOn (featureJet f) Floer.closedStrip :=
    hf.continuousOn.prodMk (hf.continuousOn_fderivWithin uniqueDiffOn_closedStrip_sections (by simp))
  have hK : IsCompact (Icc l r ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨BM,hBM⟩ := hK.exists_bound_of_continuousOn (hCont.mono (fun _ hz ↦ hz.2))
  refine ⟨max BL (max BR BM), fun z hz ↦ ?_⟩
  by_cases hzL : z.1 < l
  · rw [hL z hz hzL]
    exact (hBL z hz).trans (le_max_left _ _)
  by_cases hzR : r < z.1
  · rw [hR z hz hzR]
    exact (hBR z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  exact (hBM z ⟨⟨le_of_not_gt hzL,le_of_not_gt hzR⟩,hz⟩).trans
    ((le_max_right _ _).trans (le_max_right _ _))

end Bounds

end JainFirst.Unconditional.ContinuationEquationContinuity
