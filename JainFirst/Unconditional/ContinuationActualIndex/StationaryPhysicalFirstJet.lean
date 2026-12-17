module
public import JainFirst.Unconditional.ContinuationEndJets.Interfaces
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! Read off genuine ambient values and within first derivatives at the
stationary ends of the same selected physical continuation strip. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndJets

open JainFirst.Floer

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1250000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lowerTrack upperTrack : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot

/-- Keep the original selected rate and closed width of the native end. -/
theorem ContinuationEndJetsAt.stationaryPhysicalFirstJet
    (u : ContinuationStrip D lowerTrack upperTrack input output)
    (d : Bool) (g : C(ChordInterval,M)) {r : ℝ}
    (h : ContinuationEndJetsAt u (!d) g r)
    (x : M) (hx : ∀ t : ChordInterval, g t = x)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (ι : M → W) (hι : ContMDiff I 𝓘(ℝ,W) ∞ ι) :
    ∃ C > (0 : ℝ), ∀ᶠ s in tail d, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (ι ∘ stripMap u.map) closedStrip (s,t) ∧
      ‖ι (stripMap u.map (s,t)) - ι x‖ +
      ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip (s,t)‖ ≤
        C * Real.exp (-r * |s|) := by
  obtain ⟨B₀,R₀,hB₀,_,h₀⟩ := h.1 ι hι 0
  obtain ⟨B₁,R₁,hB₁,_,h₁⟩ := h.1 ι hι 1
  let v := ι ∘ stripMap u.map
  have hV : ContDiffOn ℝ ∞ v closedStrip :=
    contMDiffOn_iff_contDiffOn.mp (hι.comp_contMDiffOn u.smooth)
  have hUnique : UniqueDiffOn ℝ closedStrip := by
    have hS : closedStrip = (univ : Set ℝ) ×ˢ Width := Set.ext fun z ↦ by simp
    rw [hS]
    exact UniqueDiffOn.prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ)) uniqueDiffOn_Icc_zero_one
  have he (R : ℝ) : ∀ᶠ s in tail d, if !d then s ≤ -R else R ≤ s := by
    cases d
    · exact eventually_le_atBot _
    · exact eventually_ge_atTop _
  refine ⟨1+B₀+B₁,by linarith,?_⟩
  filter_upwards [he R₀,he R₁] with s hs₀ hs₁ t ht
  have hz : (s,t) ∈ closedStrip := ht
  have a := h₀ s t ht hs₀
  have b := h₁ s t ht hs₁
  have hfun : (fun z : Point ↦ ι (stripMap u.map z) - ι (g (chordParameter z.2))) =
      (fun z : Point ↦ (v z) - ι x) := funext fun z ↦ by simp only [hx,v,Function.comp_apply]
  rw [hfun,norm_iteratedFDerivWithin_zero] at a
  rw [hfun,norm_iteratedFDerivWithin_one _ (hUnique _ hz),fderivWithin_sub_const] at b
  refine ⟨(hV.differentiableOn (by simp) _ hz),?_⟩
  calc
    _ ≤ B₀ * Real.exp (-r * |s|) + B₁ * Real.exp (-r * |s|) := add_le_add a b
    _ = (B₀+B₁)*Real.exp (-r * |s|) := (add_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

/-- info: 'JainFirst.Unconditional.ContinuationEndJets.ContinuationEndJetsAt.stationaryPhysicalFirstJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuationEndJetsAt.stationaryPhysicalFirstJet

end JainFirst.Unconditional.ContinuationEndJets
