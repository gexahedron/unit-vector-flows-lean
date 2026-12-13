module

public import JainFirst.Unconditional.MovingEndInverse.Align
public import JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces

/-! On both exterior patches the two exact end formulas hold at the original gluing length. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form}
  {lower upper : ChordInterval → Set M}
  {P : StripData form} {L₀ L₁ : Set M} {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}
  {input output : C(ChordInterval, M)} {L : ℝ → ℝ} {a : ℝ}

theorem negative_aligned
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (h : NegativeBreakingPreglueAt C w u a)
    (hL : ∀ᶠ R in atTop, L R = 2*R) :
    aligned false w.map u.map (fun R ↦ negativeBreakingPreglue C w u (L R)) := by
  constructor
  · filter_upwards [hL,eventually_ge_atTop (16:ℝ),eventually_ge_atTop a] with R hl hr ha z hz
    have hz' : R/16 < z.1 := hz.1
    rw [hl]
    refine ((h.at_length _ (by linarith : a ≤ 2*R)).central _ ?_ ?_).symm
    · change (z+(-R,0)).2 ∈ Icc (0:ℝ) 1
      rw [Prod.snd_add,add_zero]
      exact hz.2
    · change -(2*R/2)+1 ≤ z.1 + -R
      linarith
  · filter_upwards [hL,eventually_ge_atTop (16:ℝ),eventually_ge_atTop a] with R hl hr ha z hz
    intro b
    have hz' : z.1 < -R/16 := hz.1
    rw [hl]
    refine ((h.at_length _ (by linarith : a ≤ 2*R)).beyond b ?_ ?_).symm
    · change (z+(-R,0)).2 ∈ Icc (0:ℝ) 1
      rw [Prod.snd_add,add_zero]
      exact hz.2
    · change z.1 + -R ≤ -(2*R/2)-1
      linarith

theorem positive_aligned
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (h : PositiveBreakingPreglueAt C w u a)
    (hL : ∀ᶠ R in atTop, L R = 2*R) :
    aligned true w.map u.map (fun R ↦ positiveBreakingPreglue C w u (L R)) := by
  constructor
  · filter_upwards [hL,eventually_ge_atTop (16:ℝ),eventually_ge_atTop a] with R hl hr ha z hz
    have hz' : z.1 < -R/16 := hz.1
    rw [hl]
    refine ((h.at_length _ (by linarith : a ≤ 2*R)).central _ ?_ ?_).symm
    · change (z+(R,0)).2 ∈ Icc (0:ℝ) 1
      rw [Prod.snd_add,add_zero]
      exact hz.2
    · simp only [breakingCenter,breakingShift,ite_true,neg_neg,Prod.fst_add]
      linarith
  · filter_upwards [hL,eventually_ge_atTop (16:ℝ),eventually_ge_atTop a] with R hl hr ha z hz
    intro b
    have hz' : R/16 < z.1 := hz.1
    rw [hl]
    have hb : b ∈ Floer.closedStrip := by
      change (z+(R,0)).2 ∈ Icc (0:ℝ) 1
      rw [Prod.snd_add,add_zero]
      exact hz.2
    have hm : 2*R/2+1 ≤ b.1 := by
      simp only [b,breakingCenter,breakingShift,ite_true,neg_neg,Prod.fst_add]
      linarith
    rw [(h.at_length _ (by linarith : a ≤ 2*R)).beyond b hb hm]
    simp only [breakingShift,ite_true,sub_eq_add_neg,Prod.neg_mk,neg_zero]

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
