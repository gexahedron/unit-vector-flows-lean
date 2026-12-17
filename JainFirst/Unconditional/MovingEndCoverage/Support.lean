module

public import JainFirst.Unconditional.MovingEndFrames.Increment
public import JainFirst.Unconditional.MovingEndInverse.Response
public import JainFirst.Unconditional.HomotopyEndBreakingPreglue.Main

/-! The test support sees the actual translated autonomous strip for both signs. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology Metric
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.MovingEndCoverage

open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Native.StripAnalysis

open JainFirst.Floer JainFirst.Floer.V4
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeRelativeContinuationSection


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5500000
set_option Elab.async false
set_option maxRecDepth 4096

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "S₀" => Floer.closedStrip


variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {P : StripData form} {L₀ L₁ : Set M}
  {lower upper : ChordInterval → Set M}



variable {x y : HamiltonianChord P L₀ L₁} (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (J : InteriorPhaseTest A) (T : ℝ) {R₀ : ℝ}

theorem negative_support {input : C(ChordInterval,M)}
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)
    (h : NegativeBreakingPreglueAt C w u R₀) :
    ∀ᶠ R in atTop, ∀ z ∈ tsupport J.cutoff,
      (z-(breakingShift false R,0)).1 ∈ sourceTails (|T|+2) ∧
      stripMap u.map z = stripMap (negativeBreakingPreglue C w u R)
        (z-(breakingShift false R,0)) := by
  obtain ⟨r,_,hr⟩ := exists_phaseColumn_support_radius J
  filter_upwards [eventually_ge_atTop R₀, end_phase_tails T r, eventually_ge_atTop (2*r+2)]
    with R hR ht hB z hz
  have hh := abs_le.mp (hr z hz)
  have hc : z-(R,0) ∈ S₀ := by
    change z.2 - 0 ∈ Icc (0:ℝ) 1
    rw [sub_zero]
    exact Ioo_subset_Icc_self (J.interior hz)
  refine ⟨(ht _ hh).1,?_⟩
  have ha : (z-(R,0)).1 ≤ -(R/2)-1 := by change z.1-R ≤ _; linarith [hh.2]
  rw [show breakingShift false R = R from rfl, (h.at_length R hR).beyond _ hc ha, sub_add_cancel]

theorem positive_support {output : C(ChordInterval,M)}
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)
    (h : PositiveBreakingPreglueAt C w u R₀) :
    ∀ᶠ R in atTop, ∀ z ∈ tsupport J.cutoff,
      (z-(breakingShift true R,0)).1 ∈ sourceTails (|T|+2) ∧
      stripMap u.map z = stripMap (positiveBreakingPreglue C w u R)
        (z-(breakingShift true R,0)) := by
  obtain ⟨r,_,hr⟩ := exists_phaseColumn_support_radius J
  filter_upwards [eventually_ge_atTop R₀, end_phase_tails T r, eventually_ge_atTop (2*r+2)]
    with R hR ht hB z hz
  have hh := abs_le.mp (hr z hz)
  have he : z-(breakingShift true R,0) = z+(R,0) := by
    simp only [breakingShift, ite_true, sub_eq_add_neg, Prod.neg_mk, neg_neg, neg_zero]
  rw [he]
  have hc : z+(R,0) ∈ S₀ := by
    change z.2 + 0 ∈ Icc (0:ℝ) 1
    rw [add_zero]
    exact Ioo_subset_Icc_self (J.interior hz)
  refine ⟨(ht _ hh).2,?_⟩
  have ha : R/2+1 ≤ (z+(R,0)).1 := by change _ ≤ z.1+R; linarith [hh.1]
  rw [(h.at_length R hR).beyond _ hc ha, add_sub_cancel_right]

end JainFirst.Unconditional.MovingEndCoverage
