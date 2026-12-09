module

public import JainFirst.Unconditional.ContinuationCoherentClass.MovingPositiveDisplacement
public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView
public import JainFirst.Pairwise.HamiltonianImageContinuationWeights
public import JainFirst.Floer.StripBreakClock
public import JainFirst.Floer.SignedSquareReparametrization
import all JainFirst.Unconditional.ContinuationPreglueClass.NegativeCompactClocks

/-! An end-fixing comparison clock for the actual positive variable-track
continuation preglue and its literal sewn square. The small physical splice
is read in the very same retained chord coordinates. The fixed labels are the original coefficient labels supplied by inclusion;
no analytic track, component, chord coordinate or physical map is changed.
No class or energy comparison is an input. -/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels
open JainFirst.Native.BlockG2 (lengthShift continuous_lengthShift lengthShift_finish
  lengthShift_stripParameter)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form}
  {K : ContinuationData form} {L₀ L₁ Low : Set M}
  {lower : CI → Set M}
  {middle input : HamiltonianChord P L₀ L₁} {output : C(CI,M)}
  (C : ChordFlowCoordinates P L₀ L₁ middle.val V)
  (w : ContinuationStrip K lower (fun _ ↦ L₁) middle.val output)
  (u : Strip P input middle)
  (hEnd : L₀ ⊆ Low) (hLower : ∀ t, lower t ⊆ Low)

/-- The exact clock of the original positive preglue: the unshifted
left part and restored right part keep their literal maps; the transition
is uniformly near the original full matching chord. -/
theorem eventually_positiveMovingPreglue_close_literalSew
    (hAt : ∀ᶠ R : ℝ in atTop, PositiveBreakingPreglueAtLength C w u R)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∃ q : C(CI,CI), q 0 = 0 ∧ q 1 = 1 ∧
      dist ((positiveBreakingPreglue C w u R).comp (squareLengthReparam q))
        ((coefficientView hLower w).sewMap (coefficientView (fun _ ↦ hEnd) u.toContinuation)) < ε := by
  obtain ⟨Tₗ,hTₗ⟩ := ContinuationPreglueClass.compactSquare_pos_tail w.map middle.val w.atInput (half_pos hε)
  obtain ⟨Tᵣ,hTᵣ⟩ := ContinuationPreglueClass.compactSquare_neg_tail u.map middle.val u.atOutput (half_pos hε)
  let T := max 1 (max Tₗ (-Tᵣ))
  have hTl : Tₗ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTr : -T ≤ Tᵣ := by
    have hh : -Tᵣ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  filter_upwards [hAt, eventually_positiveMovingPreglue_splice_close_chord C w u hAt
    (ε / 2) (half_pos hε), eventually_ge_atTop (2 * (T+1))]
    with R hR hCenter hLong
  let U := positiveBreakingPreglue C w u R
  let l : C(CI,CI) := ContinuousMap.id CI
  let r : C(CI,CI) := ⟨lengthShift R,
    continuous_lengthShift.comp (continuous_const.prodMk continuous_id)⟩
  let a := stripParameter T
  let b := stripParameter (-T)
  let mid := stripParameter (R/2)
  have hrb : r b = stripParameter (-T+R) := by
    change lengthShift R (stripParameter (-T)) = _
    rw [lengthShift_stripParameter]
  have hlaMid : l a ≤ mid := by
    change stripParameter T ≤ stripParameter (R/2)
    exact ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)
  have hmrb : mid ≤ r b := by
    rw [hrb]
    exact ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)
  have hLB (s : CI) (hs : s ≤ a) (t : CI) :
      dist (U (l s,t)) ((coefficientView hLower w).compactifiedPath s t) < ε := by
    change dist (U (s,t)) (w.map (s,t)) < ε
    have h₀ : a ≤ stripParameter (R/2-1) :=
      ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)
    rw [hR.central_compact _ (hs.trans h₀), dist_self]
    exact hε
  have hRB (s : CI) (hs : b ≤ s) (t : CI) :
      dist (U (r s,t)) ((coefficientView (fun _ ↦ hEnd) u.toContinuation).compactifiedPath s t) < ε := by
    rcases ContinuationBreakingPreglue.chordInterval_cases s with rfl | rfl | ⟨x,rfl⟩
    · exact ((stripParameter_val_mem_Ioo (-T)).1.not_ge hs).elim
    · change dist (U (lengthShift R chordFinish,t)) (u.map (chordFinish,t)) < ε
      rw [lengthShift_finish, hR.atInput, u.atInput, dist_self]
      exact hε
    · have hx : -T ≤ x := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.mp hs
      change dist (U (lengthShift R (stripParameter x),t)) (u.map (stripParameter x,t)) < ε
      rw [lengthShift_stripParameter]
      have hc : stripParameter (R/2+1) ≤ stripParameter (x+R) :=
        ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)
      rw [hR.beyond_compact _ hc, compactStripShift_finite, add_neg_cancel_right, dist_self]
      exact hε
  have hN (s : CI) (hs : s ∈ Icc (l a) (r b)) (t : CI) :
      dist (U (s,t)) (middle.val t) < ε/2 := by
    change s ∈ Icc a (r b) at hs
    rw [hrb] at hs
    rcases ContinuationBreakingPreglue.chordInterval_cases s with rfl | rfl | ⟨x,rfl⟩
    · exact ((stripParameter_val_mem_Ioo T).1.not_ge hs.1).elim
    · exact ((stripParameter_val_mem_Ioo (-T+R)).2.not_ge hs.2).elim
    have hx₀ : T ≤ x := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.mp hs.1
    have hx₁ : x ≤ -T+R := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.mp hs.2
    by_cases hW : x ≤ R/2-1
    · have he : stripParameter x ≤ stripParameter (R/2-1) :=
        ContinuationBreakingPreglue.stripParameter_strictMono.monotone hW
      rw [hR.central_compact _ he]
      exact hTₗ _ (ContinuationBreakingPreglue.stripParameter_strictMono.monotone (hTl.trans hx₀)) t
    by_cases hU : R/2+1 ≤ x
    · have he : stripParameter (R/2+1) ≤ stripParameter x :=
        ContinuationBreakingPreglue.stripParameter_strictMono.monotone hU
      rw [hR.beyond_compact _ he, compactStripShift_finite]
      exact hTᵣ _ (ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)) t
    exact hCenter x (abs_lt.mpr ⟨by linarith,by linarith⟩) t
  exact exists_squareLengthReparam_close_of_two_level_controls U
    (coefficientView hLower w).compactifiedPath (coefficientView (fun _ ↦ hEnd) u.toContinuation).compactifiedPath l r
    rfl (lengthShift_finish _) (stripParameter_val_mem_Ioo T).2
    (stripParameter_val_mem_Ioo (-T)).1 hlaMid hmrb hε hLB hRB hN
    (fun s hs t ↦ hTₗ s ((ContinuationBreakingPreglue.stripParameter_strictMono.monotone hTl).trans hs) t)
    (fun s hs t ↦ hTᵣ s (hs.trans (ContinuationBreakingPreglue.stripParameter_strictMono.monotone hTr)) t)

end JainFirst.Unconditional.ContinuationCoherentClass

/-- info: 'JainFirst.Unconditional.ContinuationCoherentClass.eventually_positiveMovingPreglue_close_literalSew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCoherentClass.eventually_positiveMovingPreglue_close_literalSew
