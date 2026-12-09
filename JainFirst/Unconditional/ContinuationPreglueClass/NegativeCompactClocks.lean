module

public import JainFirst.Unconditional.ContinuationPreglueClass.NegativeNeckDisplacement
public import JainFirst.Pairwise.HamiltonianImageContinuationWeights
public import JainFirst.Floer.StripBreakClock
public import JainFirst.Floer.SignedSquareReparametrization

/-! An end-fixing comparison clock for the actual negative fixed-compact
continuation preglue and its literal sewn square. The small physical splice
is read in the very same retained chord coordinates. No class or energy
comparison is an input. -/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationPreglueClass

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Native.BlockG2 (lengthShift continuous_lengthShift lengthShift_start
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
  {K : ContinuationData form} {L₀ L₁ : Set M}
  {middle output : HamiltonianChord P L₀ L₁} {input : C(CI,M)}
  (C : ChordFlowCoordinates P L₀ L₁ middle.val V)
  (w : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) input middle.val)
  (u : Strip P middle output)

private theorem compactSquare_pos_tail (f : C(Square,M)) (γ : C(CI,M))
    (hf : ∀ t, f (chordFinish,t) = γ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ s ≥ stripParameter T, ∀ t : CI, dist (f (s,t)) (γ t) < ε := by
  have he : f.curry chordFinish = γ := ContinuousMap.ext hf
  have h : Tendsto (fun s : ℝ ↦ f.curry (stripParameter s)) atTop (𝓝 γ) := by
    simpa only [Function.comp_def, he] using
      f.curry.continuous.continuousAt.tendsto.comp stripParameter_tendsto_atTop
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 h) ε hε)
  refine ⟨T,fun s hs t ↦ ?_⟩
  rcases ContinuationBreakingPreglue.chordInterval_cases s with rfl | rfl | ⟨x,rfl⟩
  · exact ((stripParameter_val_mem_Ioo T).1.not_ge hs).elim
  · rw [hf t,dist_self]
    exact hε
  · exact (ContinuousMap.dist_apply_le_dist (f := f.curry (stripParameter x)) (g := γ) t).trans_lt
      (hT x (ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.mp hs))

private theorem compactSquare_neg_tail (f : C(Square,M)) (γ : C(CI,M))
    (hf : ∀ t, f (chordStart,t) = γ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ s ≤ stripParameter T, ∀ t : CI, dist (f (s,t)) (γ t) < ε := by
  have he : f.curry chordStart = γ := ContinuousMap.ext hf
  have h : Tendsto (fun s : ℝ ↦ f.curry (stripParameter s)) atBot (𝓝 γ) := by
    simpa only [Function.comp_def, he] using
      f.curry.continuous.continuousAt.tendsto.comp stripParameter_tendsto_atBot
  obtain ⟨T,hT⟩ := eventually_atBot.1 ((Metric.tendsto_nhds.1 h) ε hε)
  refine ⟨T,fun s hs t ↦ ?_⟩
  rcases ContinuationBreakingPreglue.chordInterval_cases s with rfl | rfl | ⟨x,rfl⟩
  · rw [hf t,dist_self]
    exact hε
  · exact ((stripParameter_val_mem_Ioo T).2.not_ge hs).elim
  · exact (ContinuousMap.dist_apply_le_dist (f := f.curry (stripParameter x)) (g := γ) t).trans_lt
      (hT x (ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.mp hs))

/-- The exact two-level clock of the original negative preglue. The original
shifted and unshifted portions have literal value identities; the in-splice
estimate is the checked displacement at the actual full matched chord. -/
theorem eventually_negativePreglue_close_literalSew
    (hAt : ∀ᶠ R : ℝ in atTop, NegativeBreakingPreglueAtLength C w u R)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∃ q : C(CI,CI), q 0 = 0 ∧ q 1 = 1 ∧
      dist ((negativeBreakingPreglue C w u R).comp (squareLengthReparam q))
        (u.toContinuation.sewMap w) < ε := by
  obtain ⟨Tₗ,hTₗ⟩ := compactSquare_pos_tail u.map middle.val u.atInput (half_pos hε)
  obtain ⟨Tᵣ,hTᵣ⟩ := compactSquare_neg_tail w.map middle.val w.atOutput (half_pos hε)
  let T := max 1 (max Tₗ (-Tᵣ))
  have hTl : Tₗ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTr : -T ≤ Tᵣ := by
    have hh : -Tᵣ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  filter_upwards [hAt, eventually_negativePreglue_splice_close_chord C w u hAt
    (ε / 2) (half_pos hε), eventually_ge_atTop (2 * (T+1))]
    with R hR hCenter hLong
  let U := negativeBreakingPreglue C w u R
  let l : C(CI,CI) := ⟨lengthShift (-R),
    continuous_lengthShift.comp (continuous_const.prodMk continuous_id)⟩
  let r : C(CI,CI) := ContinuousMap.id CI
  let a := stripParameter T
  let b := stripParameter (-T)
  let mid := stripParameter (-(R/2))
  have hla : l a = stripParameter (T-R) := by
    change lengthShift (-R) (stripParameter T) = _
    simp only [lengthShift_stripParameter, sub_eq_add_neg]
  have hlaMid : l a ≤ mid := by
    rw [hla]
    exact ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)
  have hmrb : mid ≤ r b := by
    change stripParameter (-(R/2)) ≤ stripParameter (-T)
    exact ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)
  have hLB (s : CI) (hs : s ≤ a) (t : CI) :
      dist (U (l s,t)) (u.toContinuation.compactifiedPath s t) < ε := by
    rcases ContinuationBreakingPreglue.chordInterval_cases s with rfl | rfl | ⟨x,rfl⟩
    · change dist (U (lengthShift (-R) chordStart,t)) (u.map (chordStart,t)) < ε
      rw [lengthShift_start, hR.atOutput, u.atOutput, dist_self]
      exact hε
    · exact ((stripParameter_val_mem_Ioo T).2.not_ge hs).elim
    · have hx : x ≤ T := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.mp hs
      change dist (U (lengthShift (-R) (stripParameter x),t)) (u.map (stripParameter x,t)) < ε
      rw [lengthShift_stripParameter]
      have hc : stripParameter (x + -R) ≤ stripParameter (-(R/2)-1) :=
        ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)
      rw [hR.beyond_compact _ hc, compactStripShift_finite, neg_add_cancel_right, dist_self]
      exact hε
  have hRB (s : CI) (hs : b ≤ s) (t : CI) :
      dist (U (r s,t)) (w.compactifiedPath s t) < ε := by
    change dist (U (s,t)) (w.map (s,t)) < ε
    have h₀ : stripParameter (-(R/2)+1) ≤ b :=
      ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)
    rw [hR.central_compact _ (h₀.trans hs), dist_self]
    exact hε
  have hN (s : CI) (hs : s ∈ Icc (l a) (r b)) (t : CI) :
      dist (U (s,t)) (middle.val t) < ε/2 := by
    change s ∈ Icc (l a) b at hs
    rw [hla] at hs
    rcases ContinuationBreakingPreglue.chordInterval_cases s with rfl | rfl | ⟨x,rfl⟩
    · exact ((stripParameter_val_mem_Ioo (T-R)).1.not_ge hs.1).elim
    · exact ((stripParameter_val_mem_Ioo (-T)).2.not_ge hs.2).elim
    have hx₀ : T-R ≤ x := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.mp hs.1
    have hx₁ : x ≤ -T := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.mp hs.2
    by_cases hL : x ≤ -(R/2)-1
    · have he : stripParameter x ≤ stripParameter (-(R/2)-1) :=
        ContinuationBreakingPreglue.stripParameter_strictMono.monotone hL
      rw [hR.beyond_compact _ he, compactStripShift_finite]
      exact hTₗ _ (ContinuationBreakingPreglue.stripParameter_strictMono.monotone (by linarith)) t
    by_cases hW : -(R/2)+1 ≤ x
    · have he : stripParameter (-(R/2)+1) ≤ stripParameter x :=
        ContinuationBreakingPreglue.stripParameter_strictMono.monotone hW
      rw [hR.central_compact _ he]
      exact hTᵣ _ (ContinuationBreakingPreglue.stripParameter_strictMono.monotone (hx₁.trans hTr)) t
    exact hCenter x (abs_lt.mpr ⟨by linarith,by linarith⟩) t
  exact exists_squareLengthReparam_close_of_two_level_controls U
    u.toContinuation.compactifiedPath w.compactifiedPath l r
    (lengthShift_start _) rfl (stripParameter_val_mem_Ioo T).2
    (stripParameter_val_mem_Ioo (-T)).1 hlaMid hmrb hε hLB hRB hN
    (fun s hs t ↦ hTₗ s ((ContinuationBreakingPreglue.stripParameter_strictMono.monotone hTl).trans hs) t)
    (fun s hs t ↦ hTᵣ s (hs.trans (ContinuationBreakingPreglue.stripParameter_strictMono.monotone hTr)) t)

end JainFirst.Unconditional.ContinuationPreglueClass

/-- info: 'JainFirst.Unconditional.ContinuationPreglueClass.eventually_negativePreglue_close_literalSew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationPreglueClass.eventually_negativePreglue_close_literalSew
