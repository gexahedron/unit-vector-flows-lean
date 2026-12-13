module
public import JainFirst.Unconditional.MovingTotalHomotopy.Tracks
public import JainFirst.Unconditional.CompactCompositionError.Splice

public import JainFirst.Unconditional.MovingEndCoverage.Windows
public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeComparison
public import JainFirst.Unconditional.ContinuationBreakingPreglue.EndCoordinates
import all JainFirst.Floer.ContinuationCore

/-! The retained splicing formula tracks both input maps all the way to the middle window. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingTotalHomotopy

open Floer ContinuationBreakingPreglue ContinuationLimitUniqueness ContinuationChordMatching
  ContinuationPreglueCloseness CompactCompositionError

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "CI" => ChordInterval
local notation "Square" => (CI × CI)

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {l h : ℕ → CI → Set M} {P : StripData form} {L₀ L₁ : Set M}
  {K₁ K₂ : ContinuationData form} {l₁ h₁ l₂ h₂ : CI → Set M}
  {input output : C(CI, M)}


theorem splice_tracks
    {g : HamiltonianChord P L₀ L₁} (C : ChordFlowCoordinates P L₀ L₁ g.val V)
    {u w : C(Square,M)} (hu : ∀ t, u (chordFinish,t) = g.val t)
    (hw : ∀ t, w (chordStart,t) = g.val t)
    {Y : ℝ → C(Square,M)} {a b : ℝ → ℝ} (hgap : Tendsto (fun n ↦ b n - a n) atTop atTop)
    (hg : ∀ᶠ n in atTop,
      EqOn (stripMap (Y n)) (fun z : ℝ × ℝ ↦
        formula C u w ((b n-a n)/2) (z.1-(a n+b n)/2,z.2)) closedStrip) :
    Tracks u w Y a b := by
  have he : ∀ᶠ n in atTop, ∀ (s : ℝ) (t : CI), Y n (stripParameter s,t) =
      formula C u w ((b n-a n)/2) (s-(a n+b n)/2,t.val) := by
    filter_upwards [hg] with n hn s t
    have hz : (s,t.val) ∈ closedStrip := t.property
    have h := hn hz
    simpa only [stripMap,projIcc_of_mem zero_le_one t.property] using h
  apply tracks_of_neck hu hw hgap
  · filter_upwards [he] with n hn
    constructor
    · intro s hs t
      unfold middle at hs
      rw [hn,formula_left _ _ _ (show (s-(a n+b n)/2,t.val).1 ≤ -1 by
        change s-_ ≤ _; linarith)]
      simp only [stripMap,Prod.fst_add,Prod.snd_add,add_zero,
        show s-(a n+b n)/2 + (b n-a n)/2 = s-a n by ring,
        projIcc_of_mem zero_le_one t.property]
    intro s hs t
    unfold middle at hs
    rw [hn,formula_right _ _ _ (show 1 ≤ (s-(a n+b n)/2,t.val).1 by
      change _ ≤ s-_; linarith)]
    simp only [stripMap,Prod.fst_sub,Prod.snd_sub,sub_zero,
      show s-(a n+b n)/2 - (b n-a n)/2 = s-b n by ring,
      projIcc_of_mem zero_le_one t.property]
  intro ε hε
  have hmid := eventually_flowedSplice_close_chord C u w hu hw ε hε
  have hd : Tendsto (fun n ↦ (b n-a n)/2) atTop atTop := hgap.atTop_div_const (by norm_num)
  filter_upwards [he,hd.eventually hmid] with n hn hm s hs t
  rw [hn]
  have hs' : s-(a n+b n)/2 ∈ Icc (-1 : ℝ) 1 := by
    unfold middle at hs
    constructor <;> linarith [hs.1,hs.2]
  exact hm _ hs' t

end JainFirst.Unconditional.MovingTotalHomotopy
