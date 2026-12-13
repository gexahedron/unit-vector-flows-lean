module
public import JainFirst.Unconditional.CompactCompositionError.Splice

public import JainFirst.Unconditional.MovingEndCoverage.Windows
public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeComparison
public import JainFirst.Unconditional.ContinuationBreakingPreglue.EndCoordinates
import all JainFirst.Floer.ContinuationCore

/-! Compare both actual components to a splice with arbitrary centre and unbounded gap. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingEndCoverage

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

theorem end_distance
    (v : ∀ n, ContinuationStrip (D n) (l n) (h n) input output)
    (g : HamiltonianChord P L₀ L₁) (C : ChordFlowCoordinates P L₀ L₁ g.val V)
    (u : ContinuationStrip K₁ l₁ h₁ g.val output)
    (w : ContinuationStrip K₂ l₂ h₂ input g.val)
    (Y : ℕ → C(Square,M))
    (a b : ℕ → ℝ) (hgap : Tendsto (fun n ↦ b n - a n) atTop atTop)
    (hg : ∀ᶠ n in atTop,
      EqOn (stripMap (Y n)) (fun z : ℝ × ℝ ↦
        formula C u.map w.map ((b n-a n)/2) (z.1-(a n+b n)/2,z.2)) closedStrip ∧
        ∀ t, Y n (chordStart,t) = output t ∧ Y n (chordFinish,t) = input t)
    (hleft : CompactReading (fun n ↦ (v n).map) a u.map)
    (hright : CompactReading (fun n ↦ (v n).map) b w.map)
    {F : Set C(CI,M)} (hF : F.Finite)
    (hout : output ∈ F) (hm : g.val ∈ F) (hin : input ∈ F)
    (hnear : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      R ≤ |s - a n| → R ≤ |s - b n| → ∃ x ∈ F, dist (slice (v n) s) x < ε) :
    Tendsto (fun n ↦ dist (v n).map (Y n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hq : 0 < ε / 4 := by positivity
  have hw := end_windows (fun n ↦ slice (v n)) (fun _ ↦ continuous_slice _)
    (slice u) (slice w) a b hgap hF hout hm hin
    (compactReading_uniform_slices hleft) (compactReading_uniform_slices hright)
    (tendsto_slice_atBot u) (tendsto_slice_atTop u)
    (tendsto_slice_atBot w) (tendsto_slice_atTop w)
    (fun _ ↦ tendsto_slice_atBot _) (fun _ ↦ tendsto_slice_atTop _) hnear hq
  have hmid := eventually_flowedSplice_close_chord C u.map w.map u.atInput w.atOutput (ε/4) hq
  have hd : Tendsto (fun n ↦ (b n-a n)/2) atTop atTop := hgap.atTop_div_const (by norm_num)
  filter_upwards [hw, hd.eventually hmid, hg] with n hn hm' hG
  have hAll : ∀ q : Square, dist ((v n).map q) (Y n q) ≤ ε / 2 := by
    rintro ⟨x,t⟩
    rcases chordInterval_cases x with rfl | rfl | ⟨s,rfl⟩
    · rw [(v n).atOutput, (hG.2 t).1, dist_self]
      exact (half_pos hε).le
    · rw [(v n).atInput, (hG.2 t).2, dist_self]
      exact (half_pos hε).le
    have hz : (s,t.val) ∈ closedStrip := t.property
    have he : stripMap (Y n) (s,t.val) =
        formula C u.map w.map ((b n-a n)/2) (s-(a n+b n)/2,t.val) := hG.1 hz
    by_cases hL : s ≤ (a n+b n)/2-1
    · rw [formula_left _ _ _ (show (s-(a n+b n)/2,t.val).1 ≤ -1 by change s-_ ≤ _; linarith)] at he
      simp only [stripMap, Prod.fst_add, Prod.snd_add, add_zero,
        show s-(a n+b n)/2 + (b n-a n)/2 = s-a n by ring,
        projIcc_of_mem zero_le_one t.property] at he
      rw [he]
      have h := (ContinuousMap.dist_apply_le_dist
        (f := slice (v n) s) (g := slice u (s - a n)) t).trans_lt (hn.1 s hL)
      exact h.le.trans (by linarith)
    by_cases hR : (a n+b n)/2+1 ≤ s
    · rw [formula_right _ _ _ (show 1 ≤ (s-(a n+b n)/2,t.val).1 by change _ ≤ s-_; linarith)] at he
      simp only [stripMap, Prod.fst_sub, Prod.snd_sub, sub_zero,
        show s-(a n+b n)/2 - (b n-a n)/2 = s-b n by ring,
        projIcc_of_mem zero_le_one t.property] at he
      rw [he]
      have h := (ContinuousMap.dist_apply_le_dist
        (f := slice (v n) s) (g := slice w (s - b n)) t).trans_lt (hn.2.1 s hR)
      exact h.le.trans (by linarith)
    have hs : s-(a n+b n)/2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h₁ := (ContinuousMap.dist_apply_le_dist
      (f := slice (v n) s) (g := g.val) t).trans_lt (hn.2.2 s (abs_le.mpr hs))
    have h₂ : dist (Y n (stripParameter s,t)) (g.val t) < ε / 4 := by
      have hy : stripMap (Y n) (s,t.val) = Y n (stripParameter s,t) := by
        simp only [stripMap, projIcc_of_mem zero_le_one t.property]
      rw [← hy, he]
      exact hm' _ hs t
    apply (dist_triangle _ (g.val t) _).trans
    rw [dist_comm (g.val t)]
    exact (add_le_add h₁.le h₂.le).trans (by linarith)
  have hd := (ContinuousMap.dist_le (half_pos hε).le).2 hAll
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using
    hd.trans_lt (half_lt_self hε)

end JainFirst.Unconditional.MovingEndCoverage
