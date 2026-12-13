module

public import JainFirst.Unconditional.MovingCompositionCoverage.Windows
public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeComparison
public import JainFirst.Unconditional.ContinuationBreakingPreglue.EndCoordinates
import all JainFirst.Floer.ContinuationCore

/-! Compare both actual levels and their common middle path to the
literal preglue at the given length, on the full compactified square. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingCompositionCoverage

open Floer ContinuationBreakingPreglue ContinuationLimitUniqueness ContinuationChordMatching
  ContinuationPreglueCloseness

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

theorem preglue_distance
    (v : ∀ n, ContinuationStrip (D n) (l n) (h n) input output)
    (g : HamiltonianChord P L₀ L₁) (hH : ∀ t x, P.hamiltonian (t,x) = 0)
    (u : ContinuationStrip K₁ l₁ h₁ g.val output)
    (w : ContinuationStrip K₂ l₂ h₂ input g.val)
    (Y : ℝ → C(Square,M))
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (Q₀ Q₁ : Submodule ℝ V) (hc : g.val chordStart ∈ ψ.source) (ho : ψ (g.val chordStart) = 0)
    (hl : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hh : ψ.toOpenPartialHomeomorph.IsImage L₁ Q₁)
    (hg : ∀ᶠ R : ℝ in atTop,
      EqOn (stripMap (Y R)) (JainFirst.StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
        (stripMap u.map) (stripMap w.map) R) closedStrip ∧
        ∀ t, Y R (chordStart,t) = output t ∧ Y R (chordFinish,t) = input t)
    (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (hleft : CompactReading (fun n ↦ (v n).map) (fun n ↦ -T n) u.map)
    (hright : CompactReading (fun n ↦ (v n).map) T w.map)
    {F : Set C(CI,M)} (hF : F.Finite)
    (hout : output ∈ F) (hm : g.val ∈ F) (hin : input ∈ F)
    (hnear : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      R ≤ |s - -T n| → R ≤ |s - T n| → ∃ x ∈ F, dist (slice (v n) s) x < ε) :
    Tendsto (fun n ↦ dist (v n).map (Y (T n))) atTop (𝓝 0) := by
  let C := zeroHCoordinatesOfChart P hH g ψ hc ho Q₀ Q₁ hl hh
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hq : 0 < ε / 4 := by positivity
  have hw := two_transition_windows (fun n ↦ slice (v n)) (fun _ ↦ continuous_slice _)
    (slice u) (slice w) T hT hF hout hm hin
    (compactReading_uniform_slices hleft) (compactReading_uniform_slices hright)
    (tendsto_slice_atBot u) (tendsto_slice_atTop u)
    (tendsto_slice_atBot w) (tendsto_slice_atTop w)
    (fun _ ↦ tendsto_slice_atBot _) (fun _ ↦ tendsto_slice_atTop _) hnear hq
  have hmid := eventually_flowedSplice_close_chord C u.map w.map u.atInput w.atOutput (ε/4) hq
  filter_upwards [hw, hT.eventually hmid, hT.eventually hg] with n hn hm' hG
  have hAll : ∀ q : Square, dist ((v n).map q) (Y (T n) q) ≤ ε / 2 := by
    rintro ⟨x,t⟩
    rcases chordInterval_cases x with rfl | rfl | ⟨s,rfl⟩
    · rw [(v n).atOutput, (hG.2 t).1, dist_self]
      exact (half_pos hε).le
    · rw [(v n).atInput, (hG.2 t).2, dist_self]
      exact (half_pos hε).le
    have hz : (s,t.val) ∈ closedStrip := t.property
    have he := hG.1 hz
    by_cases hL : s ≤ -1
    · rw [JainFirst.StripGluing.chartPreglue_left _ _ _ (show (s,t.val).1 ≤ -1 from hL)] at he
      simp only [stripMap, Prod.fst_add, Prod.snd_add, add_zero,
        projIcc_of_mem zero_le_one t.property] at he
      rw [he]
      have h := (ContinuousMap.dist_apply_le_dist
        (f := slice (v n) s) (g := slice u (s + T n)) t).trans_lt (hn.1 s hL)
      exact h.le.trans (by linarith)
    by_cases hR : 1 ≤ s
    · rw [JainFirst.StripGluing.chartPreglue_right _ _ _ (show 1 ≤ (s,t.val).1 from hR)] at he
      simp only [stripMap, Prod.fst_sub, Prod.snd_sub, sub_zero,
        projIcc_of_mem zero_le_one t.property] at he
      rw [he]
      have h := (ContinuousMap.dist_apply_le_dist
        (f := slice (v n) s) (g := slice w (s - T n)) t).trans_lt (hn.2.1 s hR)
      exact h.le.trans (by linarith)
    have hs : s ∈ Icc (-1 : ℝ) 1 := ⟨(not_le.mp hL).le,(not_le.mp hR).le⟩
    have h₁ := (ContinuousMap.dist_apply_le_dist
      (f := slice (v n) s) (g := g.val) t).trans_lt (hn.2.2 s (abs_le.mpr hs))
    have h₂ : dist (Y (T n) (stripParameter s,t)) (g.val t) < ε / 4 := by
      have hy : stripMap (Y (T n)) (s,t.val) = Y (T n) (stripParameter s,t) := by
        simp only [stripMap, projIcc_of_mem zero_le_one t.property]
      rw [← hy, he]
      exact hm' s hs t
    apply (dist_triangle _ (g.val t) _).trans
    rw [dist_comm (g.val t)]
    exact (add_le_add h₁.le h₂.le).trans (by linarith)
  have hd := (ContinuousMap.dist_le (half_pos hε).le).2 hAll
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using
    hd.trans_lt (half_lt_self hε)

end JainFirst.Unconditional.MovingCompositionCoverage
