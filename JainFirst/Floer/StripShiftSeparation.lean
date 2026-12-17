module

public import JainFirst.Floer.CompactStripShift
public import JainFirst.Floer.StripCore
public import JainFirst.Floer.StripParameterTopology
import all JainFirst.Floer.Strip
import Mathlib.Topology.Order.Compact

/-!
# Large shifts are separated in the native compact-open topology

A nonzero period would contradict the fixed chord limit of the original
map. The end limits also give a positive separation for all sufficiently
large shifts, while compactness controls the remaining bounded annulus.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer


set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 100000

local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

private theorem periodic_eq_limit {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℝ → X} {a : ℝ} {l : X} (hper : Periodic f a) (ha : 0 < a)
    (hlim : Tendsto f atTop (𝓝 l)) (s : ℝ) : f s = l := by
  have hseq : Tendsto (fun n : ℕ ↦ s + (n : ℝ) * a) atTop atTop :=
    tendsto_atTop_add_const_left _ s (tendsto_natCast_atTop_atTop.atTop_mul_const ha)
  have hconst : Tendsto (fun _ : ℕ ↦ f s) atTop (𝓝 l) := by
    exact (hlim.comp hseq).congr (fun n ↦ (hper.nat_mul n) s)
  exact tendsto_nhds_unique tendsto_const_nhds hconst

private theorem strip_eval_tendsto_input (u : Strip A input output) (t : ChordInterval) :
    Tendsto (fun s : ℝ ↦ u.map (stripParameter s, t)) atTop (𝓝 (input.val t)) := by
  rw [← u.atInput t]
  exact (u.map.continuous.tendsto (chordFinish, t)).comp
    (stripParameter_tendsto_atTop.prodMk_nhds tendsto_const_nhds)

private theorem strip_eval_tendsto_output (u : Strip A input output) (t : ChordInterval) :
    Tendsto (fun s : ℝ ↦ u.map (stripParameter s, t)) atBot (𝓝 (output.val t)) := by
  rw [← u.atOutput t]
  exact (u.map.continuous.tendsto (chordStart, t)).comp
    (stripParameter_tendsto_atBot.prodMk_nhds tendsto_const_nhds)

/-- A genuine nonstationary Hamiltonian strip has trivial longitudinal stabilizer. -/
theorem Strip.compactStripShift_eq_self_iff (u : Strip A input output) (hu : u.Nonstationary) (a : ℝ) :
    compactStripShift a u.map = u.map ↔ a = 0 := by
  refine ⟨fun ha ↦ ?_, fun h ↦ by rw [h, compactStripShift_zero]⟩
  have hPer (t : ChordInterval) : Periodic (fun s : ℝ ↦ u.map (stripParameter s, t)) a := by
    intro s
    have he := congrArg (fun f : C(Square, M) ↦ f (stripParameter s, t)) ha
    simpa only [compactStripShift_finite] using he
  have hPos (b : ℝ) (hb : 0 < b)
      (hP : ∀ t : ChordInterval, Periodic (fun s : ℝ ↦ u.map (stripParameter s, t)) b) : False := by
    obtain ⟨s, s', t, hne⟩ := hu
    have hEq (r : ℝ) := periodic_eq_limit (hP t) hb (strip_eval_tendsto_input u t) r
    exact hne ((hEq s).trans (hEq s').symm)
  rcases lt_trichotomy a 0 with h | h | h
  · exact False.elim (hPos (-a) (neg_pos.mpr h) (fun t ↦ (hPer t).neg))
  · exact h
  · exact False.elim (hPos a h hPer)

private theorem exists_compactStripShift_tail_bound (u : Strip A input output) (hu : u.Nonstationary) (out : Bool) :
    ∃ c > (0 : ℝ), ∃ R ≥ (0 : ℝ), ∀ a : ℝ, (if out then a ≤ -R else R ≤ a) →
      c ≤ dist (compactStripShift a u.map) u.map := by
  let g := if out then output else input
  have hSpot : ∃ (s : ℝ) (t : ChordInterval), u.map (stripParameter s, t) ≠ g.val t := by
    by_contra! ht
    obtain ⟨s, s', t, hne⟩ := hu
    exact hne ((ht s t).trans (ht s' t).symm)
  obtain ⟨s, t, ht⟩ := hSpot
  let y := u.map (stripParameter s, t)
  let F := if out then (atBot : Filter ℝ) else atTop
  let d := dist (g.val t) y
  have hd : 0 < d := dist_pos.mpr ht.symm
  have hlim : Tendsto (fun a : ℝ ↦ u.map (stripParameter (s + a), t)) F (𝓝 (g.val t)) := by
    cases out
    · exact (strip_eval_tendsto_input u t).comp (tendsto_atTop_add_const_left _ s tendsto_id)
    · exact (strip_eval_tendsto_output u t).comp (tendsto_atBot_add_const_left _ s tendsto_id)
  have hD : Tendsto (fun a : ℝ ↦ dist (u.map (stripParameter (s + a), t)) y) F (𝓝 d) :=
    ((continuous_id.dist continuous_const).tendsto (g.val t)).comp hlim
  have hWin : Set.Ioi (d / 2) ∈ 𝓝 d := isOpen_Ioi.mem_nhds (half_lt_self hd)
  have hTail : ∀ᶠ a in F, d / 2 < dist (u.map (stripParameter (s + a), t)) y := hD hWin
  have hBd (a : ℝ) : dist (u.map (stripParameter (s + a), t)) y ≤ dist (compactStripShift a u.map) u.map := by
    simpa only [compactStripShift_finite] using
      (ContinuousMap.dist_apply_le_dist (f := compactStripShift a u.map) (g := u.map) (stripParameter s, t))
  refine ⟨d / 2, half_pos hd, ?_⟩
  cases out
  · obtain ⟨R, hR⟩ := eventually_atTop.1 hTail
    exact ⟨max 0 R, le_max_left _ _, fun a ha ↦ (hR a ((le_max_right _ _).trans ha)).le.trans (hBd a)⟩
  · obtain ⟨R, hR⟩ := eventually_atBot.1 hTail
    refine ⟨max 0 (-R), le_max_left _ _, fun a ha ↦ ?_⟩
    have hRR : -(max 0 (-R)) ≤ R := by simpa only [neg_neg] using neg_le_neg (le_max_right 0 (-R))
    exact (hR a (ha.trans hRR)).le.trans (hBd a)

/-- The central map is uniformly separated from every shift whose
longitudinal parameter is outside the prescribed neighborhood of zero. -/
theorem Strip.exists_dist_compactStripShift_ge (u : Strip A input output) (hu : u.Nonstationary)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ a : ℝ, ε ≤ |a| → c ≤ dist (compactStripShift a u.map) u.map := by
  obtain ⟨c₀, hc₀, R₀, _, h₀⟩ := exists_compactStripShift_tail_bound u hu true
  obtain ⟨c₁, hc₁, R₁, _, h₁⟩ := exists_compactStripShift_tail_bound u hu false
  let R := max ε (max R₀ R₁)
  have hrε : ε ≤ R := le_max_left _ _
  have hR₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR₁ : R₁ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  let K := Icc (-R) R ∩ {a : ℝ | ε ≤ |a|}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hKnon : K.Nonempty :=
    ⟨ε, ⟨(neg_nonpos.mpr ((hε.le).trans hrε)).trans hε.le, hrε⟩, by simp [abs_of_pos hε]⟩
  let f := fun a : ℝ ↦ dist (compactStripShift a u.map) u.map
  have hf : Continuous f := (continuous_compactStripShift.comp (continuous_id.prodMk continuous_const)).dist
    continuous_const
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hKnon hf.continuousOn
  have han : a ≠ 0 := by
    intro he
    have hz : ε ≤ |a| := ha.2
    rw [he, abs_zero] at hz
    exact hε.not_ge hz
  have hfa : 0 < f a := dist_pos.mpr (mt (u.compactStripShift_eq_self_iff hu a).1 han)
  let c := min (min c₀ c₁) (f a)
  refine ⟨c, lt_min (lt_min hc₀ hc₁) hfa, fun b hb ↦ ?_⟩
  by_cases hL : b ≤ -R
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (h₀ b (hL.trans (neg_le_neg hR₀))))
  by_cases hR : R ≤ b
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (h₁ b (hR₁.trans hR)))
  exact (min_le_right _ _).trans (hmin ⟨⟨(lt_of_not_ge hL).le, (lt_of_not_ge hR).le⟩, hb⟩)

/-- Two maps sufficiently close to the same nonstationary native strip
can agree by translation only for a small shift. -/
theorem Strip.exists_translation_small_of_closeness (u : Strip A input output) (hu : u.Nonstationary)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > (0 : ℝ), ∀ (v w : C(Square, M)), dist v u.map < d → dist w u.map < d →
      ∀ a : ℝ, (∀ s t, v (stripParameter s, t) = w (stripParameter (s + a), t)) → |a| < ε := by
  obtain ⟨c, hc, hbound⟩ := u.exists_dist_compactStripShift_ge hu hε
  refine ⟨c / 2, half_pos hc, fun v w hv hw a ha ↦ ?_⟩
  have hvw : v = compactStripShift a w := compactStripMap_ext fun s t ↦
    (ha s t).trans (compactStripShift_finite a w s t).symm
  have hdist : dist (compactStripShift a u.map) u.map < c := calc
    _ ≤ dist (compactStripShift a u.map) (compactStripShift a w) + dist (compactStripShift a w) u.map :=
      dist_triangle _ _ _
    _ ≤ dist u.map w + dist v u.map := by
      rw [hvw]
      exact add_le_add (dist_compactStripShift_le a u.map w) le_rfl
    _ < c := by
      rw [dist_comm u.map w]
      linarith
  exact lt_of_not_ge (fun hn ↦ hdist.not_ge (hbound a hn))

end JainFirst.Floer
