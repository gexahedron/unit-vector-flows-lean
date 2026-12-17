module

public import JainFirst.Unconditional.Gluing.StripBrokenConvergence

/-!
# Gate 4, package 3 (strip level): glued strips converge to the broken pair

The actual pregluing `chordFlowChartPreglue A hσ u v ψ R`
(`exists_roundGraphRelativePair_twoStripPregluing`) equals `u (· + (R, 0))` on `s ≤ -1` and
`v (· - (R, 0))` on `s ≥ 1`. This file proves that any strips uniformly `C⁰`-close to such
pregluings, with closeness `η m → 0`, lengths `R m → ∞` and energy `E u + E v`, converge to the
broken pair in the sense of `StripBrokenConverges` (centres `0`, shifts `R m`):

* `stripBrokenConverges_of_dist_preglue`.

For the glued family the two inputs are: the `C⁰` bound `dist (glued R) (preglue R) ≤ C ‖sol R‖`
(uniform tube Lipschitz constant times the value bound, with `‖sol R‖ ≤ 2 A ‖sec R 0‖ → 0`) and the
energy identity for strips in the class of the broken pair. Intermediate result.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.Gluing

open JainFirst.Floer

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : StripData form) {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord A L₀ L₁}

/-- **Glued strips converge to the broken pair.** Strips `w m` within `η m → 0` (uniformly on the
closed strip) of maps `pre m` that coincide with `u (· + (R m, 0))` on `s ≤ -1` and with
`v (· - (R m, 0))` on `s ≥ 1`, with `R m → ∞` and energies `E u + E v`, converge to the broken
pair `(v, u)`. -/
theorem stripBrokenConverges_of_dist_preglue (w : ℕ → Strip A input output)
    (u : Strip A middle output) (v : Strip A input middle) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (pre : ℕ → ℝ × ℝ → M)
    (hpre_u : ∀ m, ∀ z ∈ closedStrip, z.1 ≤ -1 → pre m z = stripMap u.map (z + (R m, 0)))
    (hpre_v : ∀ m, ∀ z ∈ closedStrip, 1 ≤ z.1 → pre m z = stripMap v.map (z - (R m, 0)))
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hdist : ∀ m, ∀ z ∈ closedStrip, dist (stripMap (w m).map z) (pre m z) ≤ η m)
    (henergy : ∀ m, (w m).energy = u.energy + v.energy) :
    StripBrokenConverges A w u v := by
  refine ⟨fun _ ↦ 0, R, hR, fun K hK hKs ↦ ?_, ?_⟩
  · obtain ⟨Mb, hMb⟩ := hK.isBounded.exists_norm_le
    have hfst : ∀ z ∈ K, |z.1| ≤ Mb := fun z hz ↦ by
      have h := norm_fst_le z
      rw [Real.norm_eq_abs] at h
      exact h.trans (hMb z hz)
    have hshift : ∀ (z : ℝ × ℝ) (a : ℝ), z ∈ closedStrip → z + (a, 0) ∈ closedStrip := by
      intro z a hz
      change (z + (a, 0)).2 ∈ Icc (0 : ℝ) 1
      simpa using hz
    have hlarge : ∀ᶠ m in atTop, Mb + 1 ≤ R m := hR.eventually_ge_atTop (Mb + 1)
    constructor
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hlarge, hη.eventually (gt_mem_nhds hε)] with m hm hηm z hz
      have hzK := hfst z hz
      have hz' : z + (0 - R m, 0) ∈ closedStrip := hshift z _ (hKs hz)
      have hle : (z + (0 - R m, 0)).1 ≤ -1 := by
        simp only [Prod.fst_add, zero_sub]
        linarith [(abs_le.1 hzK).2]
      have hpre := hpre_u m _ hz' hle
      have hback : z + (0 - R m, 0) + (R m, 0) = z := by
        ext <;> simp
      rw [hback] at hpre
      rw [dist_comm, ← hpre]
      exact lt_of_le_of_lt (hdist m _ hz') hηm
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hlarge, hη.eventually (gt_mem_nhds hε)] with m hm hηm z hz
      have hzK := hfst z hz
      have hz' : z + (0 + R m, 0) ∈ closedStrip := hshift z _ (hKs hz)
      have hle : 1 ≤ (z + (0 + R m, 0)).1 := by
        simp only [Prod.fst_add, zero_add]
        linarith [(abs_le.1 hzK).1]
      have hpre := hpre_v m _ hz' hle
      have hback : z + (0 + R m, 0) - (R m, 0) = z := by
        ext <;> simp
      rw [hback] at hpre
      rw [dist_comm, ← hpre]
      exact lt_of_le_of_lt (hdist m _ hz') hηm
  · simp only [henergy]
    exact tendsto_const_nhds

end JainFirst.Unconditional.Gluing
