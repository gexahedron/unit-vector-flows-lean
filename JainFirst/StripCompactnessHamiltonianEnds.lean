module

public import JainFirst.StripCompactnessHamiltonianArea
public import JainFirst.StripCompactnessMonotonePeriods
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessMonotonePeriods
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Hamiltonian end correction on exhausting strip rectangles

The native compactification gives the limiting Hamiltonian integrals at both
chords, including when the time cuts approach the boundary simultaneously.
Consequently the improper symplectic area exists and equals geometric energy
minus the incoming Hamiltonian integral plus the outgoing Hamiltonian integral.
Identifying this area with the labelled class still requires geometric caps.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Floer

private theorem length_ratio_tendsto_one :
    Tendsto (fun s : ℝ ↦ s / Real.sqrt (1 + s ^ 2)) atTop (𝓝 1) := by
  have hden : Tendsto (fun s : ℝ ↦ 1 + s ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hinv : Tendsto (fun s : ℝ ↦ 1 / (1 + s ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hroot : Tendsto (fun s : ℝ ↦ Real.sqrt (1 - 1 / (1 + s ^ 2)))
      atTop (𝓝 1) := by
    simpa using (hinv.const_sub (1 : ℝ)).sqrt
  apply hroot.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hdenne : 1 + s ^ 2 ≠ 0 := ne_of_gt (by positivity)
  rw [show 1 - 1 / (1 + s ^ 2) = s ^ 2 / (1 + s ^ 2) by
    field_simp [hdenne]
    ring, Real.sqrt_div (sq_nonneg s), Real.sqrt_sq_eq_abs, abs_of_pos hs]

/-- The native compactifying length parameter tends to the input edge. -/
theorem stripParameter_tendsto_atTop : Tendsto stripParameter atTop (𝓝 chordFinish) := by
  apply tendsto_subtype_rng.2
  change Tendsto (fun s : ℝ ↦ (1 + s / Real.sqrt (1 + s ^ 2)) / 2) atTop (𝓝 1)
  simpa using (length_ratio_tendsto_one.const_add 1).div_const 2

/-- The native compactifying length parameter tends to the output edge. -/
theorem stripParameter_tendsto_atBot : Tendsto stripParameter atBot (𝓝 chordStart) := by
  have hr := (tendsto_subtype_rng.1 stripParameter_tendsto_atTop).comp
    tendsto_neg_atBot_atTop
  have h : Tendsto (fun s : ℝ ↦ 1 - (stripParameter (-s) : ℝ)) atBot (𝓝 0) := by
    simpa using hr.const_sub (1 : ℝ)
  apply tendsto_subtype_rng.2
  exact h.congr fun s ↦ by
    dsimp only [stripParameter]
    rw [neg_sq]
    ring

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

private theorem continuous_cut_hamiltonianIntegral (u : Strip D input output) :
    Continuous (fun p : ChordInterval × (ℝ × ℝ) ↦
      ∫ t in p.2.1..p.2.2, D.hamiltonian (t, u.map (p.1, chordParameter t))) := by
  let F (s : ChordInterval) (t : ℝ) := D.hamiltonian (t, u.map (s, chordParameter t))
  have hf : Continuous F.uncurry := D.hamiltonian.contMDiff.continuous.comp
    (continuous_snd.prodMk (u.map.continuous.comp
      (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))))
  have hprim := intervalIntegral.continuous_parametric_primitive_of_continuous
    (a₀ := 0) hf (μ := (volume : Measure ℝ))
  have hb : Continuous (fun p : ChordInterval × (ℝ × ℝ) ↦
      ∫ t in (0 : ℝ)..p.2.2, F p.1 t) := hprim.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have ha : Continuous (fun p : ChordInterval × (ℝ × ℝ) ↦
      ∫ t in (0 : ℝ)..p.2.1, F p.1 t) := hprim.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  refine (hb.sub ha).congr fun p ↦ ?_
  have hc : Continuous (F p.1) := hf.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_interval_sub_left
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)

/-- The Hamiltonian integral at the positive length cut tends to the incoming
chord integral, even when the time endpoints vary towards zero and one. -/
theorem Strip.tendsto_hamiltonian_integral_atInput (u : Strip D input output)
    {b c d : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∫ t in c n..d n, D.hamiltonian (t, stripMap u.map (b n, t)))
      atTop (𝓝 input.hamiltonianIntegral) := by
  have h := ((continuous_cut_hamiltonianIntegral u).tendsto (chordFinish, (0, 1))).comp
    ((stripParameter_tendsto_atTop.comp hb).prodMk_nhds (hc.prodMk_nhds hd))
  simpa only [Function.comp_def, stripMap, u.atInput, HamiltonianChord.hamiltonianIntegral,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] using h

/-- The Hamiltonian integral at the negative length cut tends to the outgoing
chord integral, with simultaneous time-boundary exhaustion. -/
theorem Strip.tendsto_hamiltonian_integral_atOutput (u : Strip D input output)
    {a c d : ℕ → ℝ} (ha : Tendsto a atTop atBot)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∫ t in c n..d n, D.hamiltonian (t, stripMap u.map (a n, t)))
      atTop (𝓝 output.hamiltonianIntegral) := by
  have h := ((continuous_cut_hamiltonianIntegral u).tendsto (chordStart, (0, 1))).comp
    ((stripParameter_tendsto_atBot.comp ha).prodMk_nhds (hc.prodMk_nhds hd))
  simpa only [Function.comp_def, stripMap, u.atOutput, HamiltonianChord.hamiltonianIntegral,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] using h

variable [FiniteDimensional ℝ E]

/-- The improper symplectic area of an actual Hamiltonian strip is its geometric
energy minus the input Hamiltonian integral plus the output Hamiltonian integral.
This proves the analytic end normalization without identifying a topological class. -/
theorem Strip.tendsto_symplecticArea_rectangles (hω : form.IsNondegenerate)
    (u : Strip D input output) {a b c d : ℕ → ℝ}
    (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1))
    (hab : ∀ n, a n ≤ b n) (hcpos : ∀ n, 0 < c n)
    (hcd : ∀ n, c n ≤ d n) (hdlt : ∀ n, d n < 1) :
    Tendsto (fun n ↦ ∫ z in Icc (a n, c n) (b n, d n),
      stripSymplecticAreaDensity form (stripMap u.map) z) atTop
        (𝓝 (u.energy - input.hamiltonianIntegral + output.hamiltonianIntegral)) := by
  have hE := u.tendsto_integral_density_rectangles ha hb hc hd hcpos hdlt
  have hp := u.tendsto_hamiltonian_integral_atInput hb hc hd
  have hm := u.tendsto_hamiltonian_integral_atOutput ha hc hd
  have hlim := hE.sub (hp.sub hm)
  have heq (n : ℕ) := u.integral_density_eq_area_add_hamiltonian_boundary hω
    (hab n) (hcpos n) (hcd n) (hdlt n)
  convert hlim using 1
  · funext n
    linarith [heq n]
  · congr 1
    ring

end JainFirst.Floer
