module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.TailMass
import all JainFirst.StripBubble2Separation

/-! Mass of the genuine disc cores is read at the same affine insertion
scale as the corresponding native strip. The sign of the physical scale
is allowed to be negative for the upper-boundary oriented insert. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- The true normalized disc mass captured on each exhaustible compact
core transfers to the literal moving physical footprint. This algebraic
part neither assumes global sup convergence nor changes the insertion. -/
theorem boundedDiscCapture_of_affineMass
    (u : ℕ → Strip P input output) (c : ℂ)
    {e : ℕ → ℝ} (he : ∀ n, e n ≠ 0) (he₀ : Tendsto e atTop (𝓝 0))
    {Q : ℝ} (hTotal : Tendsto (fun n ↦ (u n).energy) atTop (𝓝 Q))
    (K : ℕ → Set ℂ) (hK : ∀ k, IsCompact (K k)) (mass : ℕ → ℝ)
    (hExhaust : Tendsto mass atTop (𝓝 Q))
    (hActual : ∀ k, Tendsto (fun n ↦ ∫ z in K k,
      e n ^ 2 * (u n).complexDensity (c + e n • z)) atTop (𝓝 (mass k))) :
    ∀ η > (0 : ℝ), ∃ L : ℕ → Set ℂ, ∀ᶠ n in atTop,
      MeasurableSet (L n) ∧ (∀ z ∈ L n, |z.re| ≤ |c.re| + 1) ∧
        (u n).energy - ∫ z in L n, (u n).complexDensity z < η := by
  intro η hη
  have hLim : Tendsto (fun k ↦ Q - mass k) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds.sub hExhaust :
      Tendsto (fun k ↦ Q - mass k) atTop (𝓝 (Q - Q)))
  obtain ⟨k,hk⟩ := (hLim.eventually_lt_const hη).exists
  obtain ⟨R,hR⟩ := (hK k).isBounded.subset_closedBall (0 : ℂ)
  have heSmall : ∀ᶠ n in atTop, |e n| * R < 1 := by
    have hLim' : Tendsto (fun n ↦ |e n| * R) atTop (𝓝 0) := by
      simpa only [abs_zero,zero_mul] using he₀.abs.mul_const R
    exact hLim'.eventually_lt_const zero_lt_one
  let L (n : ℕ) := affineFootprint c (e n) (K k)
  have hFoot : Tendsto (fun n ↦ ∫ z in L n, (u n).complexDensity z) atTop (𝓝 (mass k)) :=
    (hActual k).congr fun n ↦ (integral_affineFootprint (hK k).measurableSet c (he n)
      (u n).complexDensity).symm
  refine ⟨L,?_⟩
  filter_upwards [heSmall,(hTotal.sub hFoot).eventually_lt_const hk] with n hn hm
  refine ⟨measurableSet_affineFootprint (hK k) c (e n),?_,hm⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := hz
  have hAbs : |(e n • w).re| ≤ |e n| * R := by
    calc
      |(e n • w).re| ≤ ‖e n • w‖ := abs_re_le_norm _
      _ = |e n| * ‖w‖ := by rw [norm_smul,Real.norm_eq_abs]
      _ ≤ |e n| * R := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (hR hw)) (abs_nonneg _)
  rw [Complex.add_re]
  exact (abs_add_le ..).trans (by linarith only [hAbs,hn])

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.boundedDiscCapture_of_affineMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.boundedDiscCapture_of_affineMass
