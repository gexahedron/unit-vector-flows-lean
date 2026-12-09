module

public import JainFirst.EmbeddedStripAreaBound
public import JainFirst.HomogeneousStripConcentration
import all JainFirst.StripBubbleAccounting
import all JainFirst.StripCompactnessRescaling
import TauCeti.MeasureTheory.Integral.EnergyConcentration

/-!
# Native compact-window domination and derivatives at concentration points

The zero-Hamiltonian density is the original area in the straightened gauge.
A uniform compact target bound controls it by the actual embedded gradient.
It follows that every positive local concentration mass produces actual
Hofer blow-up centers along a further subsequence.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- Actual native area on the closed source is dominated by the squared norm
of the embedded within derivative. This is for the genuine zero-Hamiltonian
family, so the time-dependent structure is unrestricted. -/
theorem exists_nativeComplexDensity_le_gradient_sq
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hH : ∀ t x, D.hamiltonian (t, x) = 0) :
    ∃ C > 0, ∀ (u : Floer.Strip D input output) (z : ℂ),
      u.complexDensity z ≤ C * ‖fderivWithin ℝ (e ∘ u.complexMap) complexStrip z‖ ^ 2 := by
  obtain ⟨C, hC, hω⟩ := exists_abs_eval₂_le_ambient_tangent_product form he he'
  refine ⟨C, hC, fun u z ↦ ?_⟩
  by_cases hz : z.im ∈ Ioo (0 : ℝ) 1
  · let U := {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1}
    have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
    have hnd : complexStrip ∈ 𝓝 z := mem_of_superset (hU.mem_nhds hz)
      (fun _ ha ↦ Ioo_subset_Icc_self ha)
    have hu := ((u.complexMap_smoothOn (Ω := U) Subset.rfl).contMDiffAt
      (hU.mem_nhds hz)).mdifferentiableAt (by simp)
    have hchain (a : ℂ) : mvfderiv I e (u.complexMap z)
        (mfderiv 𝓘(ℝ, ℂ) I u.complexMap z a) =
        fderivWithin ℝ (e ∘ u.complexMap) complexStrip z a := by
      rw [fderivWithin_of_mem_nhds hnd, ← mvfderiv_eq_fderiv_apply,
        mvfderiv_comp_apply z (he'.contMDiff.mdifferentiable (by simp) _) hu]
    have ha := hω (u.complexMap z) (mfderiv 𝓘(ℝ, ℂ) I u.complexMap z (1 : ℂ))
      (mfderiv 𝓘(ℝ, ℂ) I u.complexMap z Complex.I)
    rw [hchain 1, hchain Complex.I] at ha
    rw [← u.complexMap_areaDensity hH hz, boundaryAreaDensity, mfderivWithin_univ]
    refine (le_abs_self _).trans (ha.trans ?_)
    let L := fderivWithin ℝ (e ∘ u.complexMap) complexStrip z
    have h₁ : ‖L 1‖ ≤ ‖L‖ := by simpa only [norm_one, mul_one] using L.le_opNorm (1 : ℂ)
    have h₂ : ‖L Complex.I‖ ≤ ‖L‖ := by simpa only [Complex.norm_I, mul_one] using L.le_opNorm Complex.I
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (norm_nonneg _) (norm_nonneg _)) hC.le
  · have hpre : z ∉ Complex.equivRealProdCLM ⁻¹' Floer.openStrip := hz
    rw [Floer.Strip.complexDensity, indicator_of_notMem hpre]
    positivity

/-- At every genuine concentration point there are actual centers with
embedded derivative tending to infinity. The extracted centers stay in the
original closed strip, including at an edge. -/
theorem exists_native_blowup_centers_of_concentrated_mass
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hH : ∀ t x, D.hamiltonian (t, x) = 0) (u : ℕ → Floer.Strip D input output)
    {δ : ℝ} (hδ : 0 < δ) {z₀ : ℂ}
    (hmass : ∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ z in ball z₀ r ∩ complexStrip, (u n).complexDensity z) :
    ∃ (σ : ℕ → ℕ) (z : ℕ → ℂ), StrictMono σ ∧ (∀ n, z n ∈ complexStrip) ∧
      Tendsto z atTop (𝓝 z₀) ∧ Tendsto (fun n ↦
        ‖fderivWithin ℝ (e ∘ (u (σ n)).complexMap) complexStrip (z n)‖) atTop atTop := by
  obtain ⟨C, hC, hbound⟩ := exists_nativeComplexDensity_le_gradient_sq he he' hH
    (input := input) (output := output)
  obtain ⟨σ, hσ, z, hz, hlim, hblow⟩ :=
    exists_strictMono_tendsto_atTop_of_forall_eventually_le_setIntegral_ball
      (g := fun n z ↦ ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖)
      hδ (measure_singleton z₀) ⟨1, one_pos, (measure_ball_lt_top).ne⟩
      (fun B ↦ ⟨C * (max B 0) ^ 2, fun n z _ hz ↦ (hbound (u n) z).trans
        (mul_le_mul_of_nonneg_left (by gcongr; exact hz.trans (le_max_left _ _)) hC.le)⟩)
      hmass
  exact ⟨σ, z, hσ, hz, hlim, hblow⟩

end JainFirst.StripCompactness
