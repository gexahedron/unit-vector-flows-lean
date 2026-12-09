module

public import JainFirst.StripBubbleEnergy
public import JainFirst.StripCompactnessHamiltonianEnergy
public import JainFirst.StableExtraction2Accounting
import all JainFirst.Floer.Strip
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Bubble budgets paid by the native strip energy

The actual geometric strip density is transported to the complex plane and
extended by zero off the open strip. It is nonnegative and integrable on the
whole plane, with integral exactly the native strip energy. Thus compact bubble
footprints, including boundary footprints, can be charged to this same energy.

For finitely many components, eventual disjointness at each exhaustion level
and local energy limits imply the complete component energy inequality. Only a
uniform upper bound on strip energies is needed, not convergence of those
energies or an assumed energy identity for a stable limit.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord D L₀ L₁}

/-- Native geometric strip energy density in complex coordinates, extended by
zero off the open strip. No constant source-area density is added. -/
@[expose]
def Strip.complexDensity (u : Strip D input output) : ℂ → ℝ :=
  (Complex.equivRealProdCLM ⁻¹' openStrip).indicator
    (fun z ↦ stripDensity D u.map (Complex.equivRealProdCLM z))

private theorem measurableSet_complexOpenStrip :
    MeasurableSet (Complex.equivRealProdCLM ⁻¹' openStrip) := by
  exact (isOpen_Ioo.preimage Complex.continuous_im).measurableSet

/-- The zero-extended density is integrable on the entire complex plane. -/
theorem Strip.integrable_complexDensity (u : Strip D input output) :
    Integrable u.complexDensity := by
  apply (integrable_indicator_iff measurableSet_complexOpenStrip).2
  have hmp : MeasurePreserving Complex.equivRealProdCLM :=
    Complex.volume_preserving_equiv_real_prod
  exact (hmp.integrableOn_comp_preimage
    Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding).2 u.finiteEnergy

/-- The complex-coordinate density is pointwise nonnegative, including outside
the strip and on its two boundary lines. -/
theorem Strip.complexDensity_nonneg (u : Strip D input output) (z : ℂ) :
    0 ≤ u.complexDensity z := by
  by_cases hz : Complex.equivRealProdCLM z ∈ openStrip
  · have hpre : z ∈ Complex.equivRealProdCLM ⁻¹' openStrip := hz
    rw [Strip.complexDensity, indicator_of_mem hpre]
    exact u.density_nonneg hz
  · simp only [Strip.complexDensity, mem_preimage, hz, not_false_eq_true,
      indicator_of_notMem, le_refl]

/-- Integrating the zero-extended complex density gives exactly the native
geometric strip energy, for arbitrary time-dependent Hamiltonian data. -/
theorem Strip.integral_complexDensity (u : Strip D input output) :
    (∫ z : ℂ, u.complexDensity z) = u.energy := by
  rw [Strip.complexDensity, integral_indicator measurableSet_complexOpenStrip]
  have hmp : MeasurePreserving Complex.equivRealProdCLM :=
    Complex.volume_preserving_equiv_real_prod
  exact hmp.setIntegral_preimage_emb
    Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding _ _

end JainFirst.Floer

namespace JainFirst.StripCompactness

section Budgets

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- Complete component energy limits on eventually disjoint source footprints
have total energy at most the uniform native strip energy bound. Disjointness
and the index at which it holds may depend on the exhaustion level. -/
theorem sum_component_energies_le_strip_bound {ι : Type*} [Fintype ι]
    (u : ℕ → Floer.Strip D input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    {S : ι → ℕ → ℕ → Set ℂ} {a : ι → ℕ → ℝ} {b : ι → ℝ}
    (hS : ∀ i k, ∀ᶠ n in atTop, MeasurableSet (S i k n))
    (hdisj : ∀ k, ∀ᶠ n in atTop, Pairwise (Disjoint on fun i ↦ S i k n))
    (hlocal : ∀ i k, Tendsto (fun n ↦ ∫ z in S i k n, (u n).complexDensity z)
      atTop (𝓝 (a i k)))
    (hexhaust : ∀ i, Tendsto (a i) atTop (𝓝 (b i))) :
    ∑ i, b i ≤ A := by
  classical
  have hk (k : ℕ) : ∑ i, a i k ≤ A := by
    apply le_of_tendsto (tendsto_finsetSum _ fun i _ ↦ hlocal i k)
    filter_upwards [eventually_all.2 (fun i ↦ hS i k), hdisj k] with n hn hd
    have h := StableExtraction.sum_setIntegral_le_total_of_disjoint
      (D := univ) MeasurableSet.univ (u n).integrable_complexDensity.integrableOn
      (fun z _ ↦ (u n).complexDensity_nonneg z) hn (fun _ ↦ subset_univ _) hd
    exact h.trans (by simpa only [setIntegral_univ, (u n).integral_complexDensity] using hA n)
  exact le_of_tendsto (tendsto_finsetSum _ fun i _ ↦ hexhaust i)
    (Eventually.of_forall hk)

end Budgets

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}
  {F H' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  {N : Fin 2 → Type} [∀ b, TopologicalSpace (N b)] [∀ b, CompactSpace (N b)]
  [∀ b, ChartedSpace H' (N b)] [∀ b, IsManifold I' ∞ (N b)]
  {j : (b : Fin 2) → N b → M} {hω : form.IsNondegenerate}

/-- Actual nonconstant sphere and fixed-structure disc components with disjoint
energy footprints satisfy both the native strip budget and the uniform gap
bound on their number. Local energy convergence and disjointness are explicit
inputs; an energy identity or a finite bubble-tree certificate is not an input. -/
theorem bubble_count_le_of_disjoint_footprints
    {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : form.Tames J₀)
    (hL : ∀ b, hω.IsLagrangianEmbedding I' (j b)) :
    ∃ δ > 0, ∀ {ι : Type} [Fintype ι]
      (u : ℕ → Floer.Strip D input output) (b : ι → BubbleComponent D J₀
        (fun l ↦ range (j l))) {A : ℝ},
      (∀ n, (u n).energy ≤ A) →
      ∀ (S : ι → ℕ → ℕ → Set ℂ) (a : ι → ℕ → ℝ),
      (∀ i k, ∀ᶠ n in atTop, MeasurableSet (S i k n)) →
      (∀ k, ∀ᶠ n in atTop,
        Pairwise (Disjoint on fun i ↦ S i k n)) →
      (∀ i k, Tendsto (fun n ↦ ∫ z in S i k n, (u n).complexDensity z)
        atTop (𝓝 (a i k))) →
      (∀ i, Tendsto (a i) atTop (𝓝 ((b i).energy))) →
      (∑ i, (b i).energy) ≤ A ∧ (Fintype.card ι : ℝ) * δ ≤ A := by
  obtain ⟨δ, hδ, hgap⟩ := exists_pos_bubble_energy_gap D hJ₀ hL
  refine ⟨δ, hδ, ?_⟩
  intro ι _ u b A hA S a hS hdisj hlocal hexhaust
  have hsum := sum_component_energies_le_strip_bound u hA hS hdisj hlocal hexhaust
  refine ⟨hsum, ?_⟩
  exact (StableExtraction.card_mul_gap_le_area Finset.univ
    (fun i _ ↦ hgap (b i)) hsum)

end JainFirst.StripCompactness
