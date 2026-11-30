module

public import JainFirst.StripBubbleAccounting
public import JainFirst.StripBubbleIteration
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Residual source energy and bubble footprints

Residual states are sequences of source subsets. Their energy is the lower limit
of the actual native energy on those subsets. Removing a measurable footprint
whose energy converges pays for a bubble, without assuming convergence of total
strip energies. Nonnegativity and the extraction step inequality are proved
from integration, rather than supplied to the iteration theorem.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- The energy still present in a sequence of source regions. -/
def residualEnergy (u : ℕ → Floer.Strip D input output) (S : ℕ → Set ℂ) : ℝ :=
  liminf (fun n ↦ ∫ z in S n, (u n).complexDensity z) atTop

private theorem footprint_energy_nonneg (u : Floer.Strip D input output) (S : Set ℂ) :
    0 ≤ ∫ z in S, u.complexDensity z :=
  setIntegral_nonneg_of_ae (Eventually.of_forall u.complexDensity_nonneg)

/-- Every source region has energy between zero and the entire native strip energy.
The region need not be contained in the strip, since the density is zero outside it. -/
theorem footprint_energy_le (u : Floer.Strip D input output) (S : Set ℂ) :
    (∫ z in S, u.complexDensity z) ≤ u.energy := by
  have h := setIntegral_mono_set (s := S) (t := univ)
    u.integrable_complexDensity.integrableOn
    (Eventually.of_forall u.complexDensity_nonneg)
    (Eventually.of_forall (subset_univ S))
  simpa only [setIntegral_univ, u.integral_complexDensity] using h

/-- Residual energy is nonnegative for a uniformly bounded native strip sequence. -/
theorem residualEnergy_nonneg (u : ℕ → Floer.Strip D input output)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) (S : ℕ → Set ℂ) :
    0 ≤ residualEnergy u S := by
  have hbound : IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ ∫ z in S n, (u n).complexDensity z) :=
    isBoundedUnder_of ⟨A, fun n ↦ (footprint_energy_le (u n) (S n)).trans (hA n)⟩
  exact le_liminf_of_le hbound.isCoboundedUnder_ge
    (Eventually.of_forall fun n ↦ footprint_energy_nonneg (u n) (S n))

/-- Residual energy is at most the common bound on the native strip energies. -/
theorem residualEnergy_le (u : ℕ → Floer.Strip D input output)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) (S : ℕ → Set ℂ) :
    residualEnergy u S ≤ A := by
  apply liminf_le_of_le
    (show IsBoundedUnder (· ≥ ·) atTop
      (fun n ↦ ∫ z in S n, (u n).complexDensity z) from
      isBoundedUnder_of ⟨0, fun n ↦ footprint_energy_nonneg (u n) (S n)⟩)
  intro b hb
  obtain ⟨n, hn, hnA⟩ := (hb.and (Eventually.of_forall fun n ↦
    (footprint_energy_le (u n) (S n)).trans (hA n))).exists
  exact hn.trans hnA

/-- Removing a source footprint with a limiting energy pays that energy from the
residual budget. Total strip energies and residual energies need not converge. -/
theorem residualEnergy_step (u : ℕ → Floer.Strip D input output)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) {S T : ℕ → Set ℂ}
    (hT : ∀ n, MeasurableSet (T n)) (hTS : ∀ n, T n ⊆ S n) {a : ℝ}
    (hlim : Tendsto (fun n ↦ ∫ z in S n \ T n, (u n).complexDensity z)
      atTop (𝓝 a)) :
    residualEnergy u T + a ≤ residualEnergy u S := by
  let f (n : ℕ) := ∫ z in T n, (u n).complexDensity z
  let g (n : ℕ) := ∫ z in S n \ T n, (u n).complexDensity z
  have hf₀ : IsBoundedUnder (· ≥ ·) atTop f :=
    isBoundedUnder_of ⟨0, fun n ↦ footprint_energy_nonneg (u n) (T n)⟩
  have hfA : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of ⟨A, fun n ↦ (footprint_energy_le (u n) (T n)).trans (hA n)⟩
  have hg₀ : IsBoundedUnder (· ≥ ·) atTop g :=
    isBoundedUnder_of ⟨0, fun n ↦ footprint_energy_nonneg (u n) (S n \ T n)⟩
  have hgA : IsBoundedUnder (· ≤ ·) atTop g :=
    isBoundedUnder_of ⟨A, fun n ↦ (footprint_energy_le (u n) (S n \ T n)).trans (hA n)⟩
  have h := le_liminf_add hf₀ hfA hg₀ hgA.isCoboundedUnder_ge
  have heq : f + g = fun n ↦ ∫ z in S n, (u n).complexDensity z := by
    funext n
    dsimp only [Pi.add_apply, f, g]
    rw [setIntegral_sdiff (hT n) (u n).integrable_complexDensity.integrableOn (hTS n)]
    ring
  rw [heq, hlim.liminf_eq] at h
  exact h

/-- A geometric removal step records nested remaining source regions and convergence
of the energy on the removed footprint to the actual component energy. -/
def FootprintStep (u : ℕ → Floer.Strip D input output)
    {J₀ : SmoothAlmostComplexStructure I M} {L : Fin 2 → Set M}
    (S : ℕ → Set ℂ) (b : BubbleComponent D J₀ L) (T : ℕ → Set ℂ) : Prop :=
  (∀ n, MeasurableSet (T n)) ∧ (∀ n, T n ⊆ S n) ∧
    Tendsto (fun n ↦ ∫ z in S n \ T n, (u n).complexDensity z) atTop (𝓝 b.energy)

/-- A finite footprint extraction has the actual native residual-plus-bubble budget. -/
theorem footprintChain_energy_budget (u : ℕ → Floer.Strip D input output)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    {J₀ : SmoothAlmostComplexStructure I M} {L : Fin 2 → Set M}
    {S T : ℕ → Set ℂ} {bs : List (BubbleComponent D J₀ L)}
    (h : ExtractionChain (FootprintStep u) S bs T) :
    residualEnergy u T + (bs.map BubbleComponent.energy).sum ≤ residualEnergy u S := by
  exact h.energy_budget fun _ _ _ hs ↦ residualEnergy_step u hA hs.1 hs.2.1 hs.2.2

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M]
  {F H' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  {N : Fin 2 → Type} [∀ b, TopologicalSpace (N b)] [∀ b, CompactSpace (N b)]
  [∀ b, ChartedSpace H' (N b)] [∀ b, IsManifold I' ∞ (N b)]
  {j : (b : Fin 2) → N b → M} {hω : form.IsNondegenerate}

/-- Concrete source-region extraction terminates, with a nonnegative residual and
the native energy budget. Nonnegativity and the step inequality are discharged.
This does not identify a terminal source region with absence of concentration. -/
theorem exists_terminal_footprint_extraction
    {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : form.Tames J₀)
    (hL : ∀ b, hω.IsLagrangianEmbedding I' (j b))
    (u : ℕ → Floer.Strip D input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    ∃ δ > 0, ∀ S : ℕ → Set ℂ,
      ∃ (bs : List (BubbleComponent D J₀ (fun b ↦ range (j b)))) (T : ℕ → Set ℂ),
        ExtractionChain (FootprintStep u) S bs T ∧
        (∀ (b : BubbleComponent D J₀ (fun l ↦ range (j l))) U,
          ¬ FootprintStep u T b U) ∧
        0 ≤ residualEnergy u T ∧
        residualEnergy u T + (bs.map BubbleComponent.energy).sum ≤ residualEnergy u S ∧
        bs.length ≤ ⌊residualEnergy u S / δ⌋₊ := by
  obtain ⟨δ, hδ, hgap⟩ := exists_pos_bubble_energy_gap D hJ₀ hL
  refine ⟨δ, hδ, fun S ↦ ?_⟩
  obtain ⟨bs, T, hc, ht, hb, hn⟩ := exists_terminal_extraction_of_energy_gap hδ
    (R := FootprintStep u (J₀ := J₀) (L := fun b ↦ range (j b)))
    (residualEnergy_nonneg u hA) hgap
    (fun _ _ _ hs ↦ residualEnergy_step u hA hs.1 hs.2.1 hs.2.2) S
  exact ⟨bs, T, hc, ht, residualEnergy_nonneg u hA T, hb, hn⟩

end JainFirst.StripCompactness
