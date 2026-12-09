module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantWindowsNative
public import JainFirst.Unconditional.ContinuationBubbles.RescalingNormalization
import all JainFirst.Unconditional.ContinuationBubbles.RescalingNormalization
import all JainFirst.StripCompactnessRescaling

/-! At a compact original source window, the original graph's derivative
actually controls the original native density used for descendant
normalization. Smooth readback from a literal graph does not require
a new distribution or a Hamiltonian-free comparison equation. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {X H M V Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "L" => Complex.equivRealProdCLM
local notation "S" => StripCompactness.complexStrip

/-- The true density-to-graph estimate on the retained original compact
window, including either physical edge by zero extension of the density.
For a moving graph the smooth map F is the existing physical readback. -/
theorem exists_native_graph_density_bound_on_compact_window
    (hf : form.IsNondegenerate) (u : ℕ → ContinuationStrip D lower upper input output)
    {i : M → V} (hi : IsEmbedding i) (hi' : IsImmersion I 𝓘(ℝ,V) ∞ i)
    {A : Set (ℝ × ℝ)} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (hK' : ∀ n, MapsTo (stripMap (u n).map) closedStrip K)
    {g : ℕ → ℂ → Y} (hg : ∀ n, ContDiffOn ℝ ∞ (g n) S)
    {F : Y → V} (hF : ContDiff ℝ 1 F)
    (hRead : ∀ n, EqOn (F ∘ g n) ((i ∘ stripMap (u n).map) ∘ L) S)
    {Kg : Set Y} (hKg : IsCompact Kg)
    (hG : ∀ n, MapsTo (g n) (S ∩ L ⁻¹' A) Kg) :
    ∃ C ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ n z, L z ∈ A →
      let G := ‖fderivWithin ℝ (g n) S z‖
      continuationBubbleComplexDensity (u n) z ≤ C * (G * (G+B)) := by
  obtain ⟨C,hC,B,hB,hCap⟩ :=
    exists_confined_continuationDensity_le_embeddedGradient_on_compact hf hi hi' hA hK
      (D := D) (lower := lower) (upper := upper) (input := input) (output := output)
  obtain ⟨C',hC',hDer⟩ := exists_uniform_embedding_readback_derivative hF hKg (V := ℂ)
  let Z := C' * ‖(Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ)‖ + 1
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith [mul_nonneg hC'.le (norm_nonneg (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ))]
  refine ⟨C*Z^2, mul_nonneg hC.le (sq_nonneg _),B,hB,?_⟩
  intro n z hz
  let G := ‖fderivWithin ℝ (g n) S z‖
  by_cases hO : z ∈ L ⁻¹' openStrip
  · have hS : z ∈ S := Ioo_subset_Icc_self hO
    have hKz := hK' n (Ioo_subset_Icc_self hO)
    let q := ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip (L z)‖
    have h1 := native_derivative_le_of_complex_readback (hRead n) hS
    have h2 := hDer (g n) S z (hG n ⟨hS,hz⟩) (Extraction.uniqueDiffOn_complexStrip z hS)
      ((hg n).differentiableOn (by simp) z hS)
    have h3 : q ≤ Z * G := by
      exact (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))).trans (by
        dsimp only [Z,G]
        nlinarith [norm_nonneg (fderivWithin ℝ (g n) S z)])
    have hBu : q+B ≤ Z*(G+B) := by
      calc
        q+B ≤ Z*G + 1*B := by simpa only [one_mul] using add_le_add_left h3 B
        _ ≤ Z*G + Z*B := add_le_add_right (mul_le_mul_of_nonneg_right hZ hB) _
        _ = _ := by ring
    simp only [continuationBubbleComplexDensity,indicator_of_mem hO,Function.comp_apply]
    calc
      _ ≤ C * (q * (q+B)) := hCap (u n) (L z) ⟨hz,hO⟩ hKz
      _ ≤ C * ((Z*G) * (Z*(G+B))) := mul_le_mul_of_nonneg_left
        (mul_le_mul h3 hBu (add_nonneg (norm_nonneg _) hB)
          (mul_nonneg (zero_le_one.trans hZ) (norm_nonneg _))) hC.le
      _ = _ := by ring
  · simp only [continuationBubbleComplexDensity,indicator_of_notMem hO]
    exact mul_nonneg (mul_nonneg hC.le (sq_nonneg _))
      (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) hB))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_graph_density_bound_on_compact_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_graph_density_bound_on_compact_window
