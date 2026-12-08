module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantWindowsGlobalBound
import all JainFirst.Unconditional.ContinuationBubbles.RescalingNormalization
import all JainFirst.StripCompactnessRescaling

/-! The actual embedded physical graph has a fixed linear target
readback. Consequently a global original Hamiltonian estimate supplies
the descendant normalization even on escaping physical source windows;
one never requires the unbounded horizontal graph coordinate to lie in
a compact target set. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {X H M V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "L" => Complex.equivRealProdCLM
local notation "S" => StripCompactness.complexStrip

omit [FiniteDimensional ℝ X] [I.Boundaryless] [FiniteDimensional ℝ V] in
/-- Literal physical graph with its two physical real source coordinates
and the chosen actual target embedding. -/
def originalEmbeddedBubbleGraph (e : M → V)
    (u : ContinuationStrip D lower upper input output) (z : ℂ) : (ℝ × ℝ) × V :=
  (L z,e (stripMap u.map (L z)))

omit [FiniteDimensional ℝ X] [I.Boundaryless] [FiniteDimensional ℝ V] in
theorem originalEmbeddedBubbleGraph_smooth
    {e : M → V} (he : ContMDiff I 𝓘(ℝ,V) ∞ e)
    (u : ContinuationStrip D lower upper input output) :
    ContDiffOn ℝ ∞ (originalEmbeddedBubbleGraph e u) S := by
  have ht := contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn u.smooth)
  have hL : ContDiffOn ℝ ∞ L S := Complex.equivRealProdCLM.contDiff.contDiffOn
  exact hL.prodMk (ht.comp hL fun _ hz ↦ hz)

/-- Actual global physical graph density cap at arbitrary exact
autonomous collars. This includes finite-neck and escaping windows on
both sides while never replacing the continuation equation by the
autonomous one on its middle. -/
theorem exists_original_physical_graph_density_bound_on_exact_tails
    (hf : form.IsNondegenerate) (u : ℕ → ContinuationStrip D lower upper input output)
    {e : M → V} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ,V) ∞ e)
    {K : Set M} (hK : IsCompact K)
    (hK' : ∀ n, MapsTo (stripMap (u n).map) closedStrip K)
    {a b : ℝ} (hab : a ≤ b) {Pminus Pplus : StripData form}
    (hNeg : D.ExactOnStripData Pminus (Iic a)) (hPos : D.ExactOnStripData Pplus (Ici b)) :
    ∃ C ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ n z,
      let G := ‖fderivWithin ℝ (originalEmbeddedBubbleGraph e (u n)) S z‖
      continuationBubbleComplexDensity (u n) z ≤ C * (G * (G+B)) := by
  obtain ⟨C,hC,B,hB,hCap⟩ :=
    exists_confined_original_density_le_gradient_of_autonomous_tails hf he he' hK hab hNeg hPos
      (lower := lower) (upper := upper) (input := input) (output := output)
  let P := ContinuousLinearMap.snd ℝ (ℝ × ℝ) V
  let T := ‖P‖ * ‖(Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ)‖
  let Z := T+1
  have hT : 0 ≤ T := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith
  refine ⟨C*Z^2,mul_nonneg hC.le (sq_nonneg _),B,hB,?_⟩
  intro n z
  let G := ‖fderivWithin ℝ (originalEmbeddedBubbleGraph e (u n)) S z‖
  by_cases hO : z ∈ L ⁻¹' openStrip
  · have hS : z ∈ S := Ioo_subset_Icc_self hO
    let q := ‖fderivWithin ℝ (e ∘ stripMap (u n).map) closedStrip (L z)‖
    have h₁ : q ≤ ‖fderivWithin ℝ ((e ∘ stripMap (u n).map) ∘ L) S z‖ *
        ‖(Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ)‖ :=
      native_derivative_le_of_complex_readback (fun _ _ ↦ rfl) hS
    have hd := (originalEmbeddedBubbleGraph_smooth he'.contMDiff (u n)).differentiableOn (by simp) z hS
    have heq : fderivWithin ℝ ((e ∘ stripMap (u n).map) ∘ L) S z =
        P.comp (fderivWithin ℝ (originalEmbeddedBubbleGraph e (u n)) S z) :=
      fderivWithin.snd (Extraction.uniqueDiffOn_complexStrip z hS) hd
    have h₃ : q ≤ Z*G := by
      rw [heq] at h₁
      exact (h₁.trans (mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans (by
          change (‖P‖ * G) * ‖(Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ)‖ ≤ Z * G
          calc
            _ = T*G := by dsimp [T]; ring
            _ ≤ Z*G := mul_le_mul_of_nonneg_right (by dsimp [Z]; linarith) (norm_nonneg _))
    have h₄ : q+B ≤ Z*(G+B) := by
      calc
        q+B ≤ Z*G + 1*B := by simpa only [one_mul] using add_le_add_left h₃ B
        _ ≤ Z*G + Z*B := add_le_add_right (mul_le_mul_of_nonneg_right hZ hB) _
        _ = _ := by ring
    simp only [continuationBubbleComplexDensity,indicator_of_mem hO,Function.comp_apply]
    calc
      _ ≤ C * (q * (q+B)) := hCap (u n) (L z) hO (hK' n (Ioo_subset_Icc_self hO))
      _ ≤ C * ((Z*G) * (Z*(G+B))) := mul_le_mul_of_nonneg_left
        (mul_le_mul h₃ h₄ (add_nonneg (norm_nonneg _) hB)
          (mul_nonneg (zero_le_one.trans hZ) (norm_nonneg _))) hC.le
      _ = _ := by ring
  · simp only [continuationBubbleComplexDensity,indicator_of_notMem hO]
    exact mul_nonneg (mul_nonneg hC.le (sq_nonneg _))
      (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) hB))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.originalEmbeddedBubbleGraph_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.originalEmbeddedBubbleGraph_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_original_physical_graph_density_bound_on_exact_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_original_physical_graph_density_bound_on_exact_tails
