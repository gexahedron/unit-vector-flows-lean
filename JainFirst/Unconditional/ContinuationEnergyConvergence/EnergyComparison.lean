module

public import JainFirst.Unconditional.ContinuationEnergyConvergence.CoefficientCompact
public import JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison

/-!
# Energy comparison for the literal corrected and preglued maps

This file applies the uniform coefficient controls to the genuine
continuation tame density.  All derivatives are taken at the original
source points.  Neither a class identity nor energy conservation is an
input; the conclusion follows from physical displacement and the actual
square-integrable longitudinal derivative error.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} (D : ContinuationData form)
  (i : M → W) (normalize : W → M)
  {O : Set W} (hO : IsOpen O) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i)
  (hNormalize : ContMDiffOn 𝓘(ℝ, W) I ∞ normalize O)
  (hImage : range i ⊆ O) (hLeft : LeftInverse normalize i)
  {Pminus Pplus : StripData form}
  (hNeg : D.ExactOnStripData Pminus (Iic 0))
  (hPos : D.ExactOnStripData Pplus (Ici 1))

include normalize hO hi hNormalize hImage hLeft hNeg hPos in
/-- The literal tame energies of corrected maps and their original
preglues differ by a quantity tending to zero.  The compact carrier is
shared, the reference square-integral bound is uniform, and the original
longitudinal derivatives converge in the squared-integral norm. -/
theorem tendsto_tameDensity_integral_difference
    {ι : Type*} {p : Filter ι} (v w : ι → C(Square, M))
    (hvSmooth : ∀ᶠ n in p, ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (v n)) closedStrip)
    (hwSmooth : ∀ᶠ n in p, ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (w n)) closedStrip)
    (hvLp : ∀ᶠ n in p, MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap (v n)) z (1, 0)) 2
      (volume.restrict openStrip))
    (hwLp : ∀ᶠ n in p, MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap (w n)) z (1, 0)) 2
      (volume.restrict openStrip))
    (hcompact : ∃ K : Set M, IsCompact K ∧
      ∀ᶠ n in p, range (v n) ⊆ K ∧ range (w n) ⊆ K)
    (hdisplacement : ∀ ε > 0, ∀ᶠ n in p, ∀ z ∈ closedStrip,
      ‖i (stripMap (v n) z) - i (stripMap (w n) z)‖ < ε)
    (hbase : ∃ S ≥ 0, ∀ᶠ n in p,
      (∫ z in openStrip, ‖fderiv ℝ (i ∘ stripMap (w n)) z (1, 0)‖ ^ 2) ≤ S)
    (hdiff : Tendsto (fun n ↦ ∫ z in openStrip,
      ‖fderiv ℝ (i ∘ stripMap (v n)) z (1, 0) -
        fderiv ℝ (i ∘ stripMap (w n)) z (1, 0)‖ ^ 2) p (𝓝 0)) :
    Tendsto (fun n ↦ (∫ z in openStrip, tameDensity D (v n) z) -
      (∫ z in openStrip, tameDensity D (w n) z)) p (𝓝 0) := by
  obtain ⟨K, hK, hKmaps⟩ := hcompact
  obtain ⟨L, hL, hbound, hmodulus⟩ :=
    exists_ambientTameBilinear_controls D i normalize hNeg hPos hO hi hNormalize hImage hK
  let B (n : ι) (z : Point) := ambientTameBilinear D i normalize (z, i (stripMap (v n) z))
  let C (n : ι) (z : Point) := ambientTameBilinear D i normalize (z, i (stripMap (w n) z))
  let V (n : ι) (z : Point) := fderiv ℝ (i ∘ stripMap (v n)) z (1, 0)
  let U (n : ι) (z : Point) := fderiv ℝ (i ∘ stripMap (w n)) z (1, 0)
  have hB : ∀ᶠ n in p, AEStronglyMeasurable (B n) (volume.restrict openStrip) :=
    Eventually.of_forall fun n ↦
      aestronglyMeasurable_ambientTameBilinear D i normalize hO hi hNormalize hImage (v n)
  have hC : ∀ᶠ n in p, AEStronglyMeasurable (C n) (volume.restrict openStrip) :=
    Eventually.of_forall fun n ↦
      aestronglyMeasurable_ambientTameBilinear D i normalize hO hi hNormalize hImage (w n)
  have hBbound : ∃ L ≥ 0, ∀ᶠ n in p, ∀ᵐ z ∂volume.restrict openStrip, ‖B n z‖ ≤ L := by
    refine ⟨L, hL, ?_⟩
    filter_upwards [hKmaps] with n hn
    filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    exact hbound z (Ioo_subset_Icc_self hz) _ (hn.1 (mem_range_self _))
  have hBC : ∀ ε > 0, ∀ᶠ n in p,
      ∀ᵐ z ∂volume.restrict openStrip, ‖B n z - C n z‖ ≤ ε := by
    intro ε hε
    obtain ⟨d, hd, hmod⟩ := hmodulus ε hε
    filter_upwards [hKmaps, hdisplacement d hd] with n hn hnd
    filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    exact hmod z (Ioo_subset_Icc_self hz) _ (hn.1 (mem_range_self _)) _
      (hn.2 (mem_range_self _)) (hnd z (Ioo_subset_Icc_self hz))
  have ht := tendsto_integral_quadratic_difference B C V U hB hC hvLp hwLp hBbound hBC hbase hdiff
  have heq : ∀ᶠ n in p,
      ((∫ z in openStrip, tameDensity D (v n) z) -
        (∫ z in openStrip, tameDensity D (w n) z)) =
      ((∫ z in openStrip, B n z (V n z) (V n z)) -
        (∫ z in openStrip, C n z (U n z) (U n z))) := by
    filter_upwards [hvSmooth, hwSmooth] with n hnv hnw
    have hquad (q : C(Square, M))
        (hq : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap q) closedStrip) :
        (∫ z in openStrip, tameDensity D q z) =
          ∫ z in openStrip, ambientTameBilinear D i normalize (z, i (stripMap q z))
            (fderiv ℝ (i ∘ stripMap q) z (1, 0))
            (fderiv ℝ (i ∘ stripMap q) z (1, 0)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
      apply tameDensity_eq_ambient D i normalize hO hi hNormalize hImage hLeft q z
      exact ((hq.mono (fun _ hw ↦ Ioo_subset_Icc_self hw)).contMDiffAt
        ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)).mdifferentiableAt (by simp)
    rw [hquad (v n) hnv, hquad (w n) hnw]
  exact ht.congr' (Filter.EventuallyEq.symm heq)

end JainFirst.Unconditional.ContinuationEnergyConvergence
