module

public import JainFirst.Native.BlockC2Equation
public import JainFirst.StableExtraction2Area
public import JainFirst.StripBubble3Tangent
import all JainFirst.Native.BlockC2Higher
import all JainFirst.Native.BlockC2Bubbles
import all JainFirst.Native.BlockC2Geometry
import all JainFirst.StripBubble2Native
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!+# Finite area of the actual block concentration limit

The canonical first jets give intrinsic tangent convergence. The actual native
area densities therefore converge pointwise on the punctured interior. Fatou's
lemma bounds the entire limiting area by the original uniform native energy
bound. Integrability of the limit is a conclusion, not an extraction premise.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.StripCompactness JainFirst.TiltedTorus
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem block_limit_area_bound {t : ℝ} {input output : Chord t}
    (u : ℕ → NativeInterface.Strip input output) (Z : Finset ℂ)
    (v : ℂ → (Fin 3 → UnitSphere))
    (hv : ContinuousOn v (complexStrip \ ↑Z))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop
      (complexStrip \ ↑Z))
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z →
      ∃ C, ∀ n, ∀ z ∈ K,
        ‖fderivWithin ℝ (blockAmbient ∘ (u n).complexMap) complexStrip z‖ ≤ C)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    IntegrableOn (boundaryAreaDensity (sphereProductForm (Fin 3)) v univ)
      ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z) ∧
    (∫ z in {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z,
      boundaryAreaDensity (sphereProductForm (Fin 3)) v univ z) ≤ A := by
  let Ω := {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ (Z : Set ℂ)
  let g := boundaryAreaDensity (sphereProductForm (Fin 3)) v univ
  have hΩ : IsOpen Ω :=
    (isOpen_Ioo.preimage continuous_im).inter Z.finite_toSet.isClosed.isOpen_compl
  have hsmooth := block_interior_smooth u Z v hv hval hgrad
  have hI := block_higher_interior u Z v hv hval hgrad
  have hlim (z : ℂ) (hz : z ∈ Ω) :
      Tendsto (fun n ↦ (u n).complexDensity z) atTop (𝓝 (g z)) := by
    have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) vertexModel v z :=
      (hsmooth.contMDiffAt (hΩ.mem_nhds hz)).mdifferentiableAt (by simp)
    have humd (n : ℕ) : MDifferentiableAt 𝓘(ℝ, ℂ) vertexModel (u n).complexMap z :=
      ((u n).complexMap_smoothOn (Ω := Ω) (fun _ h ↦ h.1)).contMDiffAt
        (hΩ.mem_nhds hz) |>.mdifferentiableAt (by simp)
    let p := v z
    let χ := extChartAt vertexModel p
    have hp : v z ∈ χ.source := mem_extChartAt_source p
    have hj := (hI p {z} isCompact_singleton (by
      intro w hw
      rcases hw with rfl
      exact ⟨hz, hp⟩) 1).tendsto_at (mem_singleton z)
    let L := continuousMultilinearCurryFin1 ℝ ℂ (Fin 3 → EuclideanSpace ℝ (Fin 2))
    have hL (f : ℂ → (Fin 3 → EuclideanSpace ℝ (Fin 2))) :
        L (iteratedFDeriv ℝ 1 f z) = fderiv ℝ f z := by
      ext a
      simp [L]
    have hd : Tendsto (fun n ↦ fderiv ℝ (χ ∘ (u n).complexMap) z) atTop
        (𝓝 (fderiv ℝ (χ ∘ v) z)) := by
      simpa only [Function.comp_def, hL] using L.continuous.tendsto _ |>.comp hj
    have hvalue := hval.tendsto_at (show z ∈ complexStrip \ (Z : Set ℂ) from
      ⟨Ioo_subset_Icc_self hz.1, hz.2⟩)
    have hC1 (a : ℂ) := tendsto_tangent_of_chart_derivatives
      (Eventually.of_forall humd) hmd hvalue hd a
    have h := ((sphereProductForm (Fin 3)).isSmoothForm.of_le (by simp)).tendsto_apply
      hvalue (v := fun n ↦
        ![mfderiv 𝓘(ℝ, ℂ) vertexModel (u n).complexMap z (1 : ℂ),
          mfderiv 𝓘(ℝ, ℂ) vertexModel (u n).complexMap z I])
      (v₀ := ![mfderiv 𝓘(ℝ, ℂ) vertexModel v z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) vertexModel v z I])
      (fun j ↦ by fin_cases j <;> exact hC1 _)
    have ha : Tendsto (fun n ↦ boundaryAreaDensity (sphereProductForm (Fin 3))
        (u n).complexMap univ z) atTop (𝓝 (g z)) := by
      simpa only [g, boundaryAreaDensity, mfderivWithin_univ,
        SmoothBundleForm.eval₂_apply] using h
    exact ha.congr (fun n ↦ (u n).complexMap_areaDensity stripData_hamiltonian hz.1)
  have hnonneg : ∀ z ∈ Ω, 0 ≤ g z :=
    fun z hz ↦ ge_of_tendsto (hlim z hz)
      (Eventually.of_forall fun n ↦ (u n).complexDensity_nonneg z)
  have hcont : ContinuousOn g Ω :=
    (StableExtraction.continuousOn_boundaryAreaDensity (sphereProductForm (Fin 3))
      hΩ.uniqueDiffOn (hsmooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))).congr fun z hz ↦ by
        simp only [g, boundaryAreaDensity,
          mfderivWithin_of_mem_nhds (hΩ.mem_nhds hz), mfderivWithin_univ]
  let f (n : ℕ) (z : ℂ) := ENNReal.ofReal ((u n).complexDensity z)
  have hmeas (n : ℕ) : AEMeasurable (f n) (volume.restrict Ω) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((u n).integrable_complexDensity.aemeasurable.mono_measure Measure.restrict_le_self)
  have hbound (n : ℕ) : (∫⁻ z in Ω, f n z) ≤ ENNReal.ofReal A := by
    calc
      _ ≤ ∫⁻ z, f n z := by
        simpa only [setLIntegral_univ] using
          (lintegral_mono_set (f := f n) (subset_univ Ω))
      _ = ENNReal.ofReal (u n).energy := by
        rw [← ofReal_integral_eq_lintegral_ofReal (u n).integrable_complexDensity
          (Eventually.of_forall (u n).complexDensity_nonneg), (u n).integral_complexDensity]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hA n)
  have hfatou : (∫⁻ z in Ω, ENNReal.ofReal (g z)) ≤ ENNReal.ofReal A := by
    calc
      _ = ∫⁻ z in Ω, liminf (fun n ↦ f n z) atTop := lintegral_congr_ae
        (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz ↦
          (ENNReal.tendsto_ofReal (hlim z hz)).liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ z in Ω, f n z) atTop := lintegral_liminf_le' hmeas
      _ ≤ _ := liminf_le_of_le (isBoundedUnder_of ⟨0, fun _ ↦ bot_le⟩) fun b hb ↦ by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (hbound n)
  have hn : 0 ≤ᵐ[volume.restrict Ω] g :=
    ae_restrict_of_forall_mem hΩ.measurableSet hnonneg
  have hi : IntegrableOn g Ω :=
    (lintegral_ofReal_ne_top_iff_integrable
      (hcont.aestronglyMeasurable hΩ.measurableSet) hn).1
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfatou)
  refine ⟨hi, ?_⟩
  have hA0 : 0 ≤ A := ((u 0).energy_nonneg).trans (hA 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff hA0).1 hfatou

/-- A bounded sequence has an actual smooth finite-area solution on the punctured
interior, with native locally uniform convergence and both Lagrangian labels. -/
theorem exists_block_finiteArea_concentration_subseq (t : ℝ)
    {input output : Chord t} (u : ℕ → NativeInterface.Strip input output)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → (Fin 3 → UnitSphere)),
      StrictMono σ ∧ ↑Z ⊆ complexStrip ∧
      ContinuousOn v (complexStrip \ ↑Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) v atTop
        (complexStrip \ ↑Z) ∧
      (∀ z ∈ complexStrip \ ↑Z, z.im = 0 → v z ∈ vertexTorus t) ∧
      (∀ z ∈ complexStrip \ ↑Z, z.im = 1 → v z ∈ trine) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) vertexModel ∞ v
        ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z) ∧
      (∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z,
        mfderiv 𝓘(ℝ, ℂ) vertexModel v z I = potentialProductStructure (Fin 3) (v z)
          (mfderiv 𝓘(ℝ, ℂ) vertexModel v z (1 : ℂ))) ∧
      IntegrableOn (boundaryAreaDensity (sphereProductForm (Fin 3)) v univ)
        ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z) ∧
      (∫ z in {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z,
        boundaryAreaDensity (sphereProductForm (Fin 3)) v univ z) ≤ A := by
  obtain ⟨_, _, hsub⟩ := exists_block_solution_concentration_subseq t
  obtain ⟨σ, Z, v, hσ, hZS, _, _, hv, hval, hl, hu, hs, hCR, hgrad⟩ := hsub u hA
  obtain ⟨hi, hb⟩ := block_limit_area_bound (fun n ↦ u (σ n)) Z v hv hval hgrad
    (fun n ↦ hA (σ n))
  exact ⟨σ, Z, v, hσ, hZS, hv, hval, hl, hu, hs, hCR, hi, hb⟩

end JainFirst.Native.Slice.Block
