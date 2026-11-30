module

public import JainFirst.Native.BlockC2InteriorFilling
import all JainFirst.Native.BlockC2Geometry
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Finite-energy interior-filled limits of actual block strips

Filling finitely many interior punctures preserves the area integral: the maps
and their actual derivatives agree on the open punctured strip, and its finite
complement is null. All smoothness, equation and integrability premises of the
filling theorem are discharged by actual bounded-energy native extraction.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.StripCompactness JainFirst.TiltedTorus
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Every bounded native sequence has a finite-area limit solving the actual equation
on the entire open strip, after filling every interior concentration point. -/
theorem exists_block_interiorFilled_subseq (t : ℝ)
    {input output : Chord t} (u : ℕ → NativeInterface.Strip input output)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (f : ℂ → (Fin 3 → UnitSphere)),
      StrictMono σ ∧ ↑Z ⊆ complexStrip ∧
      ContMDiffOn 𝓘(ℝ, ℂ) vertexModel ∞ f {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∧
      (∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1},
        mfderiv 𝓘(ℝ, ℂ) vertexModel f z I = potentialProductStructure (Fin 3) (f z)
          (mfderiv 𝓘(ℝ, ℂ) vertexModel f z (1 : ℂ))) ∧
      ContinuousOn f (complexStrip \ ↑Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) f atTop
        (complexStrip \ ↑Z) ∧
      (∀ z ∈ complexStrip \ ↑Z, z.im = 0 → f z ∈ vertexTorus t) ∧
      (∀ z ∈ complexStrip \ ↑Z, z.im = 1 → f z ∈ trine) ∧
      IntegrableOn (boundaryAreaDensity (sphereProductForm (Fin 3)) f univ)
        {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∧
      (∫ z in {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1},
        boundaryAreaDensity (sphereProductForm (Fin 3)) f univ z) ≤ A := by
  obtain ⟨σ, Z, v, hσ, hZS, hv, hval, hl, hu, hs, hCR, hi, hbound⟩ :=
    exists_block_finiteArea_concentration_subseq t u hA
  obtain ⟨f, heq, hfs, hfCR⟩ := exists_block_interior_filling hs hCR hi
  let Ω := {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1}
  let U := Ω \ (Z : Set ℂ)
  have hU : IsOpen U :=
    (isOpen_Ioo.preimage continuous_im).sdiff Z.finite_toSet.isClosed
  have hUS : U ⊆ complexStrip \ (Z : Set ℂ) :=
    fun z hz ↦ ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  have hdensity : EqOn (boundaryAreaDensity (sphereProductForm (Fin 3)) f univ)
      (boundaryAreaDensity (sphereProductForm (Fin 3)) v univ) U := by
    intro z hz
    have he : f =ᶠ[𝓝 z] v :=
      (hU.mem_nhds hz).mono fun w hw ↦ heq (hUS hw)
    have hpoint : f z = v z := he.self_of_nhds
    have hd := he.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := vertexModel)
    simp only [boundaryAreaDensity, mfderivWithin_univ, hd, hpoint]
  have hnull : ∀ᵐ z : ℂ, z ∉ (Z : Set ℂ) := by
    apply (ae_iff).2
    simpa only [not_not, mem_setOf_eq] using Z.finite_toSet.measure_zero volume
  have hμ : volume.restrict U = volume.restrict Ω :=
    Measure.restrict_congr_set (hnull.mono fun z hz ↦ by
      simp only [U, mem_sdiff, hz, not_false_eq_true, and_true])
  have hiF : IntegrableOn (boundaryAreaDensity (sphereProductForm (Fin 3)) f univ) U :=
    hi.congr (ae_restrict_of_forall_mem hU.measurableSet fun z hz ↦ (hdensity hz).symm)
  have harea : (∫ z in Ω, boundaryAreaDensity (sphereProductForm (Fin 3)) f univ z) =
      ∫ z in U, boundaryAreaDensity (sphereProductForm (Fin 3)) v univ z := by
    rw [← hμ]
    exact integral_congr_ae (ae_restrict_of_forall_mem hU.measurableSet
      fun z hz ↦ hdensity hz)
  refine ⟨σ, Z, f, hσ, hZS, hfs, hfCR,
    hv.congr (fun z hz ↦ heq hz), hval.congr_right heq.symm, ?_, ?_, ?_, ?_⟩
  · intro z hz hz₀
    rw [heq hz]
    exact hl z hz hz₀
  · intro z hz hz₁
    rw [heq hz]
    exact hu z hz hz₁
  · simpa only [IntegrableOn, hμ] using hiF
  · rw [harea]
    exact hbound

end JainFirst.Native.Slice.Block
