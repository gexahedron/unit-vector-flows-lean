module

public import JainFirst.Native.BlockCEnergy
public import JainFirst.StripEnergyClassFinal
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessEnergy
import all JainFirst.StripEnergyClass
import all TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import TauCeti.Topology.FiberBundle.Separation

/-!
# The block strip equation in the closed-strip compactness conventions

The native equation is stated on the interior. Smoothness up to the two sides
extends it to the closed strip, where the existing cap and boundary compactness
theorems are formulated. The metric energy used by those theorems is exactly
`ENNReal.ofReal` of the native energy, so its finiteness is unconditional.
-/

public noncomputable section

open Bundle Filter Function MeasureTheory Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem closedStrip_eq_prod :
    closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
  ext z
  simp only [closedStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]

private theorem closedStrip_uniqueDiff : UniqueDiffOn ℝ closedStrip := by
  rw [closedStrip_eq_prod]
  exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one

private theorem closedStrip_subset_closure : closedStrip ⊆ closure openStrip := by
  have h : openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
    ext z
    simp only [openStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]
  rw [h, closure_prod_eq, closure_univ, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1),
    closedStrip_eq_prod]

private theorem continuousOn_stripTangent {t : ℝ} {input output : Chord t}
    (u : NativeInterface.Strip input output) (v : ℝ × ℝ) :
    ContinuousOn (fun z ↦ TotalSpace.mk' (Fin 3 → EuclideanSpace ℝ (Fin 2))
      (stripMap u.map z)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Fin 3))
        (stripMap u.map) closedStrip z v)) closedStrip := by
  let lift (z : ℝ × ℝ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm (z, v)
  have hc : Continuous lift :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  exact ((u.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuousOn_tangentMapWithin
    le_rfl closedStrip_uniqueDiff.uniqueMDiffOn).comp hc.continuousOn (fun _ hz ↦ hz)

/-- The actual zero-Hamiltonian equation holds up to both Lagrangian boundary lines. -/
theorem strip_cr_on_closedStrip {t : ℝ} {input output : Chord t}
    (u : NativeInterface.Strip input output) {z : ℝ × ℝ} (hz : z ∈ closedStrip) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Fin 3))
        (stripMap u.map) closedStrip z (0, 1) =
      potentialProductStructure (Fin 3) (stripMap u.map z)
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Fin 3))
          (stripMap u.map) closedStrip z (1, 0)) := by
  let d := mfderivWithin 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Fin 3))
    (stripMap u.map) closedStrip
  let f (z : ℝ × ℝ) := TotalSpace.mk' (Fin 3 → EuclideanSpace ℝ (Fin 2))
    (stripMap u.map z) (d z (0, 1))
  let g (z : ℝ × ℝ) := TotalSpace.mk' (Fin 3 → EuclideanSpace ℝ (Fin 2))
    (stripMap u.map z)
    (potentialProductStructure (Fin 3) (stripMap u.map z) (d z (1, 0)))
  have hf : ContinuousOn f closedStrip := continuousOn_stripTangent u (0, 1)
  have hJ := ((potentialProductStructure (Fin 3)).toEndomorphism.contMDiff.of_le
    (by simp : (0 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn (u.smooth.of_le (by simp))
  have hg : ContinuousOn g closedStrip :=
    (hJ.clm_bundle_apply (contMDiffOn_zero_iff.2
      (continuousOn_stripTangent u (1, 0)))).continuousOn
  have he : EqOn f g openStrip := by
    intro w hw
    have hd : d w = mfderiv 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Fin 3))
        (stripMap u.map) w :=
      mfderivWithin_of_mem_nhds (mem_of_superset
        ((isOpen_Ioo.preimage continuous_snd).mem_nhds hw)
        (fun _ hv ↦ Ioo_subset_Icc_self hv))
    have h := u.timeDerivative_eq_complexStructure hw
    rw [timeDerivative_of_zero_hamiltonian u stripData_hamiltonian] at h
    rw [stripData_complexStructure] at h
    exact congrArg (TotalSpace.mk' (Fin 3 → EuclideanSpace ℝ (Fin 2))
      (stripMap u.map w)) (by simpa only [hd] using h)
  have heq := he.of_subset_closure hf hg (fun _ hv ↦ Ioo_subset_Icc_self hv)
    closedStrip_subset_closure
  exact congrArg (fun p : TangentBundle (sphereProductModel (Fin 3))
    (Fin 3 → UnitSphere) ↦ (p.2 : Fin 3 → EuclideanSpace ℝ (Fin 2))) (heq hz)

/-- Every native block strip solves the unperturbed closed-strip problem used by compactness. -/
theorem strip_isPseudoholomorphicOn {t : ℝ} {input output : Chord t}
    (u : NativeInterface.Strip input output) :
    IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ)
      (potentialProductStructure (Fin 3)) (stripMap u.map) closedStrip := by
  intro z hz
  apply isPseudoholomorphicWithinAt_iff_isComplexLinearMap.mpr
  refine ⟨_, (u.smooth.mdifferentiableOn (by simp) z hz).hasMFDerivWithinAt, ?_⟩
  rw [SmoothAlmostComplexStructure.product_almostComplexStructureAt]
  exact (isComplexLinearMap_stdComplexLine_iff
    (J := (potentialProductStructure (Fin 3)).almostComplexStructureAt (stripMap u.map z))
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Fin 3))
      (stripMap u.map) closedStrip z).toLinearMap).2 (strip_cr_on_closedStrip u hz)

/-- The metric energy in the reused compactness theorems equals the actual native energy. -/
theorem strip_metricEnergy_eq {t : ℝ} {input output : Chord t}
    (u : NativeInterface.Strip input output) :
    stripMetricEnergy (sphereProductForm (Fin 3)) (potentialProductStructure (Fin 3))
      (stripMap u.map) = ENNReal.ofReal u.energy := by
  have hn : 0 ≤ᵐ[volume.restrict openStrip]
      stripSymplecticAreaDensity (sphereProductForm (Fin 3)) (stripMap u.map) :=
    ae_restrict_of_forall_mem (isOpen_Ioo.preimage continuous_snd).measurableSet
      (fun z hz ↦ by rw [← strip_density_eq_area u hz]; exact u.density_nonneg hz)
  rw [restrict_openStrip_eq_closedStrip] at hn
  have hp := strip_isPseudoholomorphicOn u
  rw [closedStrip_eq_prod] at hp
  rw [stripMetricEnergy_eq_lintegral_area hp]
  change (∫⁻ z in (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1,
    ENNReal.ofReal (stripSymplecticAreaDensity (sphereProductForm (Fin 3))
      (stripMap u.map) z)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (strip_area_integrable_closed u) hn]
  congr 1
  rw [strip_energy_eq_area]
  exact congrArg (fun μ : Measure (ℝ × ℝ) ↦ ∫ z,
    stripSymplecticAreaDensity (sphereProductForm (Fin 3)) (stripMap u.map) z ∂μ)
    restrict_openStrip_eq_closedStrip.symm

/-- Finite native energy is finite in the exact metric normalization of strip compactness. -/
theorem strip_metricEnergy_ne_top {t : ℝ} {input output : Chord t}
    (u : NativeInterface.Strip input output) :
    stripMetricEnergy (sphereProductForm (Fin 3)) (potentialProductStructure (Fin 3))
      (stripMap u.map) ≠ ⊤ := by
  rw [strip_metricEnergy_eq]
  exact ENNReal.ofReal_ne_top

end JainFirst.Native.Slice.Block
