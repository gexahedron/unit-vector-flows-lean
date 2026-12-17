module

public import JainFirst.Floer.StripLongitudinalShift
public import JainFirst.StripBubble2Native
public import JainFirst.StripBubbleAccounting
public import JainFirst.StripBubble2Separation
import all JainFirst.StripBubbleAccounting
import all JainFirst.StripBubble2Separation
import all JainFirst.Floer.StripLongitudinalShift
import all JainFirst.Floer.Strip

/-!
# Exact translated native compact-window mass

Every real longitudinal shift stays on the same pair data and chord type.
Its native density is the translated original density, including the zero
extension in complex coordinates. The accounting identity holds on each
measurable window before taking any limit.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

private theorem stripMap_shift (u : Strip A input output) (a : ℝ) :
    stripMap (u.longitudinalShift a).map =
      fun z : ℝ × ℝ ↦ stripMap u.map (z + (a, 0)) := by
  funext z
  rw [Strip.longitudinalShift_map, stripMap_compactStripShift]
  exact congrArg (stripMap u.map) (Prod.ext rfl (add_zero z.2).symm)

/-- The native translated map reads the actual complex longitudinal shift. -/
theorem Strip.longitudinalShift_complexMap (u : Strip A input output) (a : ℝ) (z : ℂ) :
    (u.longitudinalShift a).complexMap z = u.complexMap (z + (a : ℂ)) := by
  change stripMap (u.longitudinalShift a).map (Complex.equivRealProdCLM z) =
    stripMap u.map (Complex.equivRealProdCLM (z + (a : ℂ)))
  rw [stripMap_shift, map_add]
  rfl

private theorem stripDensity_shift (u : Strip A input output) (a : ℝ)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripDensity A (u.longitudinalShift a).map z = stripDensity A u.map (z + (a, 0)) := by
  let s (w : ℝ × ℝ) := w + (a, 0)
  have hs (w : ℝ × ℝ) : (s w).2 = w.2 := add_zero _
  have hz' : s z ∈ openStrip := by change (s z).2 ∈ Ioo 0 1; rwa [hs]
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hClosed : closedStrip ∈ 𝓝 (s z) := mem_of_superset (hOpen.mem_nhds hz')
    (fun _ h ↦ Ioo_subset_Icc_self h)
  have hD := (u.smooth.contMDiffAt hClosed).mdifferentiableAt (by simp)
  have hS : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) s z (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
    ((hasFDerivAt_id z).add_const (a, 0)).hasMFDerivAt
  have hde : (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap (u.longitudinalShift a).map) z :
      (ℝ × ℝ) →L[ℝ] E) = mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) (s z) := by
    rw [stripMap_shift]
    exact (hD.hasMFDerivAt.comp z hS).mfderiv.trans (ContinuousLinearMap.comp_id _)
  unfold stripDensity stripTimeDerivative
  change form.eval₂ (stripMap (u.longitudinalShift a).map z) _ _ =
    form.eval₂ (stripMap u.map (s z)) _ _
  rw [hde, stripMap_shift, hs]
  rfl

/-- The actual Hamiltonian strip density is translated pointwise, with the
same zero extension along and outside both original edges. -/
theorem Strip.longitudinalShift_complexDensity (u : Strip A input output) (a : ℝ) (z : ℂ) :
    (u.longitudinalShift a).complexDensity z = u.complexDensity (z + (a : ℂ)) := by
  have hs : Complex.equivRealProdCLM (z + (a : ℂ)) = Complex.equivRealProdCLM z + (a, 0) := by
    rw [map_add]
    rfl
  by_cases hz : z ∈ Complex.equivRealProdCLM ⁻¹' openStrip
  · have hz' : z + (a : ℂ) ∈ Complex.equivRealProdCLM ⁻¹' openStrip := by
      change z.im ∈ Ioo 0 1 at hz
      change (z + (a : ℂ)).im ∈ Ioo 0 1
      simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using hz
    rw [Strip.complexDensity, Strip.complexDensity, indicator_of_mem hz, indicator_of_mem hz', hs]
    exact stripDensity_shift u a hz
  · have hz' : z + (a : ℂ) ∉ Complex.equivRealProdCLM ⁻¹' openStrip := by
      change z.im ∉ Ioo 0 1 at hz
      change (z + (a : ℂ)).im ∉ Ioo 0 1
      simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using hz
    simp only [Strip.complexDensity, indicator_of_notMem hz, indicator_of_notMem hz']

/-- The original mass on the translated footprint equals the mass of the
shifted strip on its accounting region. The shift has unit area Jacobian. -/
theorem Strip.longitudinalShift_mass (u : Strip A input output) (a : ℝ)
    {U : Set ℂ} (hU : MeasurableSet U) :
    (∫ z in U, (u.longitudinalShift a).complexDensity z) =
      ∫ w in affineFootprint (a : ℂ) 1 U, u.complexDensity w := by
  rw [integral_affineFootprint hU _ (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact setIntegral_congr_fun hU fun z _ ↦ by
    simp only [one_pow, one_mul, one_smul, Strip.longitudinalShift_complexDensity, add_comm]

/-- Total native energy is unchanged by the actual longitudinal translation. -/
theorem Strip.longitudinalShift_energy (u : Strip A input output) (a : ℝ) :
    (u.longitudinalShift a).energy = u.energy := by
  have hU : affineFootprint (a : ℂ) 1 univ = univ := by
    refine Subset.antisymm (subset_univ _) fun z _ ↦ ?_
    refine ⟨z - (a : ℂ), mem_univ _, ?_⟩
    simp only [one_smul, add_sub_cancel]
  simpa only [hU, setIntegral_univ, Strip.integral_complexDensity] using
    u.longitudinalShift_mass a MeasurableSet.univ

end JainFirst.Floer
