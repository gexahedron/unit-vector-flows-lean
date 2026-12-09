module

public import JainFirst.Pairwise.HamiltonianImageContinuationBoundaryAffine
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Exact continuation energy on signed boundary footprints

The rescaled area is not substituted for the perturbed energy. The
half-plane density uses the actual rescaled Hamiltonian, and its integral
is exactly the mass of the original continuation strip over the image
of the same source patch.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

open JainFirst.Unconditional.Extraction.SmallEnergy
  (upperHalf uniqueDiffOn_upperHalf hasFDerivAt_affine measurableEmbedding_affine
    closedStrip_ae_le_openStrip volume_setOf_snd_eq_zero floerEnergyDensityWithin
    floerEnergyDensityWithin_comp_affine floerEnergyDensityWithin_congr_set_nhds
    floerEnergyDensityWithin_of_mem_nhds)

local notation "R2" => ℝ × ℝ
local notation "P" => 𝓘(ℝ, R2)

theorem continuationBoundaryParam_preimage_closedStrip (side : Bool) (s : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    continuationBoundaryParam side s ε ⁻¹' closedStrip =
      upperHalf ∩ {z : R2 | ε * z.2 ≤ 1} := by
  ext z
  constructor
  · intro hz
    have hh : 0 ≤ ε * z.2 ∧ ε * z.2 ≤ 1 := by
      cases side
      · change 0 ≤ 0 + ε * z.2 ∧ 0 + ε * z.2 ≤ 1 at hz
        simpa only [zero_add] using hz
      · change 0 ≤ 1 + (-ε) * z.2 ∧ 1 + (-ε) * z.2 ≤ 1 at hz
        constructor <;> linarith [hz.1, hz.2]
    exact ⟨le_of_not_gt (fun h ↦ (not_lt_of_ge hh.1) (mul_neg_of_pos_of_neg hε h)), hh.2⟩
  · intro hz
    exact continuationBoundaryParam_mem_closedStrip side s hε.le hz.1 hz.2

section Native

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {form : SmoothTwoForm 𝓘(ℝ, E) M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "I" => 𝓘(ℝ, E)
local notation "H" => (fun w x ↦ D.hamiltonian (w, x))

/-- The actual density of a boundary rescaling: the one-form is the
pullback of the given Hamiltonian one-form, not a frozen perturbation. -/
def ContinuationStrip.boundaryParam_density (u : ContinuationStrip D lower upper input output)
    (side : Bool) (s ε : ℝ) : R2 → ℝ :=
  floerEnergyDensityWithin form (fun _ _ ↦ 0)
    (fun z x ↦ continuationBoundaryScale side ε * D.hamiltonian (continuationBoundaryParam side s ε z, x))
    (stripMap u.map ∘ continuationBoundaryParam side s ε) upperHalf

/-- The rescaled density including the closed trace is the square of the
scale times the original within-strip density. -/
theorem ContinuationStrip.boundaryParam_density_eq_within (u : ContinuationStrip D lower upper input output)
    (side : Bool) (s : ℝ) {ε : ℝ} (hε : 0 < ε) {z : R2}
    (hz : z ∈ upperHalf) (ht : ε * z.2 < 1) :
    u.boundaryParam_density side s ε z =
      ε ^ 2 * floerEnergyDensityWithin form (fun _ _ ↦ 0) H (stripMap u.map) closedStrip
        (continuationBoundaryParam side s ε z) := by
  let A := continuationBoundaryParam side s ε
  let c := continuationBoundaryCenter side s
  let e := continuationBoundaryScale side ε
  let T : Set R2 := {z | ε * z.2 < 1}
  have hT : IsOpen T :=
    isOpen_lt (continuous_const.mul continuous_snd) continuous_const
  have heq : A ⁻¹' closedStrip ∩ T = upperHalf ∩ T := by
    change continuationBoundaryParam side s ε ⁻¹' closedStrip ∩ T = _
    rw [continuationBoundaryParam_preimage_closedStrip side s hε]
    ext y
    constructor
    · exact fun h ↦ ⟨h.1.1, h.2⟩
    · exact fun h ↦ ⟨⟨h.1, (show ε * y.2 < 1 from h.2).le⟩, h.2⟩
  have hsmall : UniqueDiffWithinAt ℝ (A ⁻¹' closedStrip ∩ T) z := by
    rw [heq]
    exact (uniqueDiffOn_upperHalf.inter hT) z ⟨hz, ht⟩
  have huniq : UniqueDiffWithinAt ℝ (A ⁻¹' closedStrip) z := hsmall.mono inter_subset_left
  have hmd : MDifferentiableWithinAt P I (stripMap u.map) closedStrip (A z) := by
    have hu := u.smooth (A z) (continuationBoundaryParam_mem_closedStrip side s hε.le hz ht.le)
    exact hu.mdifferentiableWithinAt (by simp)
  have he := floerEnergyDensityWithin_comp_affine (c := c) (ε := e) (q := z)
    form (Ks := fun _ _ ↦ 0) (Kt := H) hmd huniq
  have hsquare : e ^ 2 = ε ^ 2 := by cases side <;> simp [e, continuationBoundaryScale]
  rw [hsquare] at he
  change floerEnergyDensityWithin form (fun _ _ ↦ 0)
    (fun z x ↦ e * D.hamiltonian (A z, x)) (stripMap u.map ∘ A) upperHalf z = _
  rw [← floerEnergyDensityWithin_congr_set_nhds form (fun _ _ ↦ 0)
    (fun z x ↦ e * D.hamiltonian (A z, x)) (stripMap u.map ∘ A) (hT.mem_nhds ht) heq]
  change floerEnergyDensityWithin form (fun _ _ ↦ 0)
     (fun w x ↦ e * D.hamiltonian (A w, x)) (stripMap u.map ∘ A) (A ⁻¹' closedStrip) z =
    ε ^ 2 * floerEnergyDensityWithin form (fun _ _ ↦ 0) H (stripMap u.map) closedStrip (A z)
  rw [show A = (fun w : R2 ↦ c + e • w) from rfl]
  simpa only [Function.comp_def, mul_zero] using he

/-- On the positive half-plane the right hand side is the original native
continuation density, without a within-derivative correction. -/
theorem ContinuationStrip.boundaryParam_density_eq_native (u : ContinuationStrip D lower upper input output)
    (side : Bool) (s : ℝ) {ε : ℝ} (hε : 0 < ε) {z : R2}
    (hz : 0 < z.2) (ht : ε * z.2 < 1) :
    u.boundaryParam_density side s ε z =
      ε ^ 2 * continuationDensity D u.map (continuationBoundaryParam side s ε z) := by
  have hw := continuationBoundaryParam_mem_openStrip side s hε hz ht
  have hwN : closedStrip ∈ 𝓝 (continuationBoundaryParam side s ε z) :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hw)
      (fun _ h ↦ Ioo_subset_Icc_self h)
  rw [u.boundaryParam_density_eq_within side s hε hz.le ht,
    floerEnergyDensityWithin_of_mem_nhds form (fun _ _ ↦ 0) H _ hwN, ← u.density_eq_intrinsic]

private theorem boundaryParam_abs_det (side : Bool) (ε : ℝ) :
    |(continuationBoundaryScale side ε • ContinuousLinearMap.id ℝ R2).det| = ε ^ 2 := by
  have hd : Module.finrank ℝ R2 = 2 := by simp [Module.finrank_prod, Module.finrank_self]
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, hd]
  simp [abs_continuationBoundaryScale, abs_pow, sq_abs]

/-- Every measurable half-plane footprint strictly below the opposite strip
edge carries exactly its original continuation mass. The real trace has
zero source measure; positive energy is never assigned to it by convention. -/
theorem ContinuationStrip.integral_boundaryParam_density_eq_nativeFootprint
    (u : ContinuationStrip D lower upper input output) (side : Bool) (s : ℝ)
    {ε : ℝ} (hε : 0 < ε) {K : Set R2} (hK : MeasurableSet K)
    (hKH : K ⊆ upperHalf) (hKfar : ∀ z ∈ K, ε * z.2 < 1) :
    IntegrableOn (u.boundaryParam_density side s ε) K ∧
      (∫ z in K, u.boundaryParam_density side s ε z) =
        ∫ w in continuationBoundaryParam side s ε '' K, continuationDensity D u.map w := by
  let A := continuationBoundaryParam side s ε
  let c := continuationBoundaryCenter side s
  let e := continuationBoundaryScale side ε
  let f := continuationDensity D u.map
  have hne : e ≠ 0 := by
    cases side <;> simp [e, continuationBoundaryScale, hε.ne']
  have hinj : InjOn A K := (measurableEmbedding_affine c hne).injective.injOn
  have hDeriv (z : R2) (_hz : z ∈ K) :
      HasFDerivWithinAt A (e • ContinuousLinearMap.id ℝ R2) K z :=
    (hasFDerivAt_affine c e z).hasFDerivWithinAt
  have HI : A '' K ⊆ closedStrip := by
    rintro w ⟨z, hz, rfl⟩
    exact continuationBoundaryParam_mem_closedStrip side s hε.le (hKH hz) (hKfar z hz).le
  have hInt : IntegrableOn f (A '' K) :=
    u.finiteEnergy.mono_set_ae (closedStrip_ae_le_openStrip HI)
  have haxis : ∀ᵐ z : R2, z.2 ≠ 0 := by
    rw [ae_iff]
    simpa using volume_setOf_snd_eq_zero
  have heq : (fun z ↦ |(e • ContinuousLinearMap.id ℝ R2).det| • f (A z)) =ᵐ[volume.restrict K]
      u.boundaryParam_density side s ε := by
    filter_upwards [ae_restrict_mem hK, ae_mono Measure.restrict_le_self haxis] with z hz hne
    rw [boundaryParam_abs_det, smul_eq_mul, u.boundaryParam_density_eq_native side s hε
      (lt_of_le_of_ne (show 0 ≤ z.2 from hKH hz) (Ne.symm hne)) (hKfar z hz)]
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  refine ⟨((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hK hDeriv hinj f).mp
    hInt).congr heq, ?_⟩
  exact (integral_congr_ae heq.symm).trans
    (integral_image_eq_integral_abs_det_fderiv_smul volume hK hDeriv hinj f).symm

/-- The actual rescaled mass on a half-plane window never exceeds the finite
energy of the original strip. -/
theorem ContinuationStrip.integral_boundaryParam_density_le_energy
    (u : ContinuationStrip D lower upper input output) (side : Bool) (s : ℝ)
    {ε : ℝ} (hε : 0 < ε) {K : Set R2} (hK : MeasurableSet K)
    (hKH : K ⊆ upperHalf) (hKfar : ∀ z ∈ K, ε * z.2 < 1) :
    (∫ z in K, u.boundaryParam_density side s ε z) ≤ u.energy := by
  have hm := (u.integral_boundaryParam_density_eq_nativeFootprint side s hε hK hKH hKfar).2
  rw [hm, ContinuationStrip.energy]
  have hi : continuationBoundaryParam side s ε '' K ⊆ closedStrip := by
    rintro w ⟨z, hz, rfl⟩
    exact continuationBoundaryParam_mem_closedStrip side s hε.le (hKH hz) (hKfar z hz).le
  exact setIntegral_mono_set u.finiteEnergy
    (ae_restrict_of_forall_mem ((isOpen_Ioo.preimage continuous_snd).measurableSet)
      (fun _ hz ↦ u.density_nonneg hz)) (closedStrip_ae_le_openStrip hi)

end Native

end JainFirst.Floer
