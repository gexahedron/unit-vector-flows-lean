module

public import JainFirst.Floer.Strip
public import JainFirst.StripCompactnessTranslation
import all JainFirst.Floer.Strip
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Positivity of strip energy for time-dependent almost complex structures

The strip equation identifies its density with the tame quadratic form on the length
derivative. Thus energy is nonnegative. With zero Hamiltonian, a zero-energy strip is
stationary, including at both boundary lines. Consequently every nonstationary
unperturbed strip has strictly positive energy. The almost complex structure may depend
on strip time throughout.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

private theorem isOpen_openStrip : IsOpen openStrip :=
  isOpen_Ioo.preimage continuous_snd

private theorem openStrip_subset_closedStrip : openStrip ⊆ closedStrip :=
  fun _ hz ↦ Ioo_subset_Icc_self hz

/-- The perturbed time derivative is `J_t` applied to the length derivative. -/
theorem Strip.timeDerivative_eq_complexStructure (u : Strip D input output)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripTimeDerivative D u.map z =
      D.complexStructure.tangentEndomorphism (z.2, stripMap u.map z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0)) := by
  have h := eq_neg_of_add_eq_zero_left (u.equation z hz)
  rw [h, map_neg, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,
    neg_neg]

/-- The strip density is the tame quadratic form on its length derivative. -/
theorem Strip.density_eq_tame_square (u : Strip D input output)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripDensity D u.map z =
      form.eval₂ (stripMap u.map z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0))
        (D.complexStructure.tangentEndomorphism (z.2, stripMap u.map z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0))) := by
  rw [stripDensity, u.timeDerivative_eq_complexStructure hz]

/-- A time-dependent compatible strip has nonnegative density on the open strip. -/
theorem Strip.density_nonneg (u : Strip D input output) {z : ℝ × ℝ}
    (hz : z ∈ openStrip) : 0 ≤ stripDensity D u.map z := by
  rw [u.density_eq_tame_square hz]
  by_cases h : mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0) = 0
  · simp [h]
  · exact (D.tame _ _ _ h).le

/-- A time-dependent compatible finite-energy strip has nonnegative energy. -/
theorem Strip.energy_nonneg (u : Strip D input output) : 0 ≤ u.energy :=
  integral_nonneg_of_ae (ae_restrict_of_forall_mem isOpen_openStrip.measurableSet
    (fun _ hz ↦ u.density_nonneg hz))

private theorem timeDerivative_of_zero_hamiltonian (u : Strip D input output)
    (hD : ∀ t x, D.hamiltonian (t, x) = 0) (z : ℝ × ℝ) :
    stripTimeDerivative D u.map z =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (0, 1) := by
  rw [stripTimeDerivative,
    show (fun x ↦ D.hamiltonian (z.2, x)) = fun _ ↦ 0 from funext (hD z.2),
    SmoothTwoForm.hamiltonianVectorField_const]
  simp

private theorem density_continuousOn_of_zero_hamiltonian (u : Strip D input output)
    (hD : ∀ t x, D.hamiltonian (t, x) = 0) :
    ContinuousOn (stripDensity D u.map) openStrip := by
  have h := (form.isSmoothForm.of_le (by simp)).continuousOn_apply_mfderiv isOpen_openStrip
    ((u.smooth.mono openStrip_subset_closedStrip).of_le (by simp)) (1, 0) (0, 1)
  refine h.congr fun z _ ↦ ?_
  rw [stripDensity, timeDerivative_of_zero_hamiltonian u hD, SmoothBundleForm.eval₂_apply]

variable [T2Space M]

/-- Zero energy forces an unperturbed strip to be stationary. No regularity or index
hypothesis enters this statement, and `J_t` is allowed to depend on time. -/
theorem Strip.not_nonstationary_of_energy_zero (u : Strip D input output)
    (hD : ∀ t x, D.hamiltonian (t, x) = 0) (henergy : u.energy = 0) :
    ¬u.Nonstationary := by
  have hnonneg : 0 ≤ᵐ[volume.restrict openStrip] stripDensity D u.map :=
    ae_restrict_of_forall_mem isOpen_openStrip.measurableSet (fun z hz ↦ u.density_nonneg hz)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg u.finiteEnergy).1 henergy
  have hzero : EqOn (stripDensity D u.map) (fun _ ↦ 0) openStrip :=
    Measure.eqOn_open_of_ae_eq hae isOpen_openStrip
      (density_continuousOn_of_zero_hamiltonian u hD) continuousOn_const
  have hderiv (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0) = 0 := by
    by_contra h
    have hp := D.tame z.2 (stripMap u.map z) _ h
    rw [← u.density_eq_tame_square hz, hzero hz] at hp
    exact lt_irrefl _ hp
  have hslice (s s' : ℝ) : EqOn (fun t ↦ stripMap u.map (s, t))
      (fun t ↦ stripMap u.map (s', t)) (Ioo (0 : ℝ) 1) := by
    intro t ht
    apply TauCeti.Manifold.apply_eq_of_mfderiv_apply_one_zero_eq_zero
      (fun r ↦ ((u.smooth.mono openStrip_subset_closedStrip).contMDiffAt
        (isOpen_openStrip.mem_nhds ht)).mdifferentiableAt (by simp))
      (fun r ↦ hderiv (r, t) ht)
  have hclosed (s s' : ℝ) : EqOn (fun t ↦ stripMap u.map (s, t))
      (fun t ↦ stripMap u.map (s', t)) (Icc (0 : ℝ) 1) := by
    apply (hslice s s').of_subset_closure
      (u.smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht ↦ ht))
      (u.smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht ↦ ht)) Ioo_subset_Icc_self
    rw [closure_Ioo zero_ne_one]
  rintro ⟨s, s', t, hne⟩
  apply hne
  have hp : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  simpa only [stripMap, hp] using hclosed s s' t.property

/-- Every nonstationary finite-energy unperturbed strip has strictly positive energy,
also for time-dependent compatible almost complex structures. -/
theorem Strip.energy_pos_of_nonstationary (u : Strip D input output)
    (hD : ∀ t x, D.hamiltonian (t, x) = 0) (hu : u.Nonstationary) : 0 < u.energy := by
  exact lt_of_le_of_ne u.energy_nonneg
    (fun h ↦ u.not_nonstationary_of_energy_zero hD h.symm hu)

private theorem restrict_openStrip_eq_closedStrip :
    (volume : Measure (ℝ × ℝ)).restrict openStrip =
      volume.restrict ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
  have hS : openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
    ext z
    simp only [openStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]
  rw [hS, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    restrict_Ioo_eq_restrict_Icc]

/-- Actual nonstationary unperturbed strips with time-dependent compatible structures
have simultaneous half-energy cuts. The density used is their geometric Floer density. -/
theorem exists_nonstationary_strip_half_energy_shifts (u : ℕ → Strip D input output)
    (hD : ∀ t x, D.hamiltonian (t, x) = 0) (hu : ∀ n, (u n).Nonstationary) :
    ∃ shift : ℕ → ℝ, ∀ n,
      (∫ z in Iic (shift n) ×ˢ Icc (0 : ℝ) 1, stripDensity D (u n).map z) =
        (u n).energy / 2 ∧
      (∫ z in Ioi (shift n) ×ˢ Icc (0 : ℝ) 1, stripDensity D (u n).map z) =
        (u n).energy / 2 := by
  have hi (n : ℕ) : IntegrableOn (stripDensity D (u n).map)
      ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    rw [IntegrableOn, ← restrict_openStrip_eq_closedStrip]
    exact (u n).finiteEnergy
  have hE (n : ℕ) : (∫ z in (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1,
      stripDensity D (u n).map z) = (u n).energy := by
    rw [Strip.energy, restrict_openStrip_eq_closedStrip]
  obtain ⟨shift, hshift⟩ := JainFirst.StripCompactness.exists_half_energy_shifts hi
    (fun n ↦ by rw [hE]; exact (u n).energy_pos_of_nonstationary hD (hu n))
  exact ⟨shift, fun n ↦ by simpa only [hE] using hshift n⟩

end JainFirst.Floer
