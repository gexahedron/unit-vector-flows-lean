module

public import JainFirst.StripCompactnessEnergy
import all JainFirst.StripCompactnessEnergy
import all JainFirst.Floer.Strip
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap

/-!
# Positivity for strips with Hamiltonian chords

The tame-square expression for the strip density is continuous without setting
the Hamiltonian to zero. Thus zero energy forces stationarity in the length
coordinate also when the asymptotic Hamiltonian chords depend on time.
No spectral or Fredholm premise is needed for this implication.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- The geometric density of an actual strip is continuous on the open strip,
including for a nonzero Hamiltonian and a time-dependent target structure. -/
theorem Strip.density_continuousOn (u : Strip D input output) :
    ContinuousOn (stripDensity D u.map) openStrip := by
  let f := stripMap u.map
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 f openStrip :=
    (u.smooth.mono openStrip_subset_closedStrip).of_le (by simp)
  have hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent 0
      (fun z ↦ TotalSpace.mk' E (f z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I f z (1, 0))) openStrip :=
    contMDiffOn_zero_iff.2 fun z hz ↦
      (((hf.contMDiffAt (isOpen_openStrip.mem_nhds hz)).continuousAt_tangentMap le_rfl).comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.continuousAt.comp
          (continuous_id.prodMk continuous_const).continuousAt)).continuousWithinAt
  have htime : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 0
      (fun z : ℝ × ℝ ↦ z.2) openStrip :=
    (contDiff_snd : ContDiff ℝ 0 (fun z : ℝ × ℝ ↦ z.2)).contMDiff.contMDiffOn
  have hpair : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod I) 0
      (fun z : ℝ × ℝ ↦ (z.2, f z)) openStrip :=
    htime.prodMk (hf.of_le (by norm_num))
  have hA := (D.complexStructure.contMDiff_tangentEndomorphism.of_le
    (show (0 : ℕ∞ω) ≤ ∞ by simp)).comp_contMDiffOn hpair
  have hAv := hA.clm_bundle_apply hv
  have hform := (form.isSmoothForm.of_le (show (0 : ℕ∞ω) ≤ ∞ by simp)).contMDiff
    |>.comp_contMDiffOn (hf.of_le (by norm_num))
  have h := ContMDiffOn.continuousAlternatingMap_bundle_apply
    (v := fun i ↦ ![fun z ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) I f z (1, 0),
      fun z ↦ D.complexStructure.tangentEndomorphism (z.2, f z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I f z (1, 0))] i)
    hform (fun i ↦ by fin_cases i <;> first | exact hv | exact hAv)
  refine (((continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp_continuousOn
    (contMDiffOn_zero_iff.1 h))).congr fun z hz ↦ ?_
  rw [u.density_eq_tame_square hz, SmoothBundleForm.eval₂_apply]
  refine congrArg (form.val (f z)) (funext fun i ↦ ?_)
  fin_cases i <;> rfl

variable [T2Space M]

/-- A zero-energy strip is stationary in the length coordinate for arbitrary
Hamiltonian data. Its time-dependent chord is allowed to be nonconstant. -/
theorem Strip.not_nonstationary_of_energy_eq_zero (u : Strip D input output)
    (henergy : u.energy = 0) : ¬u.Nonstationary := by
  have hnonneg : 0 ≤ᵐ[volume.restrict openStrip] stripDensity D u.map :=
    ae_restrict_of_forall_mem isOpen_openStrip.measurableSet (fun z hz ↦ u.density_nonneg hz)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg u.finiteEnergy).1 henergy
  have hzero : EqOn (stripDensity D u.map) (fun _ ↦ 0) openStrip :=
    Measure.eqOn_open_of_ae_eq hae isOpen_openStrip u.density_continuousOn continuousOn_const
  have hderiv (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0) = 0 := by
    by_contra h
    have hp := D.tame z.2 (stripMap u.map z) _ h
    rw [← u.density_eq_tame_square hz, hzero hz] at hp
    exact lt_irrefl _ hp
  have hslice (s s' : ℝ) : EqOn (fun t ↦ stripMap u.map (s, t))
      (fun t ↦ stripMap u.map (s', t)) (Ioo (0 : ℝ) 1) := by
    intro t ht
    exact TauCeti.Manifold.apply_eq_of_mfderiv_apply_one_zero_eq_zero
      (fun r ↦ ((u.smooth.mono openStrip_subset_closedStrip).contMDiffAt
        (isOpen_openStrip.mem_nhds ht)).mdifferentiableAt (by simp))
      (fun r ↦ hderiv (r, t) ht) s s'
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

/-- Every nonstationary Hamiltonian strip has positive geometric Floer energy. -/
theorem Strip.energy_pos_of_nonstationary_hamiltonian (u : Strip D input output)
    (hu : u.Nonstationary) : 0 < u.energy :=
  lt_of_le_of_ne u.energy_nonneg
    (fun h ↦ u.not_nonstationary_of_energy_eq_zero h.symm hu)

/-- The actual geometric densities of nonstationary Hamiltonian strips have
simultaneous half-energy translation cuts. -/
theorem exists_nonstationary_hamiltonian_strip_half_energy_shifts
    (u : ℕ → Strip D input output) (hu : ∀ n, (u n).Nonstationary) :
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
  obtain ⟨shift, hshift⟩ := StripCompactness.exists_half_energy_shifts hi
    (fun n ↦ by rw [hE]; exact (u n).energy_pos_of_nonstationary_hamiltonian (hu n))
  exact ⟨shift, fun n ↦ by simpa only [hE] using hshift n⟩

end JainFirst.Floer
