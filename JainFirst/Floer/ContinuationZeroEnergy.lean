module

public import JainFirst.Floer.ContinuationEnergy
public import JainFirst.Floer.CompactStripShift
public import JainFirst.StripCompactnessHamiltonianEnergy

/-!
# Zero-energy continuation strips

For domain-dependent compatible data, zero geometric energy forces the actual
compactified map to equal its asymptotic chord at every longitudinal position.
The almost-complex structure and Hamiltonian may depend on both strip
coordinates. No Fredholm, regularity, or index hypothesis is used.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

private theorem continuation_isOpen_openStrip : IsOpen openStrip :=
  isOpen_Ioo.preimage continuous_snd

private theorem continuation_openStrip_subset_closedStrip : openStrip ⊆ closedStrip :=
  fun _ h ↦ Ioo_subset_Icc_self h

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- Continuation energy density is continuous on the open strip, even when
the compatible structure depends on the longitudinal coordinate. -/
theorem ContinuationStrip.density_continuousOn
    (u : ContinuationStrip D lower upper input output) :
    ContinuousOn (continuationDensity D u.map) openStrip := by
  let f := stripMap u.map
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 f openStrip :=
    (u.smooth.mono continuation_openStrip_subset_closedStrip).of_le (by simp)
  have hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent 0
      (fun z ↦ TotalSpace.mk' E (f z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I f z (1, 0))) openStrip :=
    contMDiffOn_zero_iff.2 fun z hz ↦
      (((hf.contMDiffAt (continuation_isOpen_openStrip.mem_nhds hz)).continuousAt_tangentMap le_rfl).comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.continuousAt.comp
          (continuous_id.prodMk continuous_const).continuousAt)).continuousWithinAt
  have hpair : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod I) 0
      (fun z : ℝ × ℝ ↦ (z, f z)) openStrip :=
    contMDiffOn_id.prodMk (hf.of_le (by norm_num))
  have hA := (D.complexStructure.contMDiff_tangentEndomorphism.of_le
    (show (0 : ℕ∞ω) ≤ ∞ by simp)).comp_contMDiffOn hpair
  have hAv := hA.clm_bundle_apply hv
  have hform := (form.isSmoothForm.of_le (show (0 : ℕ∞ω) ≤ ∞ by simp)).contMDiff
    |>.comp_contMDiffOn (hf.of_le (by norm_num))
  have h := ContMDiffOn.continuousAlternatingMap_bundle_apply
    (v := fun i ↦ ![fun z ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) I f z (1, 0),
      fun z ↦ D.complexStructure.tangentEndomorphism (z, f z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I f z (1, 0))] i)
    hform (fun i ↦ by fin_cases i <;> first | exact hv | exact hAv)
  refine (((continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp_continuousOn
    (contMDiffOn_zero_iff.1 h))).congr fun z hz ↦ ?_
  rw [continuationDensity, u.timeDerivative_eq_complexStructure hz,
    SmoothBundleForm.eval₂_apply]
  refine congrArg (form.val (f z)) (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- Zero energy makes the longitudinal derivative vanish at every interior
point, not merely almost everywhere. -/
theorem ContinuationStrip.lengthDerivative_eq_zero_of_energy_eq_zero
    (u : ContinuationStrip D lower upper input output) (henergy : u.energy = 0)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0) = 0 := by
  have hnonneg : 0 ≤ᵐ[volume.restrict openStrip] continuationDensity D u.map :=
    ae_restrict_of_forall_mem continuation_isOpen_openStrip.measurableSet
      (fun z hz ↦ u.density_nonneg hz)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg u.finiteEnergy).1 henergy
  have hzero : EqOn (continuationDensity D u.map) (fun _ ↦ 0) openStrip :=
    Measure.eqOn_open_of_ae_eq hae continuation_isOpen_openStrip u.density_continuousOn continuousOn_const
  by_contra h
  have hp := D.tame z (stripMap u.map z) _ h
  have he : continuationDensity D u.map z = form.eval₂ (stripMap u.map z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0))
      (D.complexStructure.tangentEndomorphism (z, stripMap u.map z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0))) := by
    rw [continuationDensity, u.timeDerivative_eq_complexStructure hz]
  rw [← he, hzero hz] at hp
  exact lt_irrefl _ hp

variable [T2Space M]

/-- A zero-energy continuation strip equals its output chord on the entire
compactified square, including both boundary sides and both ends. -/
theorem ContinuationStrip.map_eq_output_of_energy_eq_zero
    (u : ContinuationStrip D lower upper input output) (henergy : u.energy = 0) :
    ∀ z, u.map z = output z.2 := by
  have hslice (s s' : ℝ) : EqOn (fun t ↦ stripMap u.map (s, t))
      (fun t ↦ stripMap u.map (s', t)) (Ioo (0 : ℝ) 1) := by
    intro t ht
    exact TauCeti.Manifold.apply_eq_of_mfderiv_apply_one_zero_eq_zero
      (fun r ↦ ((u.smooth.mono continuation_openStrip_subset_closedStrip).contMDiffAt
        (continuation_isOpen_openStrip.mem_nhds ht)).mdifferentiableAt (by simp))
      (fun r ↦ u.lengthDerivative_eq_zero_of_energy_eq_zero henergy ht) s s'
  have hclosed (s s' : ℝ) : EqOn (fun t ↦ stripMap u.map (s, t))
      (fun t ↦ stripMap u.map (s', t)) (Icc (0 : ℝ) 1) := by
    apply (hslice s s').of_subset_closure
      (u.smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht ↦ ht))
      (u.smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht ↦ ht)) Ioo_subset_Icc_self
    rw [closure_Ioo zero_ne_one]
  let v : C(ChordInterval × ChordInterval, M) :=
    (u.map.curry (stripParameter 0)).comp ContinuousMap.snd
  have huv : u.map = v := by
    apply compactStripMap_ext
    intro s t
    have hp : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    change u.map (stripParameter s, t) = u.map (stripParameter 0, t)
    simpa only [stripMap, hp] using hclosed s 0 t.property
  intro z
  have hend : u.map (chordStart, z.2) = u.map (stripParameter 0, z.2) :=
    congrArg (fun m : C(ChordInterval × ChordInterval, M) ↦ m (chordStart, z.2)) huv
  exact (congrArg (fun m : C(ChordInterval × ChordInterval, M) ↦ m z) huv).trans
    (hend.symm.trans (u.atOutput z.2))

/-- Different endpoint maps exclude a zero-energy continuation solution. -/
theorem ContinuationStrip.input_eq_output_of_energy_eq_zero
    (u : ContinuationStrip D lower upper input output) (henergy : u.energy = 0) :
    input = output := by
  ext t
  exact (u.atInput t).symm.trans
    (u.map_eq_output_of_energy_eq_zero henergy (chordFinish, t))

/-- With fixed data and endpoint maps there is at most one zero-energy
continuation strip. -/
theorem ContinuationStrip.eq_of_energy_eq_zero
    (u v : ContinuationStrip D lower upper input output)
    (hu : u.energy = 0) (hv : v.energy = 0) : u = v := by
  have hm : u.map = v.map := ContinuousMap.ext fun z ↦
    (u.map_eq_output_of_energy_eq_zero hu z).trans
      (v.map_eq_output_of_energy_eq_zero hv z).symm
  cases u
  cases v
  cases hm
  rfl

/-- Every continuation solution between distinct endpoints has positive
geometric energy. -/
theorem ContinuationStrip.energy_pos_of_input_ne_output
    (u : ContinuationStrip D lower upper input output) (h : input ≠ output) :
    0 < u.energy :=
  lt_of_le_of_ne u.energy_nonneg
    (fun hzero ↦ h (u.input_eq_output_of_energy_eq_zero hzero.symm))

end JainFirst.Floer
