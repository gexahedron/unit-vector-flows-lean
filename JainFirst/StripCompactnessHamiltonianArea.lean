module

public import JainFirst.StripCompactnessHamiltonianEnergy
public import JainFirst.StripEnergyClass
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import all JainFirst.Floer.Strip
import all JainFirst.StripEnergyClass
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Hamiltonian correction to strip area

The native strip density agrees with the intrinsic Floer density. Its finite
rectangle energy is symplectic area plus the Hamiltonian integrals on the two
vertical edges. The rectangles lie inside the open strip, so no extension across
a Lagrangian boundary is required. Exhausting rectangles recover the actual
finite geometric energy, including for time-dependent target structures.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- The native geometric density is the intrinsic density for `H(t) dt`. This
identity holds pointwise, independently of the strip equation. -/
theorem Strip.density_eq_intrinsic_floerEnergyDensity (u : Strip D input output)
    (z : ℝ × ℝ) :
    stripDensity D u.map z = form.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w x ↦ D.hamiltonian (w.2, x)) (stripMap u.map) z := by
  rw [SmoothTwoForm.floerEnergyDensity_def,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineReal,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineImag]
  simp only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
    stdComplexLineReal_eq,
    stdComplexLineImag_eq, stripDensity, stripTimeDerivative]

private theorem contMDiff_cylindrical_hamiltonian :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : (ℝ × ℝ) × M ↦ D.hamiltonian (p.1.2, p.2)) := by
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
    contMDiff_iff_contDiff.mpr contDiff_snd
  exact D.hamiltonian.contMDiff.comp
    ((hs.comp contMDiff_fst).prodMk contMDiff_snd)

private theorem cylindrical_curvature_zero (z : ℝ × ℝ) (x : M) :
    form.hamiltonianCurvature (fun _ _ ↦ 0) (fun w y ↦ D.hamiltonian (w.2, y)) z x = 0 :=
  form.hamiltonianCurvature_cylindrical (fun t y ↦ D.hamiltonian (t, y)) z x

set_option backward.isDefEq.respectTransparency false in
private theorem areaDensity_eq_intrinsic (u : Strip D input output)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripSymplecticAreaDensity form (stripMap u.map) z =
      form.eval₂ (stripMap u.map z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (0, 1)) := by
  have hS : (univ ×ˢ Icc (0 : ℝ) 1) ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ h ↦ ⟨mem_univ _, Ioo_subset_Icc_self h⟩)
  have hm := mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)
    (f := stripMap u.map) hS
  rw [stripSymplecticAreaDensity, SmoothBundleForm.eval₂_apply]
  exact congrArg (fun A : (ℝ × ℝ) →L[ℝ] TangentSpace I (stripMap u.map z) ↦
    form.val (stripMap u.map z) ![A (1, 0), A (0, 1)]) hm

variable [FiniteDimensional ℝ E]

set_option backward.isDefEq.respectTransparency false in
/-- The Hamiltonian correction has a plus sign: the geometric density is the
symplectic area density plus the length derivative of `H(t,u(s,t))`. -/
theorem Strip.density_eq_area_add_hamiltonian_derivative (hω : form.IsNondegenerate)
    (u : Strip D input output) {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripDensity D u.map z = stripSymplecticAreaDensity form (stripMap u.map) z +
      fderiv ℝ (fun w ↦ D.hamiltonian (w.2, stripMap u.map w)) z (1, 0) := by
  have hsm := u.smooth.mono (show openStrip ⊆ closedStrip from
    fun _ h ↦ Ioo_subset_Icc_self h)
  have hu := (hsm.contMDiffAt ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hKt := ((contMDiff_cylindrical_hamiltonian (D := D)).mdifferentiable
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)).mdifferentiableAt (x := (z, stripMap u.map z))
  have h := hω.floerEnergyDensity_eq
    (Ks := fun _ _ ↦ 0) (Kt := fun w x ↦ D.hamiltonian (w.2, x)) hu
    mdifferentiableAt_const hKt
  rw [← u.density_eq_intrinsic_floerEnergyDensity,
    cylindrical_curvature_zero (D := D)] at h
  have hzero : fderiv ℝ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) z = 0 :=
    fderiv_const_apply (𝕜 := ℝ) (x := z) (0 : ℝ)
  rw [hzero, zero_apply, sub_zero] at h
  simpa only [stdComplexLineReal_eq, stdComplexLineImag_eq, sub_zero,
    ← areaDensity_eq_intrinsic u hz] using h

set_option backward.isDefEq.respectTransparency false in
/-- On every finite interior rectangle, geometric energy is symplectic area plus
the difference of the Hamiltonian integrals at its two length cuts. The structure
`J_t` and the Hamiltonian are unrestricted beyond the native `StripData` fields. -/
theorem Strip.integral_density_eq_area_add_hamiltonian_boundary
    (hω : form.IsNondegenerate) (u : Strip D input output)
    {a b c d : ℝ} (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) (hd : d < 1) :
    (∫ z in Icc (a, c) (b, d), stripDensity D u.map z) =
      (∫ z in Icc (a, c) (b, d), stripSymplecticAreaDensity form (stripMap u.map) z) +
        ((∫ t in c..d, D.hamiltonian (t, stripMap u.map (b, t))) -
          ∫ t in c..d, D.hamiltonian (t, stripMap u.map (a, t))) := by
  have hsub : Icc (a, c) (b, d) ⊆ openStrip :=
    fun z hz ↦ ⟨hc.trans_le hz.1.2, hz.2.2.trans_lt hd⟩
  have hsm := (u.smooth.mono (show openStrip ⊆ closedStrip from
    fun _ h ↦ Ioo_subset_Icc_self h)).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hE : IntegrableOn (form.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w x ↦ D.hamiltonian (w.2, x)) (stripMap u.map)) (Icc (a, c) (b, d)) := by
    exact (u.finiteEnergy.mono_set hsub).congr_fun
      (fun z _ ↦ u.density_eq_intrinsic_floerEnergyDensity z) measurableSet_Icc
  have hKt : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
      (fun p : (ℝ × ℝ) × M ↦ D.hamiltonian (p.1.2, p.2)) (openStrip ×ˢ univ) :=
    ((contMDiff_cylindrical_hamiltonian (D := D)).of_le (by simp)).contMDiffOn
  have h := hω.integral_floerEnergyDensity
    (Ks := fun _ _ ↦ 0) (Kt := fun w x ↦ D.hamiltonian (w.2, x))
    (isOpen_Ioo.preimage continuous_snd) hsm contMDiffOn_const hKt
    (show (a, c) ≤ (b, d) from ⟨hab, hcd⟩) hsub hE
    (by
      simpa only [cylindrical_curvature_zero (D := D)] using
        (integrableOn_zero : IntegrableOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (Icc (a, c) (b, d))))
  have harea : (∫ z in Icc (a, c) (b, d),
      form.eval₂ (stripMap u.map z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (0, 1))) =
        ∫ z in Icc (a, c) (b, d), stripSymplecticAreaDensity form (stripMap u.map) z :=
    setIntegral_congr_fun measurableSet_Icc
      (fun z hz ↦ (areaDensity_eq_intrinsic u (hsub hz)).symm)
  simpa only [← u.density_eq_intrinsic_floerEnergyDensity,
    cylindrical_curvature_zero (D := D), integral_zero,
    intervalIntegral.integral_zero, zero_add, sub_zero, stdComplexLineReal_eq,
    stdComplexLineImag_eq, harea] using h

omit [FiniteDimensional ℝ E] in
/-- Arbitrary interior rectangles exhausting both ends and both boundary sides
recover the actual strip energy. No monotonicity of the cutoff sequences is needed. -/
theorem Strip.tendsto_integral_density_rectangles (u : Strip D input output)
    {a b c d : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1))
    (hcpos : ∀ n, 0 < c n) (hdlt : ∀ n, d n < 1) :
    Tendsto (fun n ↦ ∫ z in Icc (a n, c n) (b n, d n), stripDensity D u.map z)
      atTop (𝓝 u.energy) := by
  have hsub (n : ℕ) : Icc (a n, c n) (b n, d n) ⊆ openStrip :=
    fun z hz ↦ ⟨(hcpos n).trans_le hz.1.2, hz.2.2.trans_lt (hdlt n)⟩
  have hcov : AECover ((volume : Measure (ℝ × ℝ)).restrict openStrip) atTop
      (fun n ↦ Icc (a n, c n) (b n, d n)) := by
    refine ⟨ae_restrict_of_forall_mem (isOpen_Ioo.preimage continuous_snd).measurableSet
      (fun z hz ↦ ?_), fun _ ↦ measurableSet_Icc⟩
    filter_upwards [ha.eventually (eventually_le_atBot z.1),
      hb.eventually (eventually_ge_atTop z.1), hc.eventually (gt_mem_nhds hz.1),
      hd.eventually (lt_mem_nhds hz.2)] with n han hbn hcn hdn
    exact ⟨⟨han, hcn.le⟩, ⟨hbn, hdn.le⟩⟩
  have hlim := hcov.integral_tendsto_of_countably_generated u.finiteEnergy
  simpa only [Measure.restrict_restrict_of_subset (hsub _), Strip.energy] using hlim

end JainFirst.Floer
