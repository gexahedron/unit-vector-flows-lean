module

public import JainFirst.Pairwise.TrineLocalAction
public import JainFirst.Pairwise.StripHamiltonianTailEnergy
public import JainFirst.Pairwise.StripCapsSmallArea
import all JainFirst.Pairwise.TrineLocalAction
import all JainFirst.Pairwise.StripHamiltonianTailEnergy

/-!
# Nonlinear energy and value decay on the prescribed scalar tails

The tangent equation is the actual balanced equation near a critical trine
chord. Its local action estimate is proved before any solution is selected.
Stokes and finite energy then give exponential energy and square-integrable
value tails. The two normal equations use their original real/imaginary
traces. No weighted membership or assumed end estimate is used.
-/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Pairwise

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "T" => Icc (0 : ℝ) 1
local notation "RLine" => Native.StripAnalysis.scalarStripRealLine

theorem stdComplexSymplecticForm_eq_im_star_mul (z w : ℂ) :
    stdComplexSymplecticForm z w = (star z * w).im := by
  simp only [stdComplexSymplecticForm_apply, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- The native within derivative of a transverse slice is the transverse
component of the original closed-tail within derivative, including its edges. -/
theorem derivWithin_scalarTail_slice {u : ℝ × ℝ → ℂ} {a s t : ℝ}
    (hs : a ≤ s) (ht : t ∈ T) (hu : ContDiffOn ℝ 1 u (Ici a ×ˢ T)) :
    derivWithin (fun r ↦ u (s, r)) T t =
      fderivWithin ℝ u (Ici a ×ˢ T) (s, t) (0, 1) := by
  have hline : HasDerivAt (fun r : ℝ ↦ (s, r)) (0, 1) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hd := (hu.differentiableOn one_ne_zero (s, t) ⟨hs, ht⟩).hasFDerivWithinAt
  exact (hd.comp_hasDerivWithinAt t hline.hasDerivWithinAt
    (fun _ hr ↦ ⟨hs, hr⟩)).derivWithin (uniqueDiffOn_Icc_zero_one t ht)

/-- Smoothness up to the two trace edges extends the original interior
semilinear equation to the whole closed tail. -/
theorem scalarTail_equation_closed_of_interior {F : ℂ → ℂ} (hF : Continuous F)
    {u : ℝ × ℝ → ℂ} {a : ℝ} (hu : ContDiffOn ℝ 1 u (Ici a ×ˢ T))
    (hpde : ∀ z ∈ Ioi a ×ˢ Ioo (0 : ℝ) 1,
      fderivWithin ℝ u (Ici a ×ˢ T) z (1, 0) +
        I * fderivWithin ℝ u (Ici a ×ˢ T) z (0, 1) + F (u z) = 0) :
    ∀ z ∈ Ici a ×ˢ T,
      fderivWithin ℝ u (Ici a ×ˢ T) z (1, 0) +
        I * fderivWithin ℝ u (Ici a ×ˢ T) z (0, 1) + F (u z) = 0 := by
  let D := fderivWithin ℝ u (Ici a ×ˢ T)
  let R (z : ℝ × ℝ) := D z (1, 0) + I * D z (0, 1) + F (u z)
  have hDc : ContinuousOn D (Ici a ×ˢ T) :=
    hu.continuousOn_fderivWithin
      ((uniqueDiffOn_Ici a).prod uniqueDiffOn_Icc_zero_one) le_rfl
  have hRc : ContinuousOn R (Ici a ×ˢ T) :=
    ((hDc.clm_apply continuousOn_const).add
      (continuousOn_const.mul (hDc.clm_apply continuousOn_const))).add
        (hF.comp_continuousOn hu.continuousOn)
  have hsub : Ioi a ×ˢ Ioo (0 : ℝ) 1 ⊆ Ici a ×ˢ T :=
    prod_mono Ioi_subset_Ici_self Ioo_subset_Icc_self
  have hclosure : Ici a ×ˢ T ⊆ closure (Ioi a ×ˢ Ioo (0 : ℝ) 1) := by
    simpa only [closure_prod_eq, closure_Ioi, closure_Ioo zero_ne_one] using
      (Subset.rfl : Ici a ×ˢ T ⊆ Ici a ×ˢ T)
  have hzero : EqOn R (fun _ ↦ 0) (Ioi a ×ˢ Ioo (0 : ℝ) 1) := hpde
  exact hzero.of_subset_closure hRc continuousOn_const hsub hclosure

/-- The two local action conventions agree exactly. Endpoint derivative
representatives do not alter the integral. -/
theorem scalarHamiltonianEndAction_eq_stripHamiltonianSliceAction
    (H : ℂ → ℝ) (v : ℝ → ℂ) :
    scalarHamiltonianEndAction H v =
      stripHamiltonianSliceAction stdComplexSymplecticForm H (H 0) v := by
  rw [scalarHamiltonianEndAction, stripHamiltonianSliceAction,
    stripSliceAction_eq_integral_derivWithin]
  congr 2
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  exact (stdComplexSymplecticForm_eq_im_star_mul _ _).symm

/-- The actual scalar squared longitudinal speed on a closed half-strip. -/
def scalarTailEnergyDensity (u : ℝ × ℝ → ℂ) (a : ℝ) (z : ℝ × ℝ) : ℝ :=
  ‖fderivWithin ℝ u (Ici a ×ˢ T) z (1, 0)‖ ^ 2

/-- The energy and value estimates on the actual original closed tail. -/
def ScalarTailEnergyValueDecay (u : ℝ × ℝ → ℂ) (a δ B : ℝ) : Prop :=
  IntegrableOn (fun z ↦ ‖u z‖ ^ 2) (Ici a ×ˢ T) ∧
    ∀ s ≥ a,
      ((∫ z in Ici s ×ˢ T, scalarTailEnergyDensity u a z) ≤
        (∫ z in Ici a ×ˢ T, scalarTailEnergyDensity u a z) *
          Real.exp (-(2 * δ) * (s - a))) ∧
      ((∫ z in Ici s ×ˢ T, ‖u z‖ ^ 2) ≤
        (B * ∫ z in Ici a ×ˢ T, scalarTailEnergyDensity u a z) *
          Real.exp (-(2 * δ) * (s - a)))

/-- Moving the finite cut does not change any original derivative on the
smaller closed tail, including the derivative at its finite corner. -/
theorem fderivWithin_scalarTail_restrict {u : ℝ × ℝ → ℂ} {a₀ a : ℝ}
    (ha : a₀ ≤ a) (hu : ContDiffOn ℝ 1 u (Ici a₀ ×ˢ T))
    {z : ℝ × ℝ} (hz : z ∈ Ici a ×ˢ T) :
    fderivWithin ℝ u (Ici a ×ˢ T) z = fderivWithin ℝ u (Ici a₀ ×ˢ T) z := by
  have hsub : Ici a ×ˢ T ⊆ Ici a₀ ×ˢ T :=
    prod_mono (Ici_subset_Ici.mpr ha) subset_rfl
  exact fderivWithin_subset hsub
    (((uniqueDiffOn_Ici a).prod uniqueDiffOn_Icc_zero_one) z hz)
    (hu.differentiableOn one_ne_zero z (hsub hz))

private theorem scalarRealLine_isIsotropic :
    stdComplexSymplecticForm.IsIsotropic RLine := by
  apply (isLagrangian_stdComplexSymplecticForm_of_finrank_eq_one ?_).isIsotropic
  exact finrank_span_singleton (one_ne_zero : (1 : ℂ) ≠ 0)

private theorem scalarImaginaryLine_isIsotropic :
    stdComplexSymplecticForm.IsIsotropic (Submodule.span ℝ {I}) := by
  exact (isLagrangian_stdComplexSymplecticForm_of_finrank_eq_one
    (finrank_span_singleton I_ne_zero)).isIsotropic

/-- The scalar equation converts its proved path estimates into actual
energy and value decay. The hypotheses here are local coercive action bounds;
the trine and normal wrappers below discharge them from their coefficients. -/
theorem scalarTail_energy_value_decay_of_sliceBounds
    {F : ℂ → ℂ} {H : ℂ → ℝ} {L₀ L₁ : Submodule ℝ ℂ} {B C a : ℝ}
    {u : ℝ × ℝ → ℂ} (hB : 0 ≤ B) (hC : 0 < C)
    (hH : ContDiff ℝ 1 H) (hu : ContDiffOn ℝ 2 u (Ici a ×ˢ T))
    (hL₀ : stdComplexSymplecticForm.IsIsotropic L₀)
    (hL₁ : stdComplexSymplecticForm.IsIsotropic L₁)
    (hlow : ∀ s ≥ a, u (s, 0) ∈ L₀) (hupp : ∀ s ≥ a, u (s, 1) ∈ L₁)
    (hpde : ∀ z ∈ Ici a ×ˢ T,
      fderivWithin ℝ u (Ici a ×ˢ T) z (1, 0) +
        I * fderivWithin ℝ u (Ici a ×ˢ T) z (0, 1) + F (u z) = 0)
    (henergy : ∀ z ds dt : ℂ, ds + I * dt + F z = 0 →
      ‖ds‖ ^ 2 = stdComplexSymplecticForm ds dt + fderiv ℝ H z ds)
    (hei : IntegrableOn (scalarTailEnergyDensity u a) (Ici a ×ˢ T))
    (hslice : ∀ s ≥ a,
      ((∫ t in T, ‖u (s, t)‖ ^ 2) ≤
        B * ∫ t in T, ‖scalarNonlinearEndResidual F (fun t ↦ u (s, t)) t‖ ^ 2) ∧
      |scalarHamiltonianEndAction H (fun t ↦ u (s, t))| ≤
        C * ∫ t in T, ‖scalarNonlinearEndResidual F (fun t ↦ u (s, t)) t‖ ^ 2) :
    IntegrableOn (fun z ↦ ‖u z‖ ^ 2) (Ici a ×ˢ T) ∧
      ∀ s ≥ a,
        ((∫ z in Ici s ×ˢ T, scalarTailEnergyDensity u a z) ≤
          (∫ z in Ici a ×ˢ T, scalarTailEnergyDensity u a z) *
            Real.exp (-(2 * (2 * C)⁻¹) * (s - a))) ∧
        ((∫ z in Ici s ×ˢ T, ‖u z‖ ^ 2) ≤
          (B * ∫ z in Ici a ×ˢ T, scalarTailEnergyDensity u a z) *
            Real.exp (-(2 * (2 * C)⁻¹) * (s - a))) := by
  let Q := Ici a ×ˢ T
  let D := fderivWithin ℝ u Q
  let e := scalarTailEnergyDensity u a
  have hQ : UniqueDiffOn ℝ Q :=
    (uniqueDiffOn_Ici a).prod uniqueDiffOn_Icc_zero_one
  have hres (s : ℝ) (hs : a ≤ s) (t : ℝ) (ht : t ∈ T) :
      scalarNonlinearEndResidual F (fun t ↦ u (s, t)) t = -D (s, t) (1, 0) := by
    rw [scalarNonlinearEndResidual,
      derivWithin_scalarTail_slice hs ht (hu.of_le (by norm_num))]
    exact eq_neg_of_add_eq_zero_right (by
      simpa only [D, Q, add_assoc] using hpde (s, t) ⟨hs, ht⟩)
  have hresInt (s : ℝ) (hs : a ≤ s) :
      (∫ t in T, ‖scalarNonlinearEndResidual F (fun t ↦ u (s, t)) t‖ ^ 2) =
        ∫ t in T, e (s, t) := by
    exact setIntegral_congr_fun measurableSet_Icc (fun t ht ↦ by
      rw [hres s hs t ht, norm_neg]
      rfl)
  have he : ∀ z ∈ Q, e z =
      stripHamiltonianTailDensity stdComplexSymplecticForm H u a z := by
    intro z hz
    have hdH := (hH.differentiable one_ne_zero (u z)).hasFDerivAt.comp_hasFDerivWithinAt z
      (hu.differentiableOn (by norm_num) z hz).hasFDerivWithinAt
    have hcomp := hdH.fderivWithin (hQ z hz)
    have hcomp' := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (1, 0)) hcomp
    change fderivWithin ℝ (H ∘ u) Q z (1, 0) = fderiv ℝ H (u z) (D z (1, 0)) at hcomp'
    change ‖D z (1, 0)‖ ^ 2 =
      stdComplexSymplecticForm (D z (1, 0)) (D z (0, 1)) +
        fderivWithin ℝ (H ∘ u) Q z (1, 0)
    rw [hcomp']
    exact henergy (u z) (D z (1, 0)) (D z (0, 1)) (hpde z hz)
  have hδ : 0 < (2 * C)⁻¹ := inv_pos.mpr (mul_pos two_pos hC)
  have hcoeff : (2 * (2 * C)⁻¹)⁻¹ = C := by
    field_simp [hC.ne']
  have hvalue (s : ℝ) (hs : a ≤ s) :
      (∫ t in T, ‖u (s, t)‖ ^ 2) ≤ B * ∫ t in T, e (s, t) := by
    rw [← hresInt s hs]
    exact (hslice s hs).1
  have haction (s : ℝ) (hs : a ≤ s) :
      |stripHamiltonianSliceAction stdComplexSymplecticForm H (H 0) (fun t ↦ u (s, t))| ≤
        (2 * (2 * C)⁻¹)⁻¹ * ∫ t in T, e (s, t) := by
    rw [hcoeff, ← scalarHamiltonianEndAction_eq_stripHamiltonianSliceAction, ← hresInt s hs]
    exact (hslice s hs).2
  have htail := stripHamiltonian_energyTail_eq_action_and_le_exp hδ hu hH hL₀ hL₁
    hlow hupp hei he haction
  have hdecay (s : ℝ) (hs : a ≤ s) :
      (∫ z in Ici s ×ˢ T, e z) ≤ (∫ z in Ici a ×ˢ T, e z) *
        Real.exp (-(2 * (2 * C)⁻¹) * (s - a)) := (htail s hs).2
  obtain ⟨hvi, hve⟩ := stripTail_valueSq_integrable_and_le_exp_of_sliceBound
    hu.continuousOn hB hei (fun z hz ↦ sq_nonneg _) hvalue hdecay
  exact ⟨hvi, fun s hs ↦ ⟨hdecay s hs, hve s hs⟩⟩

/-- The two original normal blocks have one positive energy/value rate
before the actual normal solution or its initial cut is chosen. -/
theorem exists_scalarNormalEnd_positiveTail_decay :
    ∃ δ > (0 : ℝ), ∃ B > (0 : ℝ), ∀ (a : ℝ) (u : ℝ × ℝ → ℂ),
      ContDiffOn ℝ 2 u (Ici a ×ˢ T) →
      (∀ s ≥ a, u (s, 0) ∈ RLine) →
      (∀ s ≥ a, u (s, 1) ∈ Submodule.span ℝ {I}) →
      (∀ z ∈ Ici a ×ˢ T,
        fderivWithin ℝ u (Ici a ×ˢ T) z (1, 0) +
          I * fderivWithin ℝ u (Ici a ×ˢ T) z (0, 1) = 0) →
      IntegrableOn (scalarTailEnergyDensity u a) (Ici a ×ˢ T) →
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2) (Ici a ×ˢ T) ∧
        ∀ s ≥ a,
          ((∫ z in Ici s ×ˢ T, scalarTailEnergyDensity u a z) ≤
            (∫ z in Ici a ×ˢ T, scalarTailEnergyDensity u a z) *
              Real.exp (-(2 * δ) * (s - a))) ∧
          ((∫ z in Ici s ×ˢ T, ‖u z‖ ^ 2) ≤
            (B * ∫ z in Ici a ×ˢ T, scalarTailEnergyDensity u a z) *
              Real.exp (-(2 * δ) * (s - a))) := by
  obtain ⟨B, hB, C, hC, hlocal⟩ := exists_scalarNormalEnd_actionEstimate
  refine ⟨(2 * C)⁻¹, inv_pos.mpr (mul_pos two_pos hC), B, hB, ?_⟩
  intro a u hu hlow hupp hpde hei
  apply scalarTail_energy_value_decay_of_sliceBounds (F := fun _ ↦ 0) (H := fun _ ↦ 0)
    hB.le hC contDiff_const hu scalarRealLine_isIsotropic scalarImaginaryLine_isIsotropic
    hlow hupp (fun z hz ↦ by simpa only [add_zero] using hpde z hz) ?_ hei
  · intro s hs
    exact hlocal (fun t ↦ u (s, t))
      ((hu.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ ht ↦ ⟨hs, ht⟩)) (hlow s hs) (hupp s hs)
  · intro z ds dt heq
    have hr := congrArg Complex.re heq
    have hi := congrArg Complex.im heq
    rw [fderiv_const_apply, zero_apply, add_zero, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      Complex.zero_re, Complex.zero_im, add_zero] at hr hi
    have hdtim : dt.im = ds.re := by linarith only [hr]
    have hdtre : dt.re = -ds.im := by linarith only [hi]
    simp only [Complex.normSq_apply, stdComplexSymplecticForm_apply]
    rw [hdtim, hdtre]
    ring

end JainFirst.Pairwise

namespace JainFirst.Pairwise.TrineAmbient

open JainFirst.Pairwise

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "T" => Icc (0 : ℝ) 1
local notation "RLine" => Native.StripAnalysis.scalarStripRealLine

/-- One positive radius and rate, chosen before the actual solution or its
entry cut, give nonlinear tangent energy and value-tail decay. -/
theorem exists_trineScalarEnd_positiveTail_decay {ε : ℝ}
    (hε : 0 < ε) (hπ : 2 * ε ≤ Real.pi) (input : Bool) :
    ∃ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ (a : ℝ) (u : ℝ × ℝ → ℂ),
        ContDiffOn ℝ 2 u (Ici a ×ˢ T) →
        (∀ s ≥ a, u (s, 0) ∈ RLine) → (∀ s ≥ a, u (s, 1) ∈ RLine) →
        (∀ z ∈ Ici a ×ˢ T, ‖u z‖ ≤ r) →
        (∀ z ∈ Ici a ×ˢ T,
          fderivWithin ℝ u (Ici a ×ˢ T) z (1, 0) +
            I * fderivWithin ℝ u (Ici a ×ˢ T) z (0, 1) +
              trineScalarEndForce ε (trineConstantAngle input) (u z) = 0) →
        IntegrableOn (scalarTailEnergyDensity u a) (Ici a ×ˢ T) →
        IntegrableOn (fun z ↦ ‖u z‖ ^ 2) (Ici a ×ˢ T) ∧
          ∀ s ≥ a,
            ((∫ z in Ici s ×ˢ T, scalarTailEnergyDensity u a z) ≤
              (∫ z in Ici a ×ˢ T, scalarTailEnergyDensity u a z) *
                Real.exp (-(2 * δ) * (s - a))) ∧
            ((∫ z in Ici s ×ˢ T, ‖u z‖ ^ 2) ≤
              (B * ∫ z in Ici a ×ˢ T, scalarTailEnergyDensity u a z) *
                Real.exp (-(2 * δ) * (s - a))) := by
  obtain ⟨r, hr, B, hB, C, hC, hlocal⟩ := exists_trineScalarEnd_actionEstimate hε hπ input
  refine ⟨r, hr, (2 * C)⁻¹, inv_pos.mpr (mul_pos two_pos hC), B, hB, ?_⟩
  intro a u hu hlow hupp hsmall hpde hei
  let q := trineConstantAngle input
  apply scalarTail_energy_value_decay_of_sliceBounds hB.le hC
    ((contDiff_trineScalarEndHamiltonian ε q).of_le (by simp)) hu
    scalarRealLine_isIsotropic scalarRealLine_isIsotropic hlow hupp hpde ?_ hei
  · intro s hs
    exact hlocal (fun t ↦ u (s, t))
      ((hu.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ ht ↦ ⟨hs, ht⟩)) (hlow s hs) (hupp s hs)
      (fun t ht ↦ hsmall (s, t) ⟨hs, ht⟩)
  · intro z ds dt heq
    rw [stdComplexSymplecticForm_eq_im_star_mul]
    exact trineScalarEnd_energy_identity ε q z ds dt heq

/-- Uniform convergence of the actual tangent values, finite energy and the
nonlinear equation produce an actual later entry cut with exponential energy
and value decay. The positive rate and comparison constant precede the strip. -/
theorem exists_trineScalarEnd_eventually_positiveTail_decay {ε : ℝ}
    (hε : 0 < ε) (hπ : 2 * ε ≤ Real.pi) (input : Bool) :
    ∃ δ > (0 : ℝ), ∃ B > (0 : ℝ), ∀ (a₀ : ℝ) (u : ℝ × ℝ → ℂ),
      ContDiffOn ℝ 2 u (Ici a₀ ×ˢ T) →
      (∀ s ≥ a₀, u (s, 0) ∈ RLine) → (∀ s ≥ a₀, u (s, 1) ∈ RLine) →
      (∀ r > (0 : ℝ), ∀ᶠ s in atTop, ∀ t ∈ T, ‖u (s, t)‖ ≤ r) →
      (∀ z ∈ Ici a₀ ×ˢ T,
        fderivWithin ℝ u (Ici a₀ ×ˢ T) z (1, 0) +
          I * fderivWithin ℝ u (Ici a₀ ×ˢ T) z (0, 1) +
            trineScalarEndForce ε (trineConstantAngle input) (u z) = 0) →
      IntegrableOn (scalarTailEnergyDensity u a₀) (Ici a₀ ×ˢ T) →
      ∃ a ≥ a₀, ScalarTailEnergyValueDecay u a δ B := by
  obtain ⟨r, hr, δ, hδ, B, hB, hdecay⟩ :=
    exists_trineScalarEnd_positiveTail_decay hε hπ input
  refine ⟨δ, hδ, B, hB, ?_⟩
  intro a₀ u hu hlow hupp hlim hpde hei
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hlim r hr)
  let a := max a₀ b
  have ha : a₀ ≤ a := le_max_left _ _
  have hab : b ≤ a := le_max_right _ _
  have hsub : Ici a ×ˢ T ⊆ Ici a₀ ×ˢ T :=
    prod_mono (Ici_subset_Ici.mpr ha) subset_rfl
  have hD (z : ℝ × ℝ) (hz : z ∈ Ici a ×ˢ T) :
      fderivWithin ℝ u (Ici a ×ˢ T) z = fderivWithin ℝ u (Ici a₀ ×ˢ T) z :=
    fderivWithin_scalarTail_restrict ha (hu.of_le (by norm_num)) hz
  have hei' : IntegrableOn (scalarTailEnergyDensity u a) (Ici a ×ˢ T) := by
    apply (hei.mono_set hsub).congr_fun ?_ (measurableSet_Ici.prod measurableSet_Icc)
    intro z hz
    unfold scalarTailEnergyDensity
    rw [hD z hz]
  refine ⟨a, ha, ?_⟩
  apply hdecay a u (hu.mono hsub)
    (fun s hs ↦ hlow s (ha.trans hs)) (fun s hs ↦ hupp s (ha.trans hs))
    (fun z hz ↦ hb z.1 (hab.trans hz.1) z.2 hz.2) ?_ hei'
  intro z hz
  rw [hD z hz]
  exact hpde z (hsub hz)

end JainFirst.Pairwise.TrineAmbient
