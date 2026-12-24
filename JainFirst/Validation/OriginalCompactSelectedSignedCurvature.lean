module

public import JainFirst.Pairwise.NativeRelativeContinuationCompactCurvature
public import JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
public import JainFirst.Unconditional.MovingTransitionIntegral.Split
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.ContinuationCurvature
import all JainFirst.Floer.StripDomain
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Signed curvature of a long selected compact round trip

The two compact members, their Hilbert parameters and the one relative
parameter are fixed before the neck or map is chosen. Only the elementary
translation of the strip integral is borrowed from the moving-clock proof.
The two endpoint data may differ. No profile or matching assumption is made.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationCurvature

open JainFirst.Analysis JainFirst.Floer JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.MovingTransitionIntegral (recenter signed_translate)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => ℝ × ℝ
local notation "Λ" => HilbertParameters

variable {E : Type} [Fintype E]
  {A B : StripData (sphereProductForm (Dart E))}
  (Qf : CompactContinuationFamily (E := E) A B)
  (Qr : CompactContinuationFamily (E := E) B A) (bf br c : Λ)

/-- The exact signed identity before any restriction to a source window.
On the cut itself the forward translate is already in its constant collar. -/
theorem selectedCompactRelativeData_signed_curvature {T : ℝ} (hT : 1 < T)
    (z : R2) (x : Dart E → UnitSphere) :
    (selectedCompactRelativeData Qf Qr bf br T c).curvature z x =
      (Qf.family.data bf).curvature (z + (T, 0)) x +
      (Qr.family.data br).curvature (z + (-T, 0)) x -
      relativeScale T * ((cylindricalContinuationBetween A B).withDirectionHamiltonian
        (Qf.family.perturbation c)).curvature z x := by
  let D := (selectedCompactRoundTrip Qf Qr bf br).data T
  have hpert : (selectedCompactRelativeData Qf Qr bf br T c).curvature z x =
      D.curvature z x - relativeScale T *
        ((cylindricalContinuationBetween A B).withDirectionHamiltonian
          (Qf.family.perturbation c)).curvature z x :=
    curvature_perturbHamiltonian_direction D (cylindricalContinuationBetween A B)
      (Qf.family.perturbation c) (relativeScale T) z x
  rw [hpert]
  by_cases hz : z.1 < 0
  · have hz' : z.1 < T := by linarith
    have he : (fun w : R2 ↦ D.hamiltonian (w, x)) =ᶠ[𝓝 z]
        (fun w ↦ (Qf.family.data bf).hamiltonian (w + (T, 0), x)) := by
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hz'] with w hw
      rcases w with ⟨s, t⟩
      simpa only [Prod.mk_add_mk, add_zero] using
        (selectedCompactRoundTrip_forward Qf Qr bf br hT.le hw.le t).1 x
    have hout : (z + (-T, 0)).1 ∉ Icc (-1 : ℝ) 1 := by
      intro h
      change -1 ≤ z.1 + -T ∧ z.1 + -T ≤ 1 at h
      linarith [h.1]
    rw [curvature_eq_of_eventually_translated_hamiltonian D (Qf.family.data bf) T z x he,
      (Qr.family.cylindricalEnds br).curvature_eq_zero (z := z + (-T, 0)) hout x, add_zero]
  · have hz' : 1 - T < z.1 := by linarith [le_of_not_gt hz]
    have he : (fun w : R2 ↦ D.hamiltonian (w, x)) =ᶠ[𝓝 z]
        (fun w ↦ (Qr.family.data br).hamiltonian (w + (-T, 0), x)) := by
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hz'] with w hw
      rcases w with ⟨s, t⟩
      simpa only [Prod.mk_add_mk, add_zero, sub_eq_add_neg] using
        (selectedCompactRoundTrip_reverse Qf Qr bf br hT.le hw.le t).1 x
    have hout : (z + (T, 0)).1 ∉ Icc (-1 : ℝ) 1 := by
      intro h
      change -1 ≤ z.1 + T ∧ z.1 + T ≤ 1 at h
      linarith [h.2, le_of_not_gt hz]
    rw [curvature_eq_of_eventually_translated_hamiltonian D (Qr.family.data br) (-T) z x he,
      (Qf.family.cylindricalEnds bf).curvature_eq_zero (z := z + (T, 0)) hout x, zero_add]

/-- No absolute values: the forward member samples the original map at
shift −T and the reverse member at shift +T. The relative term is subtracted. -/
theorem selectedCompactRelativeData_integral_split {T : ℝ} (hT : 1 < T)
    (v : R2 → (Dart E → UnitSphere)) (hv : Continuous v) :
    (∫ z in JainFirst.Floer.openStrip, (selectedCompactRelativeData Qf Qr bf br T c).curvature z (v z)) =
      (∫ z in JainFirst.Floer.openStrip, (Qf.family.data bf).curvature z (recenter v (-T) z)) +
      (∫ z in JainFirst.Floer.openStrip, (Qr.family.data br).curvature z (recenter v T z)) -
      relativeScale T * (∫ z in JainFirst.Floer.openStrip,
        ((cylindricalContinuationBetween A B).withDirectionHamiltonian
          (Qf.family.perturbation c)).curvature z (v z)) := by
  have hf := integrable_curvature_translate _ (Qf.family.cylindricalEnds bf) T v hv
  have hr := integrable_curvature_translate _ (Qr.family.cylindricalEnds br) (-T) v hv
  have hp := integrable_admissible_perturbation_curvature Qf.family c v hv
  have hi : IntegrableOn (fun z ↦ (Qf.family.data bf).curvature (z + (T, 0)) (v z) +
      (Qr.family.data br).curvature (z + (-T, 0)) (v z)) JainFirst.Floer.openStrip := hf.add hr
  simp only [selectedCompactRelativeData_signed_curvature Qf Qr bf br c hT]
  rw [integral_sub hi (hp.const_mul (relativeScale T)), integral_add hf hr,
    integral_const_mul, signed_translate, signed_translate, neg_neg]

/-- At the same fixed relative parameter the difference from the two
signed windows vanishes without even assuming convergence of the maps. -/
theorem selectedCompactRelativeData_window_defect_tendsto_zero
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (v : ℕ → R2 → (Dart E → UnitSphere)) (hv : ∀ n, Continuous (v n)) :
    Tendsto (fun n ↦
      (∫ z in JainFirst.Floer.openStrip, (selectedCompactRelativeData Qf Qr bf br (T n) c).curvature z (v n z)) -
      ((∫ z in JainFirst.Floer.openStrip, (Qf.family.data bf).curvature z (recenter (v n) (-(T n)) z)) +
       (∫ z in JainFirst.Floer.openStrip, (Qr.family.data br).curvature z (recenter (v n) (T n) z))))
      atTop (𝓝 0) := by
  let : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : Vec3) 1)
  obtain ⟨B₀, B₁, _, _, hcost⟩ :=
    exists_admissible_perturbation_curvature_cost_bound Qf.family isCompact_univ
  have hbound := (tendsto_relativeScale_zero.comp hT).mul
    (tendsto_const_nhds (x := B₀ + B₁ * ‖c‖))
  rw [zero_mul] at hbound
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound)
  filter_upwards [hT.eventually (eventually_gt_atTop (1 : ℝ))] with n hn
  rw [sub_zero, selectedCompactRelativeData_integral_split Qf Qr bf br c hn (v n) (hv n),
    sub_right_comm, sub_self, zero_sub, norm_neg, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (relativeScale_nonneg (T n))]
  exact mul_le_mul_of_nonneg_left
    ((abs_integral_le_integral_abs (μ := (volume : Measure R2).restrict JainFirst.Floer.openStrip)
      (f := fun z ↦ ((cylindricalContinuationBetween A B).withDirectionHamiltonian
        (Qf.family.perturbation c)).curvature z (v n z))).trans
      (hcost c (v n) (hv n) (fun _ _ ↦ mem_univ _))) (relativeScale_nonneg (T n))

end JainFirst.Pairwise.NativeRelativeContinuationCurvature

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationCurvature.selectedCompactRelativeData_signed_curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeRelativeContinuationCurvature.selectedCompactRelativeData_signed_curvature

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationCurvature.selectedCompactRelativeData_integral_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeRelativeContinuationCurvature.selectedCompactRelativeData_integral_split

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationCurvature.selectedCompactRelativeData_window_defect_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeRelativeContinuationCurvature.selectedCompactRelativeData_window_defect_tendsto_zero
