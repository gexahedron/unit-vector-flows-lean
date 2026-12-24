module

public import JainFirst.Pairwise.NativeRelativeContinuationCompactCurvature
public import JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
public import JainFirst.Pairwise.NativeRelativeContinuationEndIntegralBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The ordered analytic correction of the same selected compact relative family

The selected forward/reverse members and the full original endpoint paths
remain explicit. A bound is chosen before the neck, the relative parameter in
its prescribed norm ball, and the actual native strip. No geometric area or
class comparison is assumed here.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationCurvature

open JainFirst.Analysis JainFirst.Floer JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "R2" => ℝ × ℝ
local notation "Λ" => HilbertParameters

section Selected

variable {E : Type} [Fintype E]
  {A B : StripData (sphereProductForm (Dart E))}

/-- The same compact relative family has one affine curvature bound in
its relative parameter, uniform over every neck and every continuous map. -/
theorem selectedCompactRelativeData_curvature_cost_bound
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A) (bf br : Λ) :
    ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ ∀ (T : ℝ), 0 ≤ T →
      ∀ (c : Λ) (v : R2 → (Dart E → UnitSphere)), Continuous v →
      (∫ z in openStrip,
        |(selectedCompactRelativeData Qf Qr bf br T c).curvature z (v z)|) ≤
        B₀ + B₁ * ‖c‖ := by
  let : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : Vec3) 1)
  obtain ⟨Bbase, hBbase, hbase⟩ := exists_compactRoundTrip_curvature_cost_bound A B
    (Qf.family.data bf) (Qr.family.data br)
    (Qf.family.exact_negative bf) (Qf.family.exact_positive bf)
    (Qr.family.exact_negative br) (Qr.family.exact_positive br) isCompact_univ
  obtain ⟨B₀, B₁, hB₀, hB₁, hpert⟩ :=
    exists_admissible_perturbation_curvature_cost_bound Qf.family isCompact_univ
  refine ⟨Bbase + B₀, B₁, add_nonneg hBbase hB₀, hB₁, fun T hT c v hv ↦ ?_⟩
  let D := (selectedCompactRoundTrip Qf Qr bf br).data T
  let K := Qf.family.perturbation c
  let P := (cylindricalContinuationBetween A B).withDirectionHamiltonian K
  have hcurv (z : R2) (x : (Dart E → UnitSphere)) :
      (selectedCompactRelativeData Qf Qr bf br T c).curvature z x =
        D.curvature z x - relativeScale T * P.curvature z x := by
    exact curvature_perturbHamiltonian_direction D (cylindricalContinuationBetween A B)
      K (relativeScale T) z x
  have hbound (z : R2) :
      |(selectedCompactRelativeData Qf Qr bf br T c).curvature z (v z)| ≤
        |D.curvature z (v z)| + |P.curvature z (v z)| := by
    rw [hcurv]
    calc
      _ ≤ |D.curvature z (v z)| + |relativeScale T * P.curvature z (v z)| := abs_sub _ _
      _ = |D.curvature z (v z)| + relativeScale T * |P.curvature z (v z)| := by
        rw [abs_mul, abs_of_nonneg (relativeScale_nonneg T)]
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) (relativeScale_le_one hT))
  have hIbase := curvature_integrable_of_continuous_map D
    (compactRoundTrip_cylindricalEnds A (Qf.family.data bf) (Qr.family.data br)
      (Qf.family.exact_negative bf) (Qr.family.exact_positive br) hT) v hv
  have hIpert : IntegrableOn (fun z ↦ P.curvature z (v z)) openStrip :=
    integrable_admissible_perturbation_curvature Qf.family c v hv
  have hI : IntegrableOn
      (fun z ↦ (selectedCompactRelativeData Qf Qr bf br T c).curvature z (v z))
      openStrip := by
    have heq : ((fun z ↦ D.curvature z (v z)) -
        (fun z ↦ relativeScale T * P.curvature z (v z))) =
        (fun z ↦ (selectedCompactRelativeData Qf Qr bf br T c).curvature z (v z)) := by
      funext z
      simp only [Pi.sub_apply, hcurv]
    rw [← heq]
    exact hIbase.sub (hIpert.const_mul (relativeScale T))
  have hle : (∫ z in openStrip,
      |(selectedCompactRelativeData Qf Qr bf br T c).curvature z (v z)|) ≤
      (∫ z in openStrip, |D.curvature z (v z)|) +
        ∫ z in openStrip, |P.curvature z (v z)| := by
    rw [← integral_add hIbase.abs hIpert.abs]
    exact integral_mono_ae hI.abs (hIbase.abs.add hIpert.abs) (Eventually.of_forall hbound)
  have hb : (∫ z in openStrip, |D.curvature z (v z)|) ≤ Bbase := by
    simpa only [D, selectedCompactRoundTrip] using hbase T hT v hv (fun _ _ ↦ mem_univ _)
  have hp : (∫ z in openStrip, |P.curvature z (v z)|) ≤ B₀ + B₁ * ‖c‖ :=
    hpert c v hv (fun _ _ ↦ mem_univ _)
  exact hle.trans (by linarith only [hb, hp])

/-- These are the literal endpoint Hamiltonians of the same selected
relative datum at every nonnegative neck and every relative parameter. -/
theorem selectedCompactRelativeData_cylindricalEnds
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A) (bf br c : Λ)
    {T : ℝ} (hT : 0 ≤ T) :
    (selectedCompactRelativeData Qf Qr bf br T c).CylindricalEnds (T + 1)
      (fun t x ↦ A.hamiltonian (t, x)) (fun t x ↦ A.hamiltonian (t, x)) := by
  have h := selectedCompactRelativeData_ends Qf Qr bf br c hT
  exact ⟨fun s hs t x ↦ h.1.hamiltonian s (by change s ≤ -T; linarith) t x,
    fun s hs t x ↦ h.2.hamiltonian s hs.le t x⟩

/-- One bound for the ordered analytic correction of every native strip
in the original compact relative family. The constant precedes every neck,
every relative parameter in the prescribed ball and every full pair of ends.
The original selected forward and reverse members are never changed. -/
theorem selectedCompactRelativeData_exists_uniform_correction_bound
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A) (bf br : Λ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ), 0 ≤ T →
      ∀ c ∈ closedBall (0 : Λ) R,
      ∀ {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
        {input output : C(ChordInterval, Dart E → UnitSphere)}
        (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br T c)
          lower upper input output),
      continuationEndIntegral (fun t x ↦ A.hamiltonian (t, x)) input -
        continuationEndIntegral (fun t x ↦ A.hamiltonian (t, x)) output -
        (∫ z in openStrip,
          (selectedCompactRelativeData Qf Qr bf br T c).curvature z (stripMap u.map z)) ≤ C := by
  obtain ⟨B₀, B₁, hB₀, hB₁, hcost⟩ :=
    selectedCompactRelativeData_curvature_cost_bound Qf Qr bf br
  obtain ⟨Bend, hBend, hends⟩ := sphereProduct_exists_uniform_ordered_endIntegral_bound A
  refine ⟨Bend + B₀ + B₁ * R, by positivity, fun T hT c hc lower upper input output u ↦ ?_⟩
  have hc' : ‖c‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hc
  have hu : Continuous (stripMap u.map) := u.continuous_stripMap
  have hcost' := (hcost T hT c (stripMap u.map) hu).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc' hB₁))
  have habs := abs_integral_le_integral_abs
    (f := fun z ↦ (selectedCompactRelativeData Qf Qr bf br T c).curvature z (stripMap u.map z))
    (μ := (volume : Measure R2).restrict openStrip)
  have hnegative := neg_le_abs
    (∫ z in openStrip,
      (selectedCompactRelativeData Qf Qr bf br T c).curvature z (stripMap u.map z))
  have hend := hends input output
  linarith

end Selected


end JainFirst.Pairwise.NativeRelativeContinuationCurvature
