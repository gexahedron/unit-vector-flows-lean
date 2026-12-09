module

public import JainFirst.Floer.MinimalDiscTrineLocalRegularity
public import JainFirst.PaperFaithful.Pearl2.DiscParametricPhysicalEquation
import all JainFirst.DiscLinearization
import all JainFirst.DiscSobolev

/-!
# Physical interpretation of actual nearby trine disc regularity

The changing coefficient is constructed from the actual coordinate complex
structure, not supplied as an abstract operator. In a constructed native trine
boundary chart its state derivative is onto Fredholm of index five nearby.
Every zero has exactly the physical continuous representative and boundary
condition. Global chart coverage and smooth source quotients remain separate.
-/

public noncomputable section

open Complex Filter Function Metric Module Set TauCeti Topology
open JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3500000

private local instance : Module ℝ TrineComplexCoordinates :=
  Module.restrictScalars ℝ ℂ TrineComplexCoordinates

private local instance : NormedSpace ℝ TrineComplexCoordinates :=
  NormedSpace.restrictScalars ℝ ℂ TrineComplexCoordinates

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- Actual physical variable-structure weak zeros, in the constructed native
boundary chart, have onto Fredholm state derivatives of index five nearby.
This conclusion does not assume regularity or Fredholmness of perturbed states.
The zero's physical closed-disc representative retains the literal nonlinear
trine boundary condition. -/
theorem exists_trinePhysicalChart_regular_nearby (hq : 2 < q) (i : Fin 3)
    (J : T × TrineComplexCoordinates → TrineComplexCoordinates →L[ℝ] TrineComplexCoordinates)
    (hJ : ContDiff ℝ 1 J)
    (hJ₀ : ∀ x, J (0, x) = standardComplexEndomorphism) :
    ∃ e : OpenPartialHomeomorph (NativeTrineDiscDomain hq i)
      (boundaryMapSet hq (triangleChartLagrangian i)),
      0 ∈ e.source ∧ e 0 = triangleBoundaryDisc hq i ∧
      ∀ᶠ v in 𝓝 ((0 : T), (0 : NativeTrineDiscDomain hq i)),
        v.2 ∈ e.source ∧
        let A := discStructureCorrection J
        let hA := discStructureCorrection_contDiff J hJ
        let D := trineWeakStateLinearization hq i e A hA.continuous v
        D.IsFredholm ∧ Surjective D ∧ D.index = 5 ∧
        (parametricDiscDbar hq A hA.continuous (v.1, (e v.2).val) = 0 →
          ∃ f : ℂ → TrineComplexCoordinates,
            (∀ z : closedBall (0 : ℂ) 1, representativeL hq (e v.2).val z = f z) ∧
            (∀ w : Circle, f w ∈ triangleChartLagrangian i) ∧
            IsWeakCauchyRiemannOn q (closedBall (0 : ℂ) 1)
              (fun _ x ↦ J (v.1, x)) (fun _ _ ↦ 0) f) := by
  let A := discStructureCorrection J
  have hA : ContDiff ℝ 1 A := discStructureCorrection_contDiff J hJ
  have hA₀ : ∀ x, A (0, x) = 0 := discStructureCorrection_zero J hJ₀
  obtain ⟨e, h0, he, hreg⟩ := exists_trineWeakChart_regular_nearby hq i A hA hA₀
  refine ⟨e, h0, he, ?_⟩
  have hsource : ∀ᶠ v in 𝓝 ((0 : T), (0 : NativeTrineDiscDomain hq i)),
      v.2 ∈ e.source := continuousAt_snd.preimage_mem_nhds (e.open_source.mem_nhds h0)
  filter_upwards [hreg, hsource] with v hv hs
  refine ⟨hs, hv.1, hv.2.1, hv.2.2, ?_⟩
  intro hz
  obtain ⟨f, hrep, hw⟩ := exists_weakClosedDisc_of_parametricCR_zero hq v.1 (e v.2).val J hJ hz
  refine ⟨f, hrep, ?_, hw⟩
  intro w
  have hb : representativeL hq (e v.2).val (circleInclusion w) ∈ triangleChartLagrangian i :=
    (e v.2).property w
  simpa only [hrep, circleInclusion] using hb

end JainFirst.PaperFaithful.Pearl2
