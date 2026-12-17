module

public import JainFirst.Floer.RoundDiscMarkedLocalGerm

/-! The physical evaluation chart on the local actual marked weak-zero slice. -/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev JainFirst.NativeInterface.V2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 2500000

local notation "V" => TrineComplexCoordinates
local notation "K" => closedBall (0 : ℂ) 1
local notation "R" => TrineSplitPlane

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The actual marked weak zero set is locally parametrized by physical
boundary evaluation. The chart’s inverse is continuous in the exact weak
Sobolev graph, and its values retain the entire normalized marked maps. -/
theorem exists_roundTrineDiscMarkedPhysicalReturnChart (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (e : RoundTrineDiscBoundaryChart hq i)
    (he₀ : 0 ∈ e.source) (he : e 0 = triangleBoundaryDisc hq i)
    (hFlat : ∀ x ∈ e.source, roundTrineDiscFlattenedGraph hq i (e x).val = x.val) :
    ∃ (hzero : triangleDiscNonlinearDbar hq i e 0 = 0)
      (J : OpenPartialHomeomorph (RoundTrineDiscMarkedWeakZero hq i e) triangle),
      let z₀ : RoundTrineDiscMarkedWeakZero hq i e := ⟨0, hzero⟩
      z₀ ∈ J.source ∧ J z₀ = roundTrineReferenceEvaluation i g ∧
      ∀ ξ ∈ J.source, ξ.val.val ∈ e.source ∧
        MapsTo (triangleClassMarkedSection i (J ξ)).map.val closedDisc (trineRotatedAffineChart i g).source ∧
        ∀ z : K, representativeL hq (e ξ.val.val).val z =
          trineRotatedAffineChart i g ((triangleClassMarkedSection i (J ξ)).map.val z) := by
  have hCarrier := @exists_roundTrineDiscMarkedReturnCarrier q ‹Fact (1 ≤ (q : ℝ≥0∞))› hq i g e he₀ he hFlat
  rcases hCarrier with ⟨hzero, U, A, solve, hU, hU₀, hS, hInj, hRead⟩
  let Z := RoundTrineDiscMarkedWeakZero hq i e
  let z₀ : Z := ⟨0, hzero⟩
  let ψ := trineRotatedAffineChart i g
  let F : Z → triangle := roundTrineMarkedPhysicalEval hq i g e
  let Rphys := roundTrineMarkedPhysicalRead i g
  let P (p : triangle) (x : Z) :=
    MapsTo (triangleClassMarkedSection i p).map.val closedDisc ψ.source ∧
      ∀ z : K, representativeL hq (e x.val.val).val z = ψ ((triangleClassMarkedSection i p).map.val z)
  have hF₀ : F z₀ = roundTrineReferenceEvaluation i g := roundTrineMarkedPhysicalEval_zero hq i g e he hzero
  have hCov : ∀ᶠ p in 𝓝 (F z₀), ∃ x ∈ U, F x = p ∧ P p x := by
    rw [hF₀]
    exact eventually_roundTrineDiscMarkedPhysicalSection hq i g e he₀ he hFlat hzero U hU hU₀
  have hFC : ContinuousOn F U := (roundTrineMarkedPhysicalEval_continuousOn hq i g e).mono
    (fun x hx ↦ (hRead x hx).1)
  have hR (N : Set triangle) (inv : triangle → Z)
      (hinv : ∀ p ∈ N, inv p ∈ U ∧ F (inv p) = p) : ContinuousOn inv N := by
    apply continuousOn_roundTrineMarkedPhysicalSection hq i g e inv solve (A := A) hS (N := N)
    intro p hp
    obtain ⟨hmem, heq⟩ := hinv p hp
    have hr := hRead (inv p) hmem
    have ha : Rphys (F (inv p)) = Rphys p := congrArg Rphys heq
    have haA : Rphys p ∈ A := by
      rw [← ha]
      exact hr.2.1
    exact ⟨heq, hr.1, haA, (congrArg solve ha).symm.trans hr.2.2⟩
  have h := exists_roundDiscMarkedLocalGerm (X := Z) (Y := triangle) F z₀ U hU hU₀ hFC hInj P hCov hR
  obtain ⟨J, hJ₀, hJf, hJ⟩ := h
  refine ⟨hzero, J, hJ₀, hJf.trans hF₀, ?_⟩
  intro x hx
  obtain ⟨hxU, _, hxP⟩ := hJ x hx
  exact ⟨(hRead x hxU).1, hxP⟩

end JainFirst.PaperFaithful.Pearl2
