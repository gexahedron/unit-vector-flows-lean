module

public import JainFirst.Floer.RoundTrineDiscLiftedEvaluationCore
public import JainFirst.Floer.RoundTrineDiscMarkedModel
import all JainFirst.DiscLinearization
import all JainFirst.DiscLinearizationTrine

/-!
# The literal lifted first evaluation of the native round disc

The coordinate map is the continuous representative of the genuine
nonlinear weak graph, read at the fixed point `1`. Its affine split
derivative is computed on the same linear source slice. The finite-dimensional comparison uses the
curved embedded trine and its own extended chart.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Module Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000

local notation "V" => TrineComplexCoordinates
local notation "R" => TrineSplitPlane
local notation "Mₜ" => (Fin 3 → ℝ)
local notation "Iₜ" => 𝓘(ℝ, Mₜ)
local notation "K" => closedBall (0 : ℂ) 1

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The actual affine first-mark trace from a checked weak-coordinate map. -/
def roundTrineDiscAffineTraceFromWeakL {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hq : 2 < q) (i : Fin 3) (G : X →L[ℝ] RoundTrineDiscWeakGraph hq i)
    (S : Submodule ℝ X) : S →L[ℝ] R :=
  let E : DiscW1p V q →L[ℝ] V :=
    (ContinuousMap.evalCLM ℝ (circleInclusion 1)).comp (representativeL hq)
  let D := (RoundTrineDiscWeakGraph hq i).subtypeL.comp G
  (markedBoundaryReadout i).comp ((E.comp D).comp S.subtypeL)

/-- An exact smooth weak graph readout gives the literal lifted evaluation.
The domain can be any normed real space carrying that checked readout. -/
theorem exists_roundTrineDiscLiftedEvaluation_of_weakReadout
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup) (e : RoundTrineDiscBoundaryChart hq i)
    (hC : ContDiffOn ℝ ∞ (fun ξ ↦ (e ξ).val) e.source)
    (hD : HasFDerivAt (fun ξ ↦ (e ξ).val) (RoundTrineDiscWeakGraph hq i).subtypeL 0)
    {U : Set X} (hU : IsOpen U) (hU0 : 0 ∈ U)
    (G : X →L[ℝ] RoundTrineDiscWeakGraph hq i) (hEsrc : MapsTo G U e.source)
    (map : X → ℂ → TrineProduct)
    (hRead : ∀ x ∈ U, ∀ z : K, map x z ∈ (trineRotatedAffineChart i g).source ∧
      trineRotatedAffineChart i g (map x z) = representativeL hq (e (G x)).val z)
    (S : Submodule ℝ X) (A : S →L[ℝ] Y)
    (hOnto : ∀ a : R, ∃ x : S, A x = 0 ∧ roundTrineDiscAffineTraceFromWeakL hq i G S x = a) :
    ∃ (U' : Set X) (y : TrineLevel) (eval : S → Mₜ),
      IsOpen U' ∧ 0 ∈ U' ∧ U' ⊆ U ∧ y.val = map 0 1 ∧ eval 0 = 0 ∧
      (∀ x : S, x.val ∈ U' → ∃ z : TrineLevel,
        z.val = map x.val 1 ∧ z ∈ (extChartAt Iₜ y).source ∧
          eval x = extChartAt Iₜ y z - extChartAt Iₜ y y) ∧
      HasFDerivAt eval (fderiv ℝ eval 0) 0 ∧
      ∀ a : Mₜ, ∃ x : S, A x = 0 ∧ fderiv ℝ eval 0 x = a := by
  let z : K := circleInclusion 1
  let ψ := trineRotatedAffineChart i g
  let m (x : X) := map x 1
  let a := triangleDiscCoordinates i 1
  let E : DiscW1p V q →L[ℝ] V := (ContinuousMap.evalCLM ℝ z).comp (representativeL hq)
  let F (x : X) := E (e (G x)).val
  let D := (RoundTrineDiscWeakGraph hq i).subtypeL.comp G
  have hRead' (x : X) (hx : x ∈ U) : ψ (m x) = F x := (hRead x hx z).2
  have hSrc : MapsTo m U ψ.source := fun x hx ↦ (hRead x hx z).1
  have hInverse (x : X) (hx : x ∈ U) : ψ.symm (F x) = m x := by
    rw [← hRead' x hx]
    exact ψ.left_inv (hSrc hx)
  have hφ : ContDiffOn ℝ ∞ (fun x : X ↦ (e (G x)).val) U :=
    hC.comp G.contDiff.contDiffOn hEsrc
  have hF : ContDiffOn ℝ ∞ F U := E.contDiff.comp_contDiffOn hφ
  have hm : ContMDiffOn 𝓘(ℝ, X) triangleModel ∞ m U := by
    apply (ψ.symm.contMDiffOn.comp hF.contMDiffOn ?_).congr (fun x hx ↦ (hInverse x hx).symm)
    intro x _
    change F x ∈ (trineRotatedAffineChart i g).target
    rw [trineRotatedAffineChart_target]
    exact mem_univ _
  have hLevel : MapsTo m U triangle := by
    intro x hx
    rw [← hInverse x hx]
    exact (trineRotatedAffineChart_symm_mem_triangle i g (F x)).2 ((e (G x)).property (1 : Circle))
  have hG := G.hasFDerivAt (x := (0 : X))
  have hD' : HasFDerivAt (fun x : X ↦ (e (G x)).val) D 0 := by
    have H : HasFDerivAt (fun ξ ↦ (e ξ).val) (RoundTrineDiscWeakGraph hq i).subtypeL (G 0) := by
      rwa [G.map_zero]
    exact H.comp 0 hG
  have hEF : HasFDerivAt F (E.comp D) 0 := E.hasFDerivAt.comp 0 hD'
  have hS : HasFDerivAt (fun x : S ↦ F x.val - a) ((E.comp D).comp S.subtypeL) 0 := by
    exact (hEF.comp (0 : S) S.subtypeL.hasFDerivAt).sub_const a
  let Q : S →L[ℝ] R := roundTrineDiscAffineTraceFromWeakL hq i G S
  have hQform : Q = (markedBoundaryReadout i).comp ((E.comp D).comp S.subtypeL) := rfl
  have hAff : HasFDerivAt (fun x : S ↦ markedBoundaryReadout i (ψ (m x.val) - a)) Q 0 := by
    rw [hQform]
    apply ((markedBoundaryReadout i).hasFDerivAt.comp 0 hS).congr_of_eventuallyEq
    filter_upwards [S.subtypeL.continuous.continuousAt.eventually (hU.mem_nhds hU0)] with x hx
    change markedBoundaryReadout i (ψ (m x.val) - a) = markedBoundaryReadout i (F x.val - a)
    rw [hRead' x.val hx]
  exact exists_roundTrineDiscLiftedEvaluation_of_affine_onto i g hU hU0 m hm hLevel hSrc
    S A Q hAff hOnto

end JainFirst.NativeInterface.V2
