module

public import JainFirst.DiscSobolevTriangleChart
public import JainFirst.PaperFaithful.Pearl2.DiscParametricWeakEquation
public import TauCeti.Analysis.Fredholm.Criteria
public import TauCeti.Analysis.Normed.Operator.Splitting.Basic
import all JainFirst.DiscSobolevTriangleChart
import all JainFirst.DiscLinearizationTrine
import all JainFirst.DiscLinearization
import all JainFirst.DiscSobolev
import all TauCeti.Analysis.Sobolev.GraphStep.Basic

/-!
# Actual nearby Fredholm regularity in a native trine disc chart

The nonlinear curved-boundary Sobolev chart is constructed by the existing
trine chart theorem. Its varying weak equation is the actual principal-
coefficient Cauchy–Riemann section. The reference paired inverse supplies
surjectivity, Fredholmness and index five for the state derivatives throughout
a neighbourhood of the reference disc and parameter. Those properties are
not hypotheses on a supplied operator.

This is local analysis near the three model discs. It does not assert that
all simple minimal discs for a nearby structure lie in these charts, or
construct the global regular auxiliary choice or automorphism quotient.
-/

public noncomputable section

open Complex Filter Function Metric Module Set TauCeti Topology
open JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3500000

private theorem eventually_regular_first_of_paired_inverse
    {T X Y Z : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {F : T × X → Y × Z} {b : T × X} (hF : ContDiffAt ℝ 1 F b)
    (hInv : ((fderiv ℝ F b).comp (ContinuousLinearMap.inr ℝ T X)).IsInvertible) :
    ∀ᶠ v in 𝓝 b,
      let D := (fderiv ℝ (fun x ↦ (F x).1) v).comp (ContinuousLinearMap.inr ℝ T X)
      D.IsFredholm ∧ Surjective D ∧ D.index = (Module.finrank ℝ Z : ℤ) := by
  let Q : T × X → X →L[ℝ] Y × Z := fun v ↦
    (fderiv ℝ F v).comp (ContinuousLinearMap.inr ℝ T X)
  have hQ : ContinuousAt Q b :=
    (hF.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  have hQI : ∀ᶠ v in 𝓝 b, (Q v).IsInvertible :=
    hQ.eventually (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hInv)
  filter_upwards [hQI, hF.eventually (by simp)] with v hIv hFv
  let D := (ContinuousLinearMap.fst ℝ Y Z).comp (Q v)
  let R := (ContinuousLinearMap.snd ℝ Y Z).comp (Q v)
  have hpair : D.prod R = Q v := by ext x <;> rfl
  have hpairInv : (D.prod R).IsInvertible := hpair.symm ▸ hIv
  have hS : Surjective D := ContinuousLinearMap.surjective_of_isInvertible_prod hpairInv
  let : FiniteDimensional ℝ D.ker := ContinuousLinearMap.finite_ker_of_isInvertible_prod hpairInv
  have hFred : D.IsFredholm := ContinuousLinearMap.IsFredholm.of_surjective hS
  have hi : D.index = (Module.finrank ℝ Z : ℤ) := by
    rw [D.index_of_surjective hS]
    exact congrArg (fun n : ℕ ↦ (n : ℤ))
      (ContinuousLinearMap.kerEquivOfProd D R hpairInv).symm.toLinearEquiv.finrank_eq
  have hD : (fderiv ℝ (fun x ↦ (F x).1) v).comp (ContinuousLinearMap.inr ℝ T X) = D := by
    have hd := (ContinuousLinearMap.fst ℝ Y Z).hasFDerivAt.comp v
      (hFv.differentiableAt one_ne_zero).hasFDerivAt
    change (fderiv ℝ ((ContinuousLinearMap.fst ℝ Y Z) ∘ F) v).comp _ = _
    rw [hd.fderiv]
    exact ContinuousLinearMap.comp_assoc _ _ _
  simpa only [hD] using And.intro hFred (And.intro hS hi)

end JainFirst.Floer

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

/-- The genuine weak-derivative graph model of the trine boundary-disc chart. -/
abbrev NativeTrineDiscDomain (hq : 2 < q) (i : Fin 3) :=
  boundaryModel hq (triangleTangentPlanesOf (triangleFactorRotation i))

/-- Actual principal-coefficient families in the three-sphere chart. -/
abbrev NativeTrineDiscCorrection (T : Type) := T × TrineComplexCoordinates →
  (ℂ →L[ℝ] TrineComplexCoordinates) →L[ℝ] TrineComplexCoordinates

/-- The state derivative of the actual varying CR section in the nonlinear
trine boundary chart. No Fredholm witness is part of this definition. -/
@[expose] def trineWeakStateLinearization (hq : 2 < q) (i : Fin 3)
    (e : OpenPartialHomeomorph (NativeTrineDiscDomain hq i)
      (boundaryMapSet hq (triangleChartLagrangian i)))
    (A : NativeTrineDiscCorrection T) (hA : Continuous A) (v : T × NativeTrineDiscDomain hq i) :
    NativeTrineDiscDomain hq i →L[ℝ] DiscLp TrineComplexCoordinates q :=
  (fderiv ℝ (fun x : T × NativeTrineDiscDomain hq i ↦
    parametricDiscDbar hq A hA (x.1, (e x.2).val)) v).comp
      (ContinuousLinearMap.inr ℝ T (NativeTrineDiscDomain hq i))

/-- A constructed chart of the native trine boundary-disc carrier has actual
onto Fredholm state linearizations of index five near its reference disc.
The target complex structure may vary through any C¹ principal-coefficient
family whose centre is the standard complex structure. A projection onto the
reference kernel supplies the auxiliary paired coordinate; no marked-disc
normalization or geometric evaluation transversality is needed. -/
theorem exists_trineWeakChart_regular_nearby (hq : 2 < q) (i : Fin 3)
    (A : NativeTrineDiscCorrection T) (hA : ContDiff ℝ 1 A) (hA₀ : ∀ x, A (0, x) = 0) :
    ∃ e : OpenPartialHomeomorph (NativeTrineDiscDomain hq i)
      (boundaryMapSet hq (triangleChartLagrangian i)),
      0 ∈ e.source ∧ e 0 = triangleBoundaryDisc hq i ∧
      ∀ᶠ v in 𝓝 ((0 : T), (0 : NativeTrineDiscDomain hq i)),
        let D := trineWeakStateLinearization hq i e A hA.continuous v
        D.IsFredholm ∧ Surjective D ∧ D.index = 5 := by
  obtain ⟨e, h0, he, hC, hlin⟩ := exists_triangleDisc_boundaryChart hq i
  let D := boundaryDbarL hq id (triangleTangentPlanesOf (triangleFactorRotation i))
  obtain ⟨_, hD₀, hS, hF, hi⟩ := triangleDisc_linearization_of_chart hq i e hC hlin
  let π : NativeTrineDiscDomain hq i →L[ℝ] D.ker := Classical.choose hF.closedComplemented_ker
  let : FiniteDimensional ℝ D.ker := hF.finite_ker
  let G : T × NativeTrineDiscDomain hq i → DiscLp TrineComplexCoordinates q × D.ker :=
    fun v ↦ (parametricDiscDbar hq A hA.continuous (v.1, (e v.2).val), π v.2)
  let b : T × NativeTrineDiscDomain hq i := (0, 0)
  have hC' := hC.contDiffAt (e.open_source.mem_nhds h0)
  have hfst : ContDiffAt ℝ 1 (Prod.fst : T × NativeTrineDiscDomain hq i → T) b := contDiffAt_fst
  have hsnd : ContDiffAt ℝ 1 (Prod.snd : T × NativeTrineDiscDomain hq i → NativeTrineDiscDomain hq i) b :=
    contDiffAt_snd
  have hc : ContDiffAt ℝ 1 (fun v : T × NativeTrineDiscDomain hq i ↦ (e v.2).val) b :=
    ContDiffAt.comp (g := fun ξ : NativeTrineDiscDomain hq i ↦ (e ξ).val) b hC' hsnd
  have hParam : ContDiffAt ℝ 1 (fun v : T × NativeTrineDiscDomain hq i ↦ (v.1, (e v.2).val)) b :=
    hfst.prodMk hc
  have hπ : ContDiff ℝ 1 (π : NativeTrineDiscDomain hq i → D.ker) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := NativeTrineDiscDomain hq i) (F := D.ker) π
  have hG : ContDiffAt ℝ 1 G b :=
    ((parametricDiscDbar_contDiff hq A hA).contDiffAt.comp b hParam).prodMk
      (hπ.contDiffAt.comp b hsnd)
  have hD : HasFDerivAt (fun x ↦ G (0, x)) (D.prod π) 0 := by
    have hEq : (fun x ↦ parametricDiscDbar hq A hA.continuous (0, (e x).val)) =
        triangleDiscNonlinearDbar hq i e := by
      funext x
      exact parametricDiscDbar_zero _ _ _ hA₀ _
    rw [← hEq] at hD₀
    have hπD : HasFDerivAt (fun ξ : NativeTrineDiscDomain hq i ↦ π ξ) π 0 :=
      ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := NativeTrineDiscDomain hq i) (F := D.ker) π
    exact HasFDerivAt.prodMk (E := NativeTrineDiscDomain hq i)
      (F := DiscLp TrineComplexCoordinates q) (G := D.ker) hD₀ hπD
  have hpartial : (fderiv ℝ G b).comp
      (ContinuousLinearMap.inr ℝ T (NativeTrineDiscDomain hq i)) = D.prod π := by
    exact ((hG.differentiableAt one_ne_zero).hasFDerivAt.comp 0
      (ContinuousLinearMap.inr ℝ T (NativeTrineDiscDomain hq i)).hasFDerivAt).fderiv.symm.trans hD.fderiv
  have hInv : ((fderiv ℝ G b).comp
      (ContinuousLinearMap.inr ℝ T (NativeTrineDiscDomain hq i))).IsInvertible := by
    rw [hpartial]
    exact ⟨D.implicitCoordEquiv (LinearMap.range_eq_top.2 hS) hF.closedComplemented_ker,
      ContinuousLinearMap.coe_implicitCoordEquiv _ _ _⟩
  have hdim : Module.finrank ℝ D.ker = 5 :=
    (ContinuousLinearMap.finrank_ker_eq_iff_index_eq D hS).2 hi
  refine ⟨e, h0, he, ?_⟩
  simpa only [G, b, trineWeakStateLinearization, hdim, Nat.cast_ofNat] using
    JainFirst.Floer.eventually_regular_first_of_paired_inverse hG hInv

end JainFirst.PaperFaithful.Pearl2
