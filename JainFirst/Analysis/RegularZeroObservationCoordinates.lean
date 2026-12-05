module

public import JainFirst.Analysis.RegularZeroCoordinates
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Actual observation coordinates for regular zeros

A continuous linear reader which fixes the original derivative kernel
gives a genuine local coordinate change on that kernel. Its forward map
is the reader of the supplied regular-zero parametrization. The inverse
is smooth on the whole restricted target, not only at the origin.
-/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : X → Y} {D : X →L[ℝ] Y} {U : Set X} {hzero : f 0 = 0}

/-- Linear observations fixing the kernel become genuine local
coordinates on the same regular-zero chart. Their inverse is smooth at
every point of its target. The zero kernel needs no separate premise. -/
theorem exists_regularZeroObservationCoordinates
    [FiniteDimensional ℝ D.ker]
    (Z : RegularZeroCoordinates f D U hzero)
    (read : X →L[ℝ] D.ker) (hread : ∀ k : D.ker, read (k : X) = k) :
    ∃ E : OpenPartialHomeomorph D.ker D.ker,
      E.source ⊆ Z.chart.target ∧ (0 : D.ker) ∈ E.source ∧ E 0 = 0 ∧
        (∀ k : D.ker, E k = read ((Z.chart.symm k : ↥{q | f q = 0}) : X)) ∧
        ContDiffOn ℝ ∞ E.symm E.target := by
  let : CompleteSpace D.ker := FiniteDimensional.completeSpace ℝ D.ker
  let g (k : D.ker) : X := ((Z.chart.symm k : ↥{q | f q = 0}) : X)
  let H (k : D.ker) := read (g k)
  have hHsmooth : ContDiffOn ℝ ∞ H Z.chart.target :=
    read.contDiff.comp_contDiffOn Z.inverse_smooth
  have hH₀ : H 0 = 0 := by
    change read ((Z.chart.symm 0 : ↥{q | f q = 0}) : X) = 0
    rw [Z.inverse_origin]
    exact map_zero read
  have hreadL : read.comp D.ker.subtypeL = ContinuousLinearMap.id ℝ D.ker := by
    apply ContinuousLinearMap.ext
    intro k
    exact hread k
  have hHstrict' : HasStrictFDerivAt H (read.comp D.ker.subtypeL) 0 :=
    read.hasStrictFDerivAt.comp 0 Z.inverse_derivative
  have hHstrict : HasStrictFDerivAt H (ContinuousLinearMap.id ℝ D.ker) 0 := by
    simpa only [hreadL] using hHstrict'
  have hZ₀ : (0 : D.ker) ∈ Z.chart.target := by
    have hs : (⟨0, hzero⟩ : ↥{q | f q = 0}) ∈ Z.chart.source := by
      rw [Z.chart_source]
      exact Z.neighborhood_zero
    simpa only [Z.chart_origin] using Z.chart.map_source hs
  have hDH : ContinuousOn (fderiv ℝ H) Z.chart.target :=
    hHsmooth.continuousOn_fderiv_of_isOpen Z.chart.open_target (by simp)
  let V : Set D.ker := Z.chart.target ∩ {k | (fderiv ℝ H k).IsInvertible}
  have hV : IsOpen V :=
    hDH.isOpen_inter_preimage Z.chart.open_target
      ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hV₀ : (0 : D.ker) ∈ V := by
    refine ⟨hZ₀, ?_⟩
    change (fderiv ℝ H 0).IsInvertible
    rw [hHstrict.hasFDerivAt.fderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ D.ker, rfl⟩
  let E₀ : OpenPartialHomeomorph D.ker D.ker :=
    hHstrict.toOpenPartialHomeomorph H (f' := ContinuousLinearEquiv.refl ℝ D.ker)
  let E := E₀.restrOpen V hV
  have hEsource : E.source = E₀.source ∩ V := by
    simp only [E, OpenPartialHomeomorph.restrOpen_source]
  have hEfun : (E : D.ker → D.ker) = H := by
    simp only [E, E₀, OpenPartialHomeomorph.coe_restrOpen,
      HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
  have hSub : E.source ⊆ Z.chart.target := by
    intro k hk
    rw [hEsource] at hk
    exact hk.2.1
  have hE₀ : (0 : D.ker) ∈ E.source := by
    rw [hEsource]
    exact ⟨hHstrict.mem_toOpenPartialHomeomorph_source
      (f' := ContinuousLinearEquiv.refl ℝ D.ker), hV₀⟩
  have hInverse : ContDiffOn ℝ ∞ E.symm E.target := by
    intro y hy
    have hk : E.symm y ∈ E.source := E.map_target hy
    rw [hEsource] at hk
    have hSmoothAt : ContDiffAt ℝ ∞ H (E.symm y) :=
      hHsmooth.contDiffAt (Z.chart.open_target.mem_nhds hk.2.1)
    obtain ⟨e, he⟩ := hk.2.2
    have hDerAt : HasFDerivAt E (e : D.ker →L[ℝ] D.ker) (E.symm y) := by
      rw [hEfun, he]
      exact (hSmoothAt.differentiableAt (by simp)).hasFDerivAt
    have hForwardAt : ContDiffAt ℝ ∞ E (E.symm y) := by
      rw [hEfun]
      exact hSmoothAt
    exact (E.contDiffAt_symm (f₀' := e) hy hDerAt hForwardAt).contDiffWithinAt
  exact ⟨E, hSub, hE₀, (congrFun hEfun 0).trans hH₀,
    fun k ↦ congrFun hEfun k, hInverse⟩

end JainFirst.Analysis
