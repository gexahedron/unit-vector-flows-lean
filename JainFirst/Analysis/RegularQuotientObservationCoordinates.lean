module

public import JainFirst.Analysis.RegularRepresentedQuotient
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Finite linear observations give smooth invertible readout
coordinates on a shrunken chart of the original quotient. -/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X Y Q : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Q]
  {D : X →L[ℝ] Y} {centre : Q} {Represents : X → Q → Prop}

/-- An observation which fixes the exact sliced kernel gives coordinates
with a smooth inverse on an open neighbourhood of the centre. -/
theorem exists_regularQuotientObservationCoordinates
    (Z : RegularQuotientCoordinates D centre Represents)
    (read : X →L[ℝ] D.ker) (hread : ∀ k : D.ker, read (k : X) = k) :
    ∃ E : OpenPartialHomeomorph D.ker D.ker,
      E.source ⊆ Z.chart.target ∧ (0 : D.ker) ∈ E.source ∧ E 0 = 0 ∧
        (∀ k : D.ker, E k = read (Z.rep k)) ∧ ContDiffOn ℝ ∞ E.symm E.target := by
  let : FiniteDimensional ℝ D.ker := Z.kernel_finite
  let : CompleteSpace D.ker := FiniteDimensional.completeSpace ℝ D.ker
  let g (k : D.ker) : X := Z.rep k
  let H (k : D.ker) := read (g k)
  have hHsmooth : ContDiffOn ℝ ∞ H Z.chart.target :=
    read.contDiff.comp_contDiffOn Z.rep_smooth
  have hH₀ : H 0 = 0 := by
    change read (Z.rep 0) = 0
    rw [Z.rep_zero]
    exact map_zero read
  have hreadL : read.comp D.ker.subtypeL = ContinuousLinearMap.id ℝ D.ker := by
    apply ContinuousLinearMap.ext
    intro k
    exact hread k
  have hHstrict' : HasStrictFDerivAt H (read.comp D.ker.subtypeL) 0 :=
    read.hasStrictFDerivAt.comp 0 Z.rep_derivative
  have hHstrict : HasStrictFDerivAt H (ContinuousLinearMap.id ℝ D.ker) 0 := by
    simpa only [hreadL] using hHstrict'
  have hZ₀ : (0 : D.ker) ∈ Z.chart.target := by
    rw [← Z.centre_coordinate]
    exact Z.chart.map_source Z.centre_mem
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

/-- The target readout may be shrunk to any open validity window
containing the original representative. -/
theorem exists_regularQuotientObservationCoordinates_inWindow
    (Z : RegularQuotientCoordinates D centre Represents)
    (read : X →L[ℝ] D.ker) (hread : ∀ k : D.ker, read (k : X) = k)
    {W : Set X} (hW : IsOpen W) (hW₀ : (0 : X) ∈ W) :
    ∃ E : OpenPartialHomeomorph D.ker D.ker,
      E.source ⊆ Z.chart.target ∧ (0 : D.ker) ∈ E.source ∧ E 0 = 0 ∧
        (∀ k : D.ker, E k = read (Z.rep k)) ∧ ContDiffOn ℝ ∞ E.symm E.target ∧
        ∀ k ∈ E.source, Z.rep k ∈ W := by
  obtain ⟨E,hSub,hE₀,hZero,hRead,hInv⟩ :=
    exists_regularQuotientObservationCoordinates Z read hread
  let V := Z.chart.target ∩ Z.rep ⁻¹' W
  have hV : IsOpen V :=
    Z.rep_smooth.continuousOn.isOpen_inter_preimage Z.chart.open_target hW
  let E' := E.restrOpen V hV
  have hEs : E'.source = E.source ∩ V := OpenPartialHomeomorph.restrOpen_source ..
  have hEfun : (E' : D.ker → D.ker) = E := OpenPartialHomeomorph.coe_restrOpen ..
  have hEInv : (E'.symm : D.ker → D.ker) = E.symm :=
    OpenPartialHomeomorph.coe_restrOpen_symm ..
  have hEtarget : E'.target ⊆ E.target := by
    intro k hk
    have H := E'.map_target hk
    rw [hEs,hEInv] at H
    exact (E'.right_inv hk) ▸ ((hEfun.symm ▸ hEInv.symm ▸ E.map_source H.1) :
      E' (E'.symm k) ∈ E.target)
  refine ⟨E',fun k hk ↦ hSub ((hEs ▸ hk).1),?_,congrFun hEfun 0 |>.trans hZero,
    fun k ↦ (congrFun hEfun k).trans (hRead k),?_,?_⟩
  · rw [hEs]
    refine ⟨hE₀,hSub hE₀,?_⟩
    change Z.rep 0 ∈ W
    rwa [Z.rep_zero]
  · rw [hEInv]
    exact hInv.mono hEtarget
  · intro k hk
    rw [hEs] at hk
    exact hk.2.2

end JainFirst.Analysis


/-- info: 'JainFirst.Analysis.exists_regularQuotientObservationCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.exists_regularQuotientObservationCoordinates


/-- info: 'JainFirst.Analysis.exists_regularQuotientObservationCoordinates_inWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.exists_regularQuotientObservationCoordinates_inWindow
