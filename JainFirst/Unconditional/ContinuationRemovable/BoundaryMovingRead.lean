module

public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingAffine
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore

/-! The exact native graph equation and graph area in the orientation-preserving
complex half-disc coordinates at either boundary. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ic" => 𝓘(ℝ, ℂ)

/-- Tagged boundary point and puncture are carried to their actual strip positions. -/
theorem boundarySourceAffine_maps_punctured (upper : Bool) {p : R2}
    (hp : p.2 = if upper then 1 else 0) {R : ℝ} (hR1 : R ≤ 1) :
    MapsTo (boundarySourceAffine upper p) (boundaryHalfPlane ∩ (ball 0 R \ {0}))
      ((closedStrip ∩ ball p R) \ {p}) := by
  intro z hz
  refine ⟨⟨boundarySourceAffine_mem_strip upper hp hR1 ⟨hz.1,hz.2.1⟩,
    boundarySourceAffine_mem_ball upper p hz.2.1⟩,?_⟩
  intro hh
  have hh' : boundarySourceAffine upper p z = boundarySourceAffine upper p 0 :=
    (mem_singleton_iff.mp hh).trans (boundarySourceAffine_zero upper p).symm
  exact hz.2.2 (boundarySourceAffine_injective upper p hh')

omit [IsManifold I ∞ M] in
theorem boundarySourceAffine_graph_derivative (upper : Bool) (p : R2)
    {w : R2 → M} {z : ℂ} (hw : MDifferentiableAt Ib I w (boundarySourceAffine upper p z))
    (a : ℂ) :
    mfderiv Ic I (w ∘ boundarySourceAffine upper p) z a =
      mfderiv Ib I w (boundarySourceAffine upper p z) (boundarySourceLinear upper a) := by
  have hA := (hasFDerivAt_boundarySourceAffine upper p z).hasMFDerivAt
  have hd := DFunLike.congr_fun (mfderiv_comp z hw hA.mdifferentiableAt) a
  change _ = mfderiv Ib I w (boundarySourceAffine upper p z)
    (mfderiv Ic Ib (boundarySourceAffine upper p) z a) at hd
  rw [hA.mfderiv] at hd
  exact hd

theorem boundarySourceAffine_graph_equation (upper : Bool) (p : R2)
    (J : SmoothAlmostComplexStructure I M)
    {w : R2 → M} {z : ℂ} (hw : MDifferentiableAt Ib I w (boundarySourceAffine upper p z))
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J.almostComplexStructureAt (w (boundarySourceAffine upper p z)))
      (mfderiv Ib I w (boundarySourceAffine upper p z)).toLinearMap) :
    mfderiv Ic I (w ∘ boundarySourceAffine upper p) z Complex.I =
      J ((w ∘ boundarySourceAffine upper p) z)
        (mfderiv Ic I (w ∘ boundarySourceAffine upper p) z (1 : ℂ)) := by
  rw [isComplexLinearMap_stdComplexLine_iff] at h
  simp only [ContinuousLinearMap.coe_coe, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    stdComplexLineReal_eq, stdComplexLineImag_eq] at h
  rw [boundarySourceAffine_graph_derivative upper p hw, boundarySourceAffine_graph_derivative upper p hw,
    boundarySourceLinear_apply, boundarySourceLinear_apply]
  cases upper
  · simp only [Bool.false_eq_true,ite_false,Complex.I_re,Complex.I_im,
      Complex.one_re,Complex.one_im,Function.comp_apply]
    exact h
  · simp only [ite_true, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, neg_zero,
      Function.comp_apply]
    have h1 : ((0 : ℝ), -(1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by simp
    have h2 : (-(1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by simp
    erw [h1,h2,map_neg,map_neg,map_neg (J.toEndomorphism (w (boundarySourceAffine true p z)))]
    exact congrArg Neg.neg h

theorem boundarySourceAffine_area_eq (upper : Bool) (p : R2) (Ω : SmoothTwoForm I M)
    {w : R2 → M} {z : ℂ} (hw : MDifferentiableAt Ib I w (boundarySourceAffine upper p z))
    (hIm : 0 < z.im) :
    boundaryAreaDensity Ω (w ∘ boundarySourceAffine upper p) boundaryHalfPlane z =
      Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w (boundarySourceAffine upper p z) := by
  have hnh : boundaryHalfPlane ∈ 𝓝 z :=
    mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds hIm) (fun _ h ↦ h.le)
  simp only [boundaryAreaDensity, mfderivWithin_of_mem_nhds hnh, SmoothTwoForm.floerEnergyDensity_zero,
    stdComplexLineReal_eq, stdComplexLineImag_eq, Function.comp_apply]
  erw [boundarySourceAffine_graph_derivative upper p hw (1 : ℂ),
    boundarySourceAffine_graph_derivative upper p hw Complex.I]
  rw [boundarySourceLinear_apply,boundarySourceLinear_apply]
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  cases upper
  · rfl
  · simp only [ite_true,neg_zero]
    have h1 : ((0 : ℝ), -(1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by simp
    have h2 : (-(1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by simp
    erw [h1,h2,map_neg,map_neg,SmoothBundleForm.eval₂_neg_left,SmoothBundleForm.eval₂_neg_right,neg_neg]

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.boundarySourceAffine_graph_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.boundarySourceAffine_graph_equation

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.boundarySourceAffine_area_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.boundarySourceAffine_area_eq
