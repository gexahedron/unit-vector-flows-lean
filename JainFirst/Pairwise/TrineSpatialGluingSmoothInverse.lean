module

public import JainFirst.Floer.V5.Native.Gluing2Parameters
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import all JainFirst.Floer.V5.Native.Gluing2Parameters
import all Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import all Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Smooth inverse fields on a fixed Newton slice

The Neumann correction uses one explicit inverse formula. It preserves
the range of the original right inverse and depends smoothly on every
parameter for which the operator and the original inverse are smooth.
The nonlinear inverse theorem below uses the same range as a fixed
slice. These statements do not identify source spaces at distinct neck
lengths.
-/

public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Pairwise.TrineAmbient.GluingSmoothInverse

open JainFirst.Floer.V5.NativeGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Neumann correction changes the coordinates on the original slice,
but it does not change the slice itself. -/
theorem neumannRightInverse_range_eq (D : E →L[ℝ] F) (Q : F →L[ℝ] E)
    (h : ‖D.comp Q - ContinuousLinearMap.id ℝ F‖ < 1) :
    (neumannRightInverse D Q).range = Q.range := by
  let t : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - D.comp Q
  have ht : ‖t‖ < 1 := by simpa only [t, norm_sub_rev] using h
  let U := Units.oneSub t ht
  have hU : (U : F →L[ℝ] F) = D.comp Q := by
    rw [Units.val_oneSub, ContinuousLinearMap.one_def, sub_sub_cancel]
  have hi : neumannRightInverse D Q =
      Q.comp ((U⁻¹ : (F →L[ℝ] F)ˣ) : F →L[ℝ] F) := by
    rw [neumannRightInverse, ← hU, Ring.inverse_unit]
  rw [hi]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨((U⁻¹ : (F →L[ℝ] F)ˣ) : F →L[ℝ] F) y, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨(U : F →L[ℝ] F) y, ?_⟩
    have hInv : ((U⁻¹ : (F →L[ℝ] F)ˣ) : F →L[ℝ] F)
        ((U : F →L[ℝ] F) y) = y := by
      simpa only [mul_apply_eq_comp, one_apply_eq_self]
        using DFunLike.congr_fun (Units.inv_mul U) y
    change Q (((U⁻¹ : (F →L[ℝ] F)ˣ) : F →L[ℝ] F) ((U : F →L[ℝ] F) y)) = Q y
    rw [hInv]

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Smoothness of the explicit inverse follows from smooth inversion in
the Banach algebra of target endomorphisms. No smooth choice of inverses
is an additional hypothesis. -/
theorem contDiffAt_neumannRightInverse
    {D : P → E →L[ℝ] F} {Q : P → F →L[ℝ] E} {p : P}
    (hD : ContDiffAt ℝ ∞ D p) (hQ : ContDiffAt ℝ ∞ Q p)
    (h : ‖(D p).comp (Q p) - ContinuousLinearMap.id ℝ F‖ < 1) :
    ContDiffAt ℝ ∞ (fun q ↦ neumannRightInverse (D q) (Q q)) p := by
  let t : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - (D p).comp (Q p)
  have ht : ‖t‖ < 1 := by simpa only [t, norm_sub_rev] using h
  let U := Units.oneSub t ht
  have hU : (U : F →L[ℝ] F) = (D p).comp (Q p) := by
    rw [Units.val_oneSub, ContinuousLinearMap.one_def, sub_sub_cancel]
  have hi := contDiffAt_ringInverse ℝ (n := ∞) U
  rw [hU] at hi
  have hcomp : ContDiffAt ℝ ∞ (fun q ↦ (D q).comp (Q q)) p := hD.clm_comp hQ
  have hinv : ContDiffAt ℝ ∞ (fun q ↦ Ring.inverse ((D q).comp (Q q))) p :=
    by simpa only [Function.comp_def] using hi.comp p hcomp
  exact hQ.clm_comp hinv

/-- A smooth equation with an invertible derivative on the original
Newton slice has a smooth local inverse with values in that same slice.
Its derivative is the canonical Neumann correction. Both local inverse
identities are conclusions, including the identity on all nearby points
of the slice. -/
theorem exists_smooth_sliceInverse (f : E → F) (Q : F →L[ℝ] E) {x : E}
    (hx : x ∈ Q.range) (hf : ContDiffAt ℝ ∞ f x)
    (h : ‖(fderiv ℝ f x).comp Q - ContinuousLinearMap.id ℝ F‖ < 1) :
    ∃ g : F → E,
      ContDiffAt ℝ ∞ g (f x) ∧ g (f x) = x ∧
      HasFDerivAt g (neumannRightInverse (fderiv ℝ f x) Q) (f x) ∧
      (∀ y, g y ∈ Q.range) ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧
      ∀ᶠ z in 𝓝 x, z ∈ Q.range → g (f z) = z := by
  let D := fderiv ℝ f x
  let t : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - D.comp Q
  have ht : ‖t‖ < 1 := by simpa only [t, D, norm_sub_rev] using h
  let U := Units.oneSub t ht
  have hU : (U : F →L[ℝ] F) = D.comp Q := by
    rw [Units.val_oneSub, ContinuousLinearMap.one_def, sub_sub_cancel]
  let A : F ≃L[ℝ] F := ContinuousLinearEquiv.ofUnit U
  have hA : (A : F →L[ℝ] F) = D.comp Q := hU
  have hAi : (A.symm : F →L[ℝ] F) = Ring.inverse (D.comp Q) := by
    change ((U⁻¹ : (F →L[ℝ] F)ˣ) : F →L[ℝ] F) = _
    rw [← hU, Ring.inverse_unit]
  let s : F → E := fun y ↦ x + Q y
  let φ : F → F := fun y ↦ f (s y)
  have hs : ContDiff ℝ ∞ s := contDiff_const.add Q.contDiff
  have hs' (y : F) : HasFDerivAt s Q y := Q.hasFDerivAt.const_add x
  have hf₀ : ContDiffAt ℝ ∞ f (s 0) := by simpa only [s, map_zero, add_zero] using hf
  have hφ : ContDiffAt ℝ ∞ φ 0 := by
    simpa only [Function.comp_def] using hf₀.comp 0 hs.contDiffAt
  have hdf₀ : HasFDerivAt f D (s 0) := by
    simpa only [s, map_zero, add_zero] using (hf.differentiableAt (by simp)).hasFDerivAt
  have hφ' : HasFDerivAt φ (A : F →L[ℝ] F) 0 := by
    simpa only [hA, Function.comp_def] using hdf₀.comp 0 (hs' 0)
  have hInfinity : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hφ.toOpenPartialHomeomorph φ hφ' hInfinity
  have hφ₀ : φ 0 = f x := by simp only [φ, s, map_zero, add_zero]
  have he₀ : (0 : F) ∈ e.source := hφ.mem_toOpenPartialHomeomorph_source hφ' hInfinity
  have hey : f x ∈ e.target := hφ₀ ▸ hφ.image_mem_toOpenPartialHomeomorph_target hφ' hInfinity
  have hi₀ : e.symm (f x) = 0 := by
    have hleft := e.left_inv he₀
    change e.symm (φ 0) = 0 at hleft
    simpa only [hφ₀] using hleft
  have hi : ContDiffAt ℝ ∞ e.symm (f x) := by
    simpa only [e, ContDiffAt.localInverse, HasStrictFDerivAt.localInverse,
      ContDiffAt.toOpenPartialHomeomorph, hφ₀] using hφ.to_localInverse hφ' hInfinity
  have hi' : HasFDerivAt e.symm (A.symm : F →L[ℝ] F) (f x) := by
    simpa only [e, ContDiffAt.toOpenPartialHomeomorph, HasStrictFDerivAt.localInverse,
      hφ₀] using (hφ.hasStrictFDerivAt hφ' hInfinity).to_localInverse.hasFDerivAt
  let g : F → E := fun y ↦ s (e.symm y)
  have hg : ContDiffAt ℝ ∞ g (f x) := by
    simpa only [Function.comp_def] using hs.contDiffAt.comp (f x) hi
  have hg' : HasFDerivAt g (neumannRightInverse D Q) (f x) := by
    simpa only [hAi, neumannRightInverse, Function.comp_def] using
      (hs' (e.symm (f x))).comp (f x) hi'
  refine ⟨g, hg, ?_, hg', ?_, ?_, ?_⟩
  · simp only [g, hi₀, s, map_zero, add_zero]
  · intro y
    exact Q.range.add_mem hx ⟨e.symm y, rfl⟩
  · filter_upwards [e.open_target.mem_nhds hey] with y hy
    exact e.right_inv hy
  · let W : E →L[ℝ] F := (A.symm : F →L[ℝ] F).comp D
    have hWQ (y : F) : W (Q y) = y := by
      change A.symm ((D.comp Q) y) = y
      rw [← hA]
      exact A.symm_apply_apply y
    have hproj (z : E) (hz : z ∈ Q.range) : Q (W z) = z := by
      obtain ⟨y, rfl⟩ := hz
      exact congrArg Q (hWQ y)
    have hW : Tendsto (fun z : E ↦ W (z-x)) (𝓝 x) (𝓝 0) := by
      have hc : Continuous (fun z : E ↦ W (z-x)) :=
        W.continuous.comp (continuous_id.sub continuous_const)
      simpa only [sub_self, map_zero] using
        hc.tendsto x
    filter_upwards [hW (e.open_source.mem_nhds he₀)] with z hz hzs
    have hsz : s (W (z-x)) = z := by
      change x + Q (W (z-x)) = z
      rw [hproj (z-x) (Q.range.sub_mem hzs hx)]
      abel
    have hez : e.symm (f z) = W (z-x) := by
      have hleft := e.left_inv hz
      change e.symm (f (s (W (z-x)))) = W (z-x) at hleft
      simpa only [hsz] using hleft
    change s (e.symm (f z)) = z
    rw [hez]
    exact hsz

end JainFirst.Pairwise.TrineAmbient.GluingSmoothInverse
