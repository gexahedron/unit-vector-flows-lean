module

public import JainFirst.Unconditional.ProductModel.ChordModel
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The derivative of a multiple of a differential at a critical point

Hessian bridge of the nodes `minimum-parity` and `edge-tuple-parity` (manuscript
`paper/v2_simplified_main/torus_generation_route.tex`, revision 6, §4.3, Lemma `lem:edge`:
*the local graph-of-a-Hessian index computation*; Kragh, arXiv:1505.07359, §2: near a critical
point the image of the brane under the small Hamiltonian is the graph of `ε df`, whose tangent
space is the graph of `ε Hess f`).

* `scaledDifferential f c`: the section `q ↦ (q, c df_q)` of the cotangent bundle, with
  `df_q = ProductModel.modelDifferential f q`.
* `hasMFDerivAt_scaledDifferential`: at a critical point `q` of a function that is `C²` at `q`,
  its derivative, read in the preferred chart of `T*P` at `(q, 0)`, is `u ↦ (u, c Hess_q f u)`,
  where `Hess_q f = TauCeti.criticalHessian`. The coordinate derivative of `df` in the
  trivialization at `q` is the critical Hessian (`mvfderiv_trivializationAt_mvfderiv_eq`, a copy
  of Tau Ceti's `TauCeti.mvfderiv_trivializationAt_mvfderiv_apply_apply` from
  `TauCeti.Geometry.Manifold.Morse.Linearization`, a module that is not built in this project).
-/

@[expose] public noncomputable section

open Set Filter TauCeti Bundle
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ProductModel.Parity

open JainFirst.Floer JainFirst JainFirst.Unconditional.ProductModel

set_option autoImplicit false

variable {F Hm P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Hm] {Im : ModelWithCorners ℝ F Hm}
  [TopologicalSpace P] [ChartedSpace Hm P] [IsManifold Im ∞ P] {f : P → ℝ}

/-- The section `q ↦ (q, c df_q)` of the cotangent bundle. -/
def scaledDifferential (f : P → ℝ) (c : ℝ) (q : P) : CotangentBundle Im P :=
  ⟨q, c • modelDifferential (Im := Im) f q⟩

omit [IsManifold Im ∞ P] in
theorem scaledDifferential_eq_zeroSection (c : ℝ) {q : P}
    (hq : modelDifferential (Im := Im) f q = 0) :
    scaledDifferential (Im := Im) f c q = ⟨q, 0⟩ := by
  unfold scaledDifferential
  rw [hq, smul_zero]
  rfl

omit [IsManifold Im ∞ P] in
theorem scaledDifferential_zero (q : P) :
    scaledDifferential (Im := Im) f 0 q = ⟨q, 0⟩ := by
  unfold scaledDifferential
  rw [zero_smul]
  rfl

theorem continuous_scaledDifferential (hf : ContMDiff Im 𝓘(ℝ) ∞ f) (c : ℝ) :
    Continuous (scaledDifferential (Im := Im) f c) := by
  have h := (continuous_fibreShift (Im := Im) hf).comp
    (continuous_const.prodMk (Bundle.contMDiff_zeroSection ℝ
      (fun x : P ↦ TangentSpace Im x →L[ℝ] ℝ) (IB := Im) (n := ∞)).continuous :
      Continuous fun y : P ↦ (c, (⟨y, 0⟩ : CotangentBundle Im P)))
  refine h.congr fun y ↦ ?_
  simp only [Function.comp_apply, fibreShift, scaledDifferential]
  exact congrArg (TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x : P ↦ TangentSpace Im x →L[ℝ] ℝ) y)
    (zero_add _)

variable [Im.Boundaryless]

omit [IsManifold Im ∞ P] in
/-- In the canonical trivialization at `x`, the coordinate derivative of `df` at `x` is the
critical Hessian (verbatim copy of Tau Ceti's
`TauCeti.mvfderiv_trivializationAt_mvfderiv_apply_apply`, Hirsch, *Differential Topology*,
Ch. 6, §1). -/
theorem mvfderiv_trivializationAt_mvfderiv_eq [IsManifold Im 2 P] {x : P}
    (hf : ContMDiffAt Im 𝓘(ℝ) 2 f x) (v w : TangentSpace Im x) :
    mvfderiv Im (fun y ↦ (trivializationAt (F →L[ℝ] ℝ) (fun y : P ↦ TangentSpace Im y →L[ℝ] ℝ) x
        ⟨y, mvfderiv Im f y⟩).2) x v w = criticalHessian Im f x v w := by
  set t := trivializationAt F (TangentSpace Im) x
  have hd : MDifferentiableAt Im 𝓘(ℝ, F →L[ℝ] ℝ)
      (fun y ↦ mvfderiv Im f y ∘L t.symmL ℝ y) x := by
    have h := (hf.mfderiv_const (m := 1) le_rfl).mdifferentiableAt one_ne_zero
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      TangentBundle.continuousLinearMapAt_model_space]
    rfl
  simp only [CotangentBundle.trivializationAt_mk_snd]
  rw [← mvfderiv_clm_apply_const hd w v, ← mvfderiv_mvfderiv_extend_eq_criticalHessian hf v w,
    Manifold.extend_eq_trivializationAt_symm]
  refine congrArg (· v) (EventuallyEq.mvfderiv_eq (F := ℝ) ?_)
  filter_upwards [t.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)]
    with y hy
  exact congrArg (mvfderiv Im f y) (t.symmL_apply (R := ℝ) hy w)

/-- **The derivative of `c df` at a point where `f` is `C²`.** Read in the preferred chart of
`T*P` at `(q, c df_q)`, the section `q ↦ (q, c df_q)` has derivative `u ↦ (u, c Hess_q f u)`. -/
theorem hasMFDerivAt_scaledDifferential (hf : ContMDiff Im 𝓘(ℝ) ∞ f) (c : ℝ) (q : P) :
    HasMFDerivAt Im (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (scaledDifferential (Im := Im) f c) q
      ((ContinuousLinearMap.id ℝ F).prod (c • criticalHessian Im f q)) := by
  have hf2 : ContMDiffAt Im 𝓘(ℝ) 2 f q := (hf q).of_le (by simp)
  set τ : P → F →L[ℝ] ℝ := fun y ↦
    (trivializationAt (F →L[ℝ] ℝ) (fun y : P ↦ TangentSpace Im y →L[ℝ] ℝ) q
      ⟨y, mvfderiv Im f y⟩).2 with hτ
  have hτd : MDifferentiableAt Im 𝓘(ℝ, F →L[ℝ] ℝ) τ q := by
    have h := (hf2.mfderiv_const (m := 1) le_rfl).mdifferentiableAt one_ne_zero
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp only [hτ, CotangentBundle.trivializationAt_mk_snd, inTangentCoordinates,
      ContinuousLinearMap.inCoordinates, TangentBundle.continuousLinearMapAt_model_space]
    rfl
  have hτH : mfderiv Im 𝓘(ℝ, F →L[ℝ] ℝ) τ q = criticalHessian Im f q := by
    refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    exact mvfderiv_trivializationAt_mvfderiv_eq hf2 v w
  have h1 : HasMFDerivAt Im (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (fun y ↦ (y, c • τ y)) q
      ((ContinuousLinearMap.id ℝ F).prod (c • criticalHessian Im f q)) := by
    have h := (hasMFDerivAt_id (I := Im) q).prodMk (hτd.hasMFDerivAt.const_smul c)
    rw [hτH] at h
    exact h
  refine ⟨(continuous_scaledDifferential hf c).continuousAt, ?_⟩
  have hw : writtenInExtChartAt Im (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) q
      (scaledDifferential (Im := Im) f c) =
      writtenInExtChartAt Im (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) q (fun y ↦ (y, c • τ y)) := by
    funext y
    simp only [writtenInExtChartAt, Function.comp_apply]
    rw [CotangentBundle.extChartAt_apply, extChartAt_prod]
    refine Prod.ext rfl ?_
    simp only [scaledDifferential, hτ, CotangentBundle.trivializationAt_mk_snd,
      PartialEquiv.prod_coe, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    rfl
  rw [hw]
  exact h1.2

end JainFirst.Unconditional.ProductModel.Parity
