module

public import TauCeti.Analysis.Calculus.Morse.Prod
public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Index
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.Data.Fintype.Option

/-!
# Separated sums of Morse functions on finite products

Manuscript (`paper/v2_simplified_main/torus_generation_route.tex`, §4.2, proof of
Lemma "Products of weighted trines", `lem:vertex-product-hf`): *Use the separated sum of the
ordinary projective quadratic Morse functions.* The product brane is a finite product
`∀ v, L_v` of copies of one manifold, so we need the elementary facts about a separated sum
`p ↦ ∑ v, f v (p v)` on the product manifold `ι → M`, with its product atlas
(`ModelWithCorners.pi`): its critical points are the tuples of critical points of the
summands, it is Morse if every summand is, and its Morse index at a critical tuple is the sum
of the factor indices (Audin–Damian, *Morse Theory and Floer Homology*, Chapter 1).

Tau Ceti has the binary statements (`TauCeti.IsMorse.comp_fst_add_comp_snd`) and the case of
one-variable summands (`TauCeti.Analysis.Calculus.Morse.Pi`); this file proves the finite
product with summands on an arbitrary model `𝓘(ℝ, F)`.

* `ProductModel.sigNeg_pi`: the negative index of inertia of `QuadraticMap.pi` is additive.
* `ProductModel.fderiv_fderiv_sum_apply`, `ProductModel.hessianQuadraticForm_sum`: the second
  derivative of a separated sum on `ι → F` is block diagonal.
* `ProductModel.isNondegenerateCriticalPoint_sum_iff`, `ProductModel.morseIndex_sum`.
* `ProductModel.mem_criticalPoints_piSum_iff`, `ProductModel.isMorse_piSum`,
  `ProductModel.manifoldMorseIndex_piSum`: the manifold statements for `piSum f`.
-/

@[expose] public noncomputable section

open Function Set Filter Topology
open scoped ContDiff Manifold BigOperators

namespace JainFirst.Unconditional.ProductModel

open TauCeti

set_option autoImplicit false

/-! ### The negative index of inertia of an orthogonal finite product -/

section Signature

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]

/-- The orthogonal product over `Option α` is the binary product of the `none` factor with the
orthogonal product over `α`. -/
private def piOptionIsometryEquiv {α : Type*} [Fintype α] (Q : Option α → QuadraticForm ℝ M) :
    (QuadraticMap.pi Q).IsometryEquiv ((Q none).prod (QuadraticMap.pi fun a ↦ Q (some a))) where
  toLinearEquiv := LinearEquiv.piOptionEquivProd ℝ
  map_app' x := by
    simp [QuadraticMap.pi_apply, Fintype.sum_option, LinearEquiv.piOptionEquivProd,
      Equiv.piOptionEquivProd]

/-- Reindexing an orthogonal product along an equivalence of finite index types. -/
private def piCongrLeftIsometryEquiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (Q : β → QuadraticForm ℝ M) :
    (QuadraticMap.pi fun a ↦ Q (e a)).IsometryEquiv (QuadraticMap.pi Q) where
  toLinearEquiv := LinearEquiv.piCongrLeft' ℝ (fun _ : α ↦ M) e
  map_app' x := by
    simp only [QuadraticMap.pi_apply]
    rw [← e.sum_comp]
    simp

/-- **The negative index of inertia of an orthogonal finite product is the sum of the negative
indices of the factors.** The binary case is `QuadraticForm.sigNeg_prod` (Tau Ceti). -/
theorem sigNeg_pi {ι : Type*} [Fintype ι] (Q : ι → QuadraticForm ℝ M) :
    sigNeg (QuadraticMap.pi Q) = ∑ i, sigNeg (Q i) := by
  revert Q
  refine Fintype.induction_empty_option
    (P := fun ι _ ↦ ∀ Q : ι → QuadraticForm ℝ M, sigNeg (QuadraticMap.pi Q) = ∑ i, sigNeg (Q i))
    ?_ ?_ ?_ ι
  · intro α β _ e ih Q
    let : Fintype α := Fintype.ofEquiv β e.symm
    have h := (QuadraticMap.Equivalent.sigNeg_eq ⟨piCongrLeftIsometryEquiv e Q⟩).symm
    rw [h, ih (fun a ↦ Q (e a))]
    exact e.sum_comp (fun b ↦ sigNeg (Q b))
  · intro Q
    have hle : sigNeg (QuadraticMap.pi Q) ≤ Module.finrank ℝ (PEmpty → M) := by
      simpa only [sigPos_neg] using sigPos_le_finrank (-(QuadraticMap.pi Q))
    have h0 : Module.finrank ℝ (PEmpty → M) = 0 := Module.finrank_zero_of_subsingleton
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  · intro α _ ih Q
    rw [QuadraticMap.Equivalent.sigNeg_eq ⟨piOptionIsometryEquiv Q⟩,
      QuadraticForm.sigNeg_prod, ih, Fintype.sum_option]

end Signature

/-! ### Separated sums on a finite product of normed spaces -/

section Calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} [Fintype ι] {g : ι → F → ℝ} {y : ι → F}

/-- The first derivative of a separated sum. -/
theorem hasFDerivAt_sum_comp_apply {g' : ι → F →L[ℝ] ℝ}
    (hg : ∀ i, HasFDerivAt (g i) (g' i) (y i)) :
    HasFDerivAt (fun z : ι → F ↦ ∑ i, g i (z i))
      (∑ i, (g' i).comp (ContinuousLinearMap.proj i)) y :=
  HasFDerivAt.fun_sum fun i _ ↦ (hg i).comp y (hasFDerivAt_apply i y)

theorem fderiv_sum_comp_apply (hg : ∀ i, DifferentiableAt ℝ (g i) (y i)) :
    fderiv ℝ (fun z : ι → F ↦ ∑ i, g i (z i)) y =
      ∑ i, (fderiv ℝ (g i) (y i)).comp (ContinuousLinearMap.proj i) :=
  (hasFDerivAt_sum_comp_apply fun i ↦ (hg i).hasFDerivAt).fderiv

/-- **Critical points of a separated sum** are the tuples of critical points. -/
theorem fderiv_sum_comp_apply_eq_zero_iff [DecidableEq ι]
    (hg : ∀ i, DifferentiableAt ℝ (g i) (y i)) :
    fderiv ℝ (fun z : ι → F ↦ ∑ i, g i (z i)) y = 0 ↔ ∀ i, fderiv ℝ (g i) (y i) = 0 := by
  rw [fderiv_sum_comp_apply hg]
  constructor
  · intro h i
    ext v
    have := congrArg (fun L : (ι → F) →L[ℝ] ℝ ↦ L (Pi.single i v)) h
    simp only [_root_.sum_apply, ContinuousLinearMap.coe_comp, comp_apply,
      ContinuousLinearMap.proj_apply, _root_.zero_apply] at this
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero])
      (by simp), Pi.single_eq_same] at this
    simpa using this
  · intro h
    simp [h]

/-- **The second derivative of a separated sum is block diagonal.** -/
theorem fderiv_fderiv_sum_apply (hg : ∀ i, ContDiffAt ℝ 2 (g i) (y i)) (v w : ι → F) :
    fderiv ℝ (fderiv ℝ (fun z : ι → F ↦ ∑ i, g i (z i))) y v w =
      ∑ i, fderiv ℝ (fderiv ℝ (g i)) (y i) (v i) (w i) := by
  let P : ι → (F →L[ℝ] ℝ) →L[ℝ] ((ι → F) →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.compL ℝ (ι → F) F ℝ).flip (ContinuousLinearMap.proj i)
  have hev : fderiv ℝ (fun z : ι → F ↦ ∑ i, g i (z i)) =ᶠ[𝓝 y]
      fun z ↦ ∑ i, P i (fderiv ℝ (g i) (z i)) := by
    have h : ∀ i, ∀ᶠ z : ι → F in 𝓝 y, DifferentiableAt ℝ (g i) (z i) := fun i ↦
      (continuous_apply i).continuousAt.eventually
        ((((hg i).of_le (by norm_num)).eventually (by norm_num)).mono
          fun _ hz ↦ hz.differentiableAt one_ne_zero)
    filter_upwards [eventually_all.2 h] with z hz
    rw [fderiv_sum_comp_apply hz]
    rfl
  have hD : HasFDerivAt (fun z : ι → F ↦ ∑ i, P i (fderiv ℝ (g i) (z i)))
      (∑ i, (P i).comp ((fderiv ℝ (fderiv ℝ (g i)) (y i)).comp (ContinuousLinearMap.proj i)))
      y := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    exact (P i).hasFDerivAt.comp y
      (((hg i).hasFDerivAt_fderiv le_rfl).comp y (hasFDerivAt_apply i y))
  rw [hev.fderiv_eq, hD.fderiv]
  simp [P]

/-- The Hessian quadratic form of a separated sum is the orthogonal product of the factor
Hessians. -/
theorem hessianQuadraticForm_sum (hg : ∀ i, ContDiffAt ℝ 2 (g i) (y i)) :
    hessianQuadraticForm (fun z : ι → F ↦ ∑ i, g i (z i)) y =
      QuadraticMap.pi fun i ↦ hessianQuadraticForm (g i) (y i) := by
  ext v
  rw [hessianQuadraticForm_apply, fderiv_fderiv_sum_apply hg, QuadraticMap.pi_apply]
  simp

/-- **The Morse index of a separated sum is additive.** -/
theorem morseIndex_sum [FiniteDimensional ℝ F] (hg : ∀ i, ContDiffAt ℝ 2 (g i) (y i)) :
    morseIndex (fun z : ι → F ↦ ∑ i, g i (z i)) y = ∑ i, morseIndex (g i) (y i) := by
  simp only [morseIndex_def, hessianQuadraticForm_sum hg, sigNeg_pi]

/-- **Nondegenerate critical points of a separated sum** are the tuples of nondegenerate
critical points. -/
theorem isNondegenerateCriticalPoint_sum_iff [FiniteDimensional ℝ F]
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (y i)) :
    IsNondegenerateCriticalPoint (fun z : ι → F ↦ ∑ i, g i (z i)) y ↔
      ∀ i, IsNondegenerateCriticalPoint (g i) (y i) := by
  classical
  have hd : ∀ i, DifferentiableAt ℝ (g i) (y i) := fun i ↦ (hg i).differentiableAt two_ne_zero
  have hc : ContDiffAt ℝ 2 (fun z : ι → F ↦ ∑ i, g i (z i)) y :=
    ContDiffAt.sum fun i _ ↦ (hg i).comp y (contDiffAt_apply ℝ (fun _ ↦ F) i y)
  simp only [isNondegenerateCriticalPoint_iff_separatingLeft,
    fderiv_sum_comp_apply_eq_zero_iff hd]
  constructor
  · rintro ⟨-, h0, hsep⟩ i
    refine ⟨hg i, h0 i, fun a ha ↦ ?_⟩
    have h := hsep (Pi.single i a) fun w ↦ ?_
    · simpa using congrFun h i
    · simp only [ContinuousLinearMap.toBilinForm_apply, fderiv_fderiv_sum_apply hg]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simpa [ContinuousLinearMap.toBilinForm_apply] using ha (w i)
  · intro h
    refine ⟨hc, fun i ↦ (h i).2.1, fun v hv ↦ funext fun i ↦ (h i).2.2 (v i) fun a ↦ ?_⟩
    have := hv (Pi.single i a)
    simp only [ContinuousLinearMap.toBilinForm_apply, fderiv_fderiv_sum_apply hg] at this
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)] at this
    simpa [ContinuousLinearMap.toBilinForm_apply] using this

end Calculus

/-! ### Separated sums on a finite product manifold -/

section Manifold

variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] {ι : Type*} [Fintype ι]

/-- The product atlas on `ι → M`. -/
abbrev piModel (F ι : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] :=
  ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ, F)

/-- **The separated sum** `p ↦ ∑ i, f i (p i)` on the finite product `ι → M`. -/
def piSum (f : ι → M → ℝ) (p : ι → M) : ℝ :=
  ∑ i, f i (p i)

/-- In the preferred product chart the separated sum is the separated sum of the coordinate
expressions of the summands. -/
theorem piSum_comp_extChartAt_symm (f : ι → M → ℝ) (p : ι → M) :
    piSum f ∘ (extChartAt (piModel F ι) p).symm =
      fun z ↦ ∑ i, (f i ∘ (extChartAt 𝓘(ℝ, F) (p i)).symm) (z i) := by
  funext z
  simp only [comp_apply, piSum, extChartAt_pi, PartialEquiv.pi_symm_apply]

theorem extChartAt_piModel_self (p : ι → M) :
    extChartAt (piModel F ι) p p = fun i ↦ extChartAt 𝓘(ℝ, F) (p i) (p i) :=
  funext fun i ↦ extChartAt_pi_apply (I := fun _ : ι ↦ 𝓘(ℝ, F)) p p i

variable {f : ι → M → ℝ}

omit [Fintype ι] in
private theorem contDiffAt_chart (hf : ∀ i, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) 2 (f i)) (p : ι → M) (i : ι) :
    ContDiffAt ℝ 2 (f i ∘ (extChartAt 𝓘(ℝ, F) (p i)).symm) (extChartAt 𝓘(ℝ, F) (p i) (p i)) :=
  contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.1 (hf i (p i))

/-- The separated sum of smooth functions is smooth. -/
theorem contMDiff_piSum {n : WithTop ℕ∞} (hf : ∀ i, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) n (f i)) :
    ContMDiff (piModel F ι) 𝓘(ℝ) n (piSum f) :=
  ContMDiff.sum fun i _ ↦ (hf i).comp (contMDiff_apply (Ii := fun _ : ι ↦ 𝓘(ℝ, F)))

/-- **Critical points of a separated sum** on a finite product manifold. -/
theorem mem_criticalPoints_piSum_iff (hf : ∀ i, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) 2 (f i)) {p : ι → M} :
    p ∈ criticalPoints (piModel F ι) (piSum f) ↔
      ∀ i, p i ∈ criticalPoints 𝓘(ℝ, F) (f i) := by
  classical
  rw [mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero, piSum_comp_extChartAt_symm,
    extChartAt_piModel_self, fderiv_sum_comp_apply_eq_zero_iff
      fun i ↦ (contDiffAt_chart hf p i).differentiableAt two_ne_zero]
  simp only [mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero]

/-- **Nondegenerate critical points of a separated sum** are the tuples of nondegenerate critical
points of the summands. -/
theorem isManifoldNondegenerateCriticalPoint_piSum_iff [FiniteDimensional ℝ F]
    (hf : ∀ i, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) 2 (f i)) {p : ι → M} :
    IsManifoldNondegenerateCriticalPoint (piModel F ι) (piSum f) p ↔
      ∀ i, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, F) (f i) (p i) := by
  rw [isManifoldNondegenerateCriticalPoint_iff, piSum_comp_extChartAt_symm,
    extChartAt_piModel_self, isNondegenerateCriticalPoint_sum_iff (contDiffAt_chart hf p)]
  simp only [isManifoldNondegenerateCriticalPoint_iff]

/-- **A separated sum of Morse functions is Morse** on the finite product manifold. -/
theorem isMorse_piSum [FiniteDimensional ℝ F] (hf : ∀ i, IsMorse 𝓘(ℝ, F) (f i)) :
    IsMorse (piModel F ι) (piSum f) := by
  have hs : ∀ i, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) 2 (f i) := fun i ↦ (hf i).contMDiff.of_le (by simp)
  rw [← isMorseOn_univ, isMorseOn_iff_criticalPoints]
  refine ⟨(contMDiff_piSum fun i ↦ (hf i).contMDiff).contMDiffOn, fun p _ hp ↦ ?_⟩
  refine (isManifoldNondegenerateCriticalPoint_piSum_iff hs).2 fun i ↦ ?_
  exact (hf i).isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    ((mem_criticalPoints_piSum_iff hs).1 hp i)

/-- **The Morse index of a separated sum** is the sum of the Morse indices of the summands. -/
theorem manifoldMorseIndex_piSum [FiniteDimensional ℝ F]
    (hf : ∀ i, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) 2 (f i)) (p : ι → M) :
    manifoldMorseIndex (piModel F ι) (piSum f) p =
      ∑ i, manifoldMorseIndex 𝓘(ℝ, F) (f i) (p i) := by
  rw [manifoldMorseIndex_def, piSum_comp_extChartAt_symm, extChartAt_piModel_self,
    morseIndex_sum (contDiffAt_chart hf p)]
  simp only [manifoldMorseIndex_def]

end Manifold

end JainFirst.Unconditional.ProductModel
