module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Local inverse coordinates for a spatial fibre map, retaining its base
feature as the first coordinate. -/

public noncomputable section

open Set
open scoped ContDiff

namespace JainFirst.NativeInterface

variable {A E F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_fibreCoordinateLocalInverse {f : A × E → F} {O : Set (A × E)} {q : A × E}
    (hO : IsOpen O) (hfO : ContDiffOn ℝ ∞ f O) (hq : q ∈ O) (L : E ≃L[ℝ] F)
    (hL : ∀ v, fderiv ℝ f q (0, v) = L v) :
    ∃ e : OpenPartialHomeomorph (A × E) (A × F), q ∈ e.source ∧
      (∀ z, e z = (z.1, f z)) ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hf := (hfO q hq).contDiffAt (hO.mem_nhds hq)
  let La := (fderiv ℝ f q).comp (ContinuousLinearMap.inl ℝ A E)
  let Lprod := (ContinuousLinearEquiv.refl ℝ A).skewProd L La
  let g : A × E → A × F := fun z ↦ (z.1, f z)
  have hfd := (hf.differentiableAt (by simp)).hasFDerivAt
  have hMap : Lprod.toContinuousLinearMap =
      (ContinuousLinearMap.fst ℝ A E).prod (fderiv ℝ f q) := by
    apply ContinuousLinearMap.ext
    intro z
    refine Prod.ext rfl ?_
    change L z.2 + La z.1 = fderiv ℝ f q z
    rw [← hL]
    change fderiv ℝ f q (0,z.2) + fderiv ℝ f q (z.1,0) = _
    rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]
  have hD : HasFDerivAt g Lprod.toContinuousLinearMap q := by
    rw [hMap]
    exact (ContinuousLinearMap.fst ℝ A E).hasFDerivAt.prodMk hfd
  have hg : ContDiffAt ℝ ∞ g q := contDiffAt_fst.prodMk hf
  have hgO : ContDiffOn ℝ ∞ g O := contDiffOn_fst.prodMk hfO
  let U := O ∩ {z | (fderiv ℝ g z).IsInvertible}
  have hCd : ContinuousOn (fderiv ℝ g) O := (hgO.fderiv_of_isOpen (m := 0) hO (by simp)).continuousOn
  have hU : IsOpen U :=
    hCd.isOpen_inter_preimage hO ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hqU : q ∈ U := ⟨hq, ⟨Lprod, hD.fderiv.symm⟩⟩
  let e := hg.toOpenPartialHomeomorph g hD (by simp)
  let E' := e.restrOpen U hU
  have he : (E' : A × E → A × F) = g := rfl
  refine ⟨E', ⟨hg.mem_toOpenPartialHomeomorph_source hD (by simp), hqU⟩, congrFun he, ?_⟩
  intro y hy
  have hx : E'.symm y ∈ U := (E'.map_target hy).2
  have hc := (hgO _ hx.1).contDiffAt (hO.mem_nhds hx.1)
  obtain ⟨K, hK⟩ := hx.2
  have hk : HasFDerivAt g K.toContinuousLinearMap (E'.symm y) := by
    rw [hK]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  rw [← he] at hk hc
  exact (E'.contDiffAt_symm hy hk hc).contDiffWithinAt

end JainFirst.NativeInterface
