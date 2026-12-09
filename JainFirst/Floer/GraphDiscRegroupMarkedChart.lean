module

public import JainFirst.Floer.GraphDiscNativeMarkedChart
public import JainFirst.Floer.GraphDiscRegroupRegularity
import all JainFirst.Floer.GraphDiscNativeMarkedChart

/-!
# Native marked zero charts in the original regrouped source

An invertible change of all raw source slots transports the actual marked
slice, and an invertible target map preserves precisely its nonlinear
zeros.  Composing a given native quotient chart with this homeomorphism
therefore retains the same physical representative and source variables.
The statements keep the original nonlinear residual explicit.
-/

@[expose] public noncomputable section

open Function Set Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X X' Y Y' : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

/-- The kernel of the actual transported normalization is boundedly
equivalent to the original slice, by the very same source map. -/
def graphDiscRegroupSliceEquiv (G : X' ≃L[ℝ] X) (σ : X →L[ℝ] (ℝ × ℝ)) :
    (σ.comp G.toContinuousLinearMap).ker ≃L[ℝ] σ.ker := by
  let S := (σ.comp G.toContinuousLinearMap).ker
  let f := (G.toContinuousLinearMap.comp S.subtypeL).codRestrict σ.ker
    (fun x ↦ x.property)
  let g := (G.symm.toContinuousLinearMap.comp σ.ker.subtypeL).codRestrict S (by
    intro x
    change σ (G (G.symm x.val)) = 0
    rw [G.apply_symm_apply]
    exact x.property)
  exact ContinuousLinearEquiv.equivOfInverse f g
    (fun x ↦ Subtype.ext (G.symm_apply_apply x.val))
    (fun x ↦ Subtype.ext (G.apply_symm_apply x.val))

/-- No source representative changes when passing to the original slice. -/
theorem graphDiscRegroupSliceEquiv_val (G : X' ≃L[ℝ] X)
    (σ : X →L[ℝ] (ℝ × ℝ)) (x : (σ.comp G.toContinuousLinearMap).ker) :
    (graphDiscRegroupSliceEquiv G σ x).val = G x.val := rfl

/-- The inverse slice map is the inverse of the same raw-slot transport. -/
theorem graphDiscRegroupSliceEquiv_symm_val (G : X' ≃L[ℝ] X)
    (σ : X →L[ℝ] (ℝ × ℝ)) (x : σ.ker) :
    ((graphDiscRegroupSliceEquiv G σ).symm x).val = G.symm x.val := rfl

/-- Invertible source and target transports identify the exact nonlinear
zero spaces inside the actual marked slices. -/
def graphDiscRegroupSlicedZeroHomeomorph (G : X' ≃L[ℝ] X)
    (T : Y ≃L[ℝ] Y') (σ : X →L[ℝ] (ℝ × ℝ)) (f : X → Y) :
    {x : (σ.comp G.toContinuousLinearMap).ker // T (f (G x.val)) = 0} ≃ₜ
      {x : σ.ker // f x.val = 0} := by
  let H := graphDiscRegroupSliceEquiv G σ
  have he (x : X') : T (f (G x)) = 0 ↔ f (G x) = 0 := by
    rw [← T.map_zero, T.injective.eq_iff]
  have hf (x : {x : (σ.comp G.toContinuousLinearMap).ker // T (f (G x.val)) = 0}) :
      f (H x.val).val = 0 := (he x.val.val).1 x.property
  have hg (x : {x : σ.ker // f x.val = 0}) :
      T (f (G (H.symm x.val).val)) = 0 := by
    rw [graphDiscRegroupSliceEquiv_symm_val, G.apply_symm_apply, x.property, T.map_zero]
  exact {
    toFun := fun x ↦ ⟨H x.val, hf x⟩
    invFun := fun x ↦ ⟨H.symm x.val, hg x⟩
    left_inv := fun x ↦ Subtype.ext (H.symm_apply_apply x.val)
    right_inv := fun x ↦ Subtype.ext (H.apply_symm_apply x.val)
    continuous_toFun := (H.continuous.comp continuous_subtype_val).subtype_mk hf
    continuous_invFun := (H.symm.continuous.comp continuous_subtype_val).subtype_mk hg }

/-- The nonlinear zero-space identification reads the same original raw
source vector, not another solution with the same marked value. -/
theorem graphDiscRegroupSlicedZeroHomeomorph_val (G : X' ≃L[ℝ] X)
    (T : Y ≃L[ℝ] Y') (σ : X →L[ℝ] (ℝ × ℝ)) (f : X → Y)
    (x : {x : (σ.comp G.toContinuousLinearMap).ker // T (f (G x.val)) = 0}) :
    (graphDiscRegroupSlicedZeroHomeomorph G T σ f x).val.val = G x.val.val := rfl

variable {Q : Type} [TopologicalSpace Q]

/-- A native conformal quotient chart pulled back to the original
regrouped completed slice and its actual nonlinear residual. -/
def graphDiscRegroupMarkedOpenChart (G : X' ≃L[ℝ] X)
    (T : Y ≃L[ℝ] Y') (σ : X →L[ℝ] (ℝ × ℝ)) (f : X → Y)
    (e : OpenPartialHomeomorph {x : σ.ker // f x.val = 0} Q) :
    OpenPartialHomeomorph
      {x : (σ.comp G.toContinuousLinearMap).ker // T (f (G x.val)) = 0} Q :=
  (graphDiscRegroupSlicedZeroHomeomorph G T σ f).toOpenPartialHomeomorph.trans e

/-- Quotient values are those of the given chart on the exact transported
zero, so every retained representative readback is preserved. -/
theorem graphDiscRegroupMarkedOpenChart_apply (G : X' ≃L[ℝ] X)
    (T : Y ≃L[ℝ] Y') (σ : X →L[ℝ] (ℝ × ℝ)) (f : X → Y)
    (e : OpenPartialHomeomorph {x : σ.ker // f x.val = 0} Q)
    (x : {x : (σ.comp G.toContinuousLinearMap).ker // T (f (G x.val)) = 0}) :
    graphDiscRegroupMarkedOpenChart G T σ f e x =
      e (graphDiscRegroupSlicedZeroHomeomorph G T σ f x) := rfl

/-- A factor source neighborhood becomes exactly its inverse image
under the original raw-slot regrouping. -/
theorem graphDiscRegroupMarkedOpenChart_source (G : X' ≃L[ℝ] X)
    (T : Y ≃L[ℝ] Y') (σ : X →L[ℝ] (ℝ × ℝ)) (f : X → Y)
    (e : OpenPartialHomeomorph {x : σ.ker // f x.val = 0} Q)
    (U : Set X) (he : e.source = {x | x.val.val ∈ U}) :
    (graphDiscRegroupMarkedOpenChart G T σ f e).source =
      {x | G x.val.val ∈ U} := by
  ext x
  simp only [graphDiscRegroupMarkedOpenChart, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, Set.mem_inter_iff, Set.mem_univ,
    true_and, Set.mem_preimage, he, Set.mem_ofPred_eq]
  rfl

/-- The native quotient target is unchanged by the invertible original
source transport. -/
theorem graphDiscRegroupMarkedOpenChart_target (G : X' ≃L[ℝ] X)
    (T : Y ≃L[ℝ] Y') (σ : X →L[ℝ] (ℝ × ℝ)) (f : X → Y)
    (e : OpenPartialHomeomorph {x : σ.ker // f x.val = 0} Q) :
    (graphDiscRegroupMarkedOpenChart G T σ f e).target = e.target := by
  simp only [graphDiscRegroupMarkedOpenChart, OpenPartialHomeomorph.trans_target,
    Homeomorph.toOpenPartialHomeomorph_target, Set.preimage_univ, Set.inter_univ]

end JainFirst.NativeInterface.V2
