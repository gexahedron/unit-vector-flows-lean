module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.CharP.Two

/-!
# Finite weighted boundaries on the original generator carriers

The source and target carrier may differ. Every operator below is defined by
the complete supplied dependent fibre, with source columns and target rows.
The intermediate sums retain all generators and all ordered pairs. The two
boundary identities do not assume that either endpoint operator squares to
zero. The geometric inputs are the original finite fibres, their original
weights and the weighted boundary sum on those same fibres.

Native continuation input is the positive end. To read a native trajectory
from its negative end to its positive end, reverse its two endpoint indices.
`countMatrix_reverse` makes this a literal matrix transpose; the final two
lemmas transport the operator equations, including composition order.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace JainFirst.Pairwise.FiniteWeightedBoundary

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {I O M K : Type*} [CommRing K]

/-- Full weighted fibre count. The first fibre index is the source. -/
def countMatrix (F : I → O → Type*) [∀ i o, Fintype (F i o)]
    (w : ∀ i o, F i o → K) : Matrix O I K :=
  fun o i ↦ ∑ u : F i o, w i o u

/-- The operator of the same matrix, not a separately chosen linear map. -/
def countLinearMap [Fintype I] (F : I → O → Type*)
    [∀ i o, Fintype (F i o)] (w : ∀ i o, F i o → K) :
    (I → K) →ₗ[K] (O → K) := (countMatrix F w).mulVecLin

/-- A weight-preserving equivalence of complete original fibres preserves
the literal matrix. It does not discard components or boundary multiplicity. -/
theorem countMatrix_eq_of_fibreEquiv
    (F G : I → O → Type*) [∀ i o, Fintype (F i o)] [∀ i o, Fintype (G i o)]
    (wF : ∀ i o, F i o → K) (wG : ∀ i o, G i o → K)
    (e : ∀ i o, F i o ≃ G i o)
    (hw : ∀ i o u, wF i o u = wG i o (e i o u)) :
    countMatrix F wF = countMatrix G wG := by
  ext o i
  exact Fintype.sum_equiv (e i o) _ _ (hw i o)

/-- The native identity-face result gives an empty off-diagonal fibre and
exactly one diagonal solution of weight one. Its complete count is the
identity matrix, without an additional matrix-normalization hypothesis. -/
theorem countMatrix_eq_one_of_identity_fibres [DecidableEq I]
    (F : I → I → Type*) [∀ i j, Fintype (F i j)]
    (w : ∀ i j, F i j → K)
    (hOff : ∀ i j, i ≠ j → IsEmpty (F i j))
    (hDiag : ∀ i, ∃ u : F i i, (∀ v : F i i, v = u) ∧ w i i u = 1) :
    countMatrix F w = (1 : Matrix I I K) := by
  ext j i
  by_cases hji : j = i
  · subst j
    obtain ⟨u, huniq, hw⟩ := hDiag i
    let : Unique (F i i) := ⟨⟨u⟩, huniq⟩
    simp only [countMatrix, Fintype.sum_unique, Matrix.one_apply, ↓reduceIte]
    exact (congrArg (w i i) (huniq default)).trans hw
  · let : IsEmpty (F i j) := hOff i j (Ne.symm hji)
    simp [countMatrix, hji]

/-- Reversing the endpoint convention transposes every complete count.
In particular this applies to rectangular moving-continuation fibres. -/
theorem countMatrix_reverse (F : I → O → Type*)
    [∀ i o, Fintype (F i o)] (w : ∀ i o, F i o → K) :
    countMatrix (fun o i ↦ F i o) (fun o i u ↦ w i o u) =
      (countMatrix F w).transpose := rfl

/-- Complete ordered two-level fibre. The first component starts at i,
and the second ends at o, with their full common generator retained. -/
abbrev PairFibre (A : I → M → Type*) (B : M → O → Type*) (i : I) (o : O) :=
  Σ m : M, A i m × B m o

/-- Product in row/column multiplication order: the later map is on the left. -/
def pairWeight {A : I → M → Type*} {B : M → O → Type*}
    (wA : ∀ i m, A i m → K) (wB : ∀ m o, B m o → K)
    {i : I} {o : O} (u : PairFibre A B i o) : K :=
  wB u.1 o u.2.2 * wA i u.1 u.2.1

/-- The sum over the actual two-level carrier is exactly the entry of the
composition of its two literal weighted count matrices. -/
theorem pair_sum [Fintype M]
    (A : I → M → Type*) (B : M → O → Type*)
    [∀ i m, Fintype (A i m)] [∀ m o, Fintype (B m o)]
    (wA : ∀ i m, A i m → K) (wB : ∀ m o, B m o → K) (i : I) (o : O) :
    (∑ u : PairFibre A B i o, pairWeight wA wB u) =
      (countMatrix B wB * countMatrix A wA) o i := by
  classical
  let F (m : M) (u : A i m × B m o) := wB m o u.2 * wA i m u.1
  change (∑ u : (Σ m : M, A i m × B m o), F u.1 u.2) = _
  rw [Fintype.sum_sigma' F]
  simp only [Fintype.sum_prod_type, F, countMatrix, Matrix.mul_apply,
    ← Finset.mul_sum, ← Finset.sum_mul]

section ChainMap

variable [Fintype I] [Fintype O]
  (RIn : I → I → Type*) (C : I → O → Type*) (ROut : O → O → Type*)
  [∀ i j, Fintype (RIn i j)] [∀ i o, Fintype (C i o)]
  [∀ o p, Fintype (ROut o p)]
  (wIn : ∀ i j, RIn i j → K) (wC : ∀ i o, C i o → K)
  (wOut : ∀ o p, ROut o p → K)

/-- The two original types of end breaking, with distinct tags. -/
abbrev ChainBoundary (i : I) (o : O) :=
  PairFibre RIn C i o ⊕ PairFibre C ROut i o

def chainBoundaryWeight {i : I} {o : O} (u : ChainBoundary RIn C ROut i o) : K :=
  Sum.elim (pairWeight wIn wC) (pairWeight wC wOut) u

theorem chainBoundary_sum (i : I) (o : O) :
    (∑ u : ChainBoundary RIn C ROut i o, chainBoundaryWeight RIn C ROut wIn wC wOut u) =
      (countMatrix C wC * countMatrix RIn wIn) o i +
        (countMatrix ROut wOut * countMatrix C wC) o i := by
  classical
  simp only [ChainBoundary, chainBoundaryWeight, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, pair_sum]

/-- A vanishing weighted boundary gives the actual rectangular matrix
equation. Both differentials and the continuation map are the given counts. -/
theorem chainMap_matrix_of_boundary_sum [CharP K 2]
    (hzero : ∀ i o,
      (∑ u : ChainBoundary RIn C ROut i o, chainBoundaryWeight RIn C ROut wIn wC wOut u) = 0) :
    countMatrix C wC * countMatrix RIn wIn =
      countMatrix ROut wOut * countMatrix C wC := by
  ext o i
  apply CharTwo.add_eq_zero.mp
  exact (chainBoundary_sum RIn C ROut wIn wC wOut i o).symm.trans (hzero i o)

/-- The same identity on the original finite free modules. -/
theorem chainMap_of_boundary_sum [CharP K 2]
    (hzero : ∀ i o,
      (∑ u : ChainBoundary RIn C ROut i o, chainBoundaryWeight RIn C ROut wIn wC wOut u) = 0) :
    (countLinearMap C wC).comp (countLinearMap RIn wIn) =
      (countLinearMap ROut wOut).comp (countLinearMap C wC) := by
  simpa only [countLinearMap, Matrix.mulVecLin_mul] using
    congrArg (fun A : Matrix O I K ↦ A.mulVecLin)
      (chainMap_matrix_of_boundary_sum RIn C ROut wIn wC wOut hzero)

/-- Direct application to the complete geometric boundary, using its
original tag equivalence and exact sewing weights. -/
theorem chainMap_of_boundary_equiv [CharP K 2]
    (Boundary : I → O → Type*) [∀ i o, Fintype (Boundary i o)]
    (wBoundary : ∀ i o, Boundary i o → K)
    (e : ∀ i o, Boundary i o ≃ ChainBoundary RIn C ROut i o)
    (hw : ∀ i o u,
      wBoundary i o u = chainBoundaryWeight RIn C ROut wIn wC wOut (e i o u))
    (hzero : ∀ i o, (∑ u : Boundary i o, wBoundary i o u) = 0) :
    (countLinearMap C wC).comp (countLinearMap RIn wIn) =
      (countLinearMap ROut wOut).comp (countLinearMap C wC) := by
  apply chainMap_of_boundary_sum RIn C ROut wIn wC wOut
  intro i o
  exact (Fintype.sum_equiv (e i o) _ _ (hw i o)).symm.trans (hzero i o)

end ChainMap

section Homotopy

variable [Fintype I] [Fintype O]
  (IdF : I → I → Type*) (D : I → I → Type*)
  (Inc : I → O → Type*) (Proj : O → I → Type*) (H : I → I → Type*)
  [∀ i j, Fintype (IdF i j)] [∀ i j, Fintype (D i j)]
  [∀ i o, Fintype (Inc i o)] [∀ o i, Fintype (Proj o i)]
  [∀ i j, Fintype (H i j)]
  (wId : ∀ i j, IdF i j → K) (wD : ∀ i j, D i j → K)
  (wInc : ∀ i o, Inc i o → K) (wProj : ∀ o i, Proj o i → K)
  (wH : ∀ i j, H i j → K)

/-- Identity, composition, and the two end-breaking faces, all tagged. -/
abbrev HomotopyBoundary (i j : I) :=
  IdF i j ⊕ (PairFibre Inc Proj i j ⊕
    (PairFibre H D i j ⊕ PairFibre D H i j))

def homotopyBoundaryWeight {i j : I}
    (u : HomotopyBoundary IdF D Inc Proj H i j) : K :=
  Sum.elim (wId i j) (Sum.elim (pairWeight wInc wProj)
    (Sum.elim (pairWeight wH wD) (pairWeight wD wH))) u

theorem homotopyBoundary_sum (i j : I) :
    (∑ u : HomotopyBoundary IdF D Inc Proj H i j,
      homotopyBoundaryWeight IdF D Inc Proj H wId wD wInc wProj wH u) =
      countMatrix IdF wId j i + ((countMatrix Proj wProj * countMatrix Inc wInc) j i +
        ((countMatrix D wD * countMatrix H wH) j i +
          (countMatrix H wH * countMatrix D wD) j i)) := by
  classical
  simp only [HomotopyBoundary, homotopyBoundaryWeight, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, pair_sum, countMatrix]

/-- The actual chosen p, i and h are counts of the supplied fibres, using
the same weights as the boundary. No square-zero statement is an input. -/
theorem homotopy_matrix_of_boundary_sum [DecidableEq I] [CharP K 2]
    (hId : countMatrix IdF wId = 1)
    (hzero : ∀ i j,
      (∑ u : HomotopyBoundary IdF D Inc Proj H i j,
        homotopyBoundaryWeight IdF D Inc Proj H wId wD wInc wProj wH u) = 0) :
    (1 : Matrix I I K) = countMatrix Proj wProj * countMatrix Inc wInc +
      (countMatrix D wD * countMatrix H wH + countMatrix H wH * countMatrix D wD) := by
  ext j i
  apply CharTwo.add_eq_zero.mp
  have h := (homotopyBoundary_sum IdF D Inc Proj H wId wD wInc wProj wH i j).symm.trans
    (hzero i j)
  rw [hId] at h
  simpa only [Matrix.add_apply] using h

theorem homotopy_of_boundary_sum [DecidableEq I] [CharP K 2]
    (hId : countMatrix IdF wId = 1)
    (hzero : ∀ i j,
      (∑ u : HomotopyBoundary IdF D Inc Proj H i j,
        homotopyBoundaryWeight IdF D Inc Proj H wId wD wInc wProj wH u) = 0) :
    (LinearMap.id : (I → K) →ₗ[K] (I → K)) =
      (countLinearMap Proj wProj).comp (countLinearMap Inc wInc) +
        ((countLinearMap D wD).comp (countLinearMap H wH) +
          (countLinearMap H wH).comp (countLinearMap D wD)) := by
  simpa only [countLinearMap, Matrix.mulVecLin_one, Matrix.mulVecLin_add,
    Matrix.mulVecLin_mul] using congrArg (fun A : Matrix I I K ↦ A.mulVecLin)
      (homotopy_matrix_of_boundary_sum IdF D Inc Proj H wId wD wInc wProj wH hId hzero)

/-- Direct four-face application, retaining the actual identity face and
the original complete weighted geometric boundary. -/
theorem homotopy_of_boundary_equiv [DecidableEq I] [CharP K 2]
    (hId : countMatrix IdF wId = 1)
    (Boundary : I → I → Type*) [∀ i j, Fintype (Boundary i j)]
    (wBoundary : ∀ i j, Boundary i j → K)
    (e : ∀ i j, Boundary i j ≃ HomotopyBoundary IdF D Inc Proj H i j)
    (hw : ∀ i j u,
      wBoundary i j u = homotopyBoundaryWeight IdF D Inc Proj H wId wD wInc wProj wH (e i j u))
    (hzero : ∀ i j, (∑ u : Boundary i j, wBoundary i j u) = 0) :
    (LinearMap.id : (I → K) →ₗ[K] (I → K)) =
      (countLinearMap Proj wProj).comp (countLinearMap Inc wInc) +
        ((countLinearMap D wD).comp (countLinearMap H wH) +
          (countLinearMap H wH).comp (countLinearMap D wD)) := by
  apply homotopy_of_boundary_sum IdF D Inc Proj H wId wD wInc wProj wH hId
  intro i j
  exact (Fintype.sum_equiv (e i j) _ _ (hw i j)).symm.trans (hzero i j)

end Homotopy

section CoordinateTransport

variable {V₀ V₁ V₂ W₀ W₁ W₂ : Type*}
  [AddCommGroup V₀] [AddCommGroup V₁] [AddCommGroup V₂]
  [AddCommGroup W₀] [AddCommGroup W₁] [AddCommGroup W₂]
  [Module K V₀] [Module K V₁] [Module K V₂]
  [Module K W₀] [Module K W₁] [Module K W₂]

/-- Read the same counted map in the supplied endpoint coordinates.
The equivalences point from displayed coordinates to native carriers. -/
def transportMap (e₀ : V₀ ≃ₗ[K] W₀) (e₁ : V₁ ≃ₗ[K] W₁)
    (a : W₀ →ₗ[K] W₁) : V₀ →ₗ[K] V₁ :=
  e₁.symm.toLinearMap.comp (a.comp e₀.toLinearMap)

theorem transportMap_comp
    (e₀ : V₀ ≃ₗ[K] W₀) (e₁ : V₁ ≃ₗ[K] W₁) (e₂ : V₂ ≃ₗ[K] W₂)
    (a : W₀ →ₗ[K] W₁) (b : W₁ →ₗ[K] W₂) :
    (transportMap e₁ e₂ b).comp (transportMap e₀ e₁ a) =
      transportMap e₀ e₂ (b.comp a) := by
  ext v
  simp [transportMap]

theorem transportMap_add (e₀ : V₀ ≃ₗ[K] W₀) (e₁ : V₁ ≃ₗ[K] W₁)
    (a b : W₀ →ₗ[K] W₁) :
    transportMap e₀ e₁ (a + b) = transportMap e₀ e₁ a + transportMap e₀ e₁ b := by
  ext v
  simp [transportMap]

theorem transportMap_id (e₀ : V₀ ≃ₗ[K] W₀) :
    transportMap e₀ e₀ (LinearMap.id : W₀ →ₗ[K] W₀) = LinearMap.id := by
  ext v
  simp [transportMap]

/-- The accepted end-block intertwining identifies the transported
operator with the original displayed operator, without choosing a new one. -/
theorem transportMap_eq_of_intertwines
    (e₀ : V₀ ≃ₗ[K] W₀) (e₁ : V₁ ≃ₗ[K] W₁)
    (a : W₀ →ₗ[K] W₁) (b : V₀ →ₗ[K] V₁)
    (h : a.comp e₀.toLinearMap = e₁.toLinearMap.comp b) :
    transportMap e₀ e₁ a = b := by
  ext v
  simpa [transportMap] using
    congrArg (fun F : V₀ →ₗ[K] W₁ ↦ e₁.symm (F v)) h

/-- Rectangular counted maps retain their chain equation in the same
two original endpoint coordinate systems. -/
theorem chainMap_conjugate
    (e₀ : V₀ ≃ₗ[K] W₀) (e₁ : V₁ ≃ₗ[K] W₁)
    (DIn : W₀ →ₗ[K] W₀) (DOut : W₁ →ₗ[K] W₁) (C : W₀ →ₗ[K] W₁)
    (h : C.comp DIn = DOut.comp C) :
    (transportMap e₀ e₁ C).comp (transportMap e₀ e₀ DIn) =
      (transportMap e₁ e₁ DOut).comp (transportMap e₀ e₁ C) := by
  rw [transportMap_comp, transportMap_comp, h]

/-- The paired comparison maps and the homotopy are transported together.
The same intermediate equivalence cancels in the composition term. -/
theorem homotopy_conjugate
    (e₀ : V₀ ≃ₗ[K] W₀) (e₁ : V₁ ≃ₗ[K] W₁)
    (D H : W₀ →ₗ[K] W₀) (Inc : W₀ →ₗ[K] W₁) (Proj : W₁ →ₗ[K] W₀)
    (h : (LinearMap.id : W₀ →ₗ[K] W₀) = Proj.comp Inc + (D.comp H + H.comp D)) :
    (LinearMap.id : V₀ →ₗ[K] V₀) =
      (transportMap e₁ e₀ Proj).comp (transportMap e₀ e₁ Inc) +
        ((transportMap e₀ e₀ D).comp (transportMap e₀ e₀ H) +
          (transportMap e₀ e₀ H).comp (transportMap e₀ e₀ D)) := by
  calc
    LinearMap.id = transportMap e₀ e₀ (LinearMap.id : W₀ →ₗ[K] W₀) :=
      (transportMap_id e₀).symm
    _ = transportMap e₀ e₀ (Proj.comp Inc + (D.comp H + H.comp D)) :=
      congrArg (transportMap e₀ e₀) h
    _ = transportMap e₀ e₀ (Proj.comp Inc) +
        (transportMap e₀ e₀ (D.comp H) + transportMap e₀ e₀ (H.comp D)) := by
      rw [transportMap_add, transportMap_add]
    _ = _ := by
      rw [← transportMap_comp e₀ e₁ e₀ Inc Proj,
        ← transportMap_comp e₀ e₀ e₀ H D, ← transportMap_comp e₀ e₀ e₀ D H]

end CoordinateTransport

/-- Reversing all endpoint conventions reverses the continuation map and
interchanges the endpoint operators. Transposing only C would be wrong. -/
theorem chainMap_matrix_transpose [Fintype I] [Fintype O]
    (DIn : Matrix I I K) (DOut : Matrix O O K) (C : Matrix O I K)
    (h : C * DIn = DOut * C) :
    C.transpose * DOut.transpose = DIn.transpose * C.transpose := by
  simpa only [Matrix.transpose_mul] using (congrArg Matrix.transpose h).symm

/-- Under reversal the roles of the two comparison maps interchange.
The sum of the two end-breaking terms has the same displayed order. -/
theorem homotopy_matrix_transpose [Fintype I] [Fintype O] [DecidableEq I]
    (D H : Matrix I I K) (Inc : Matrix O I K) (Proj : Matrix I O K)
    (h : (1 : Matrix I I K) = Proj * Inc + (D * H + H * D)) :
    (1 : Matrix I I K) = Inc.transpose * Proj.transpose +
      (D.transpose * H.transpose + H.transpose * D.transpose) := by
  simpa only [Matrix.transpose_one, Matrix.transpose_add, Matrix.transpose_mul,
    add_comm (H.transpose * D.transpose) (D.transpose * H.transpose)] using
    congrArg Matrix.transpose h

end JainFirst.Pairwise.FiniteWeightedBoundary
