module

public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth boundary-plane changes in a fixed principal structure

A paired real basis turns any smoothly moving family of real frame vectors
into an exact complex-linear change of coordinates. The same construction
prescribes its action on the real plane and on its image under the complex
structure.
-/

public noncomputable section

open Function Module Set
open scoped BigOperators ContDiff

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

variable {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Send a paired basis to the prescribed real frame and its images under the
fixed complex structure. -/
def stripPairedBoundaryFrame (b : Basis (Sum ι ι) ℝ V)
    (J : V →L[ℝ] V) (u : ι → V) : V →L[ℝ] V :=
  ∑ k, ContinuousLinearMap.smulRight (b.coord k).toContinuousLinearMap
    (Sum.elim u (J ∘ u) k)

theorem stripPairedBoundaryFrame_apply_basis (b : Basis (Sum ι ι) ℝ V)
    (J : V →L[ℝ] V) (u : ι → V) (k : Sum ι ι) :
    stripPairedBoundaryFrame b J u (b k) = Sum.elim u (J ∘ u) k := by
  classical
  unfold stripPairedBoundaryFrame
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
    Basis.coord_apply, Basis.repr_self_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- The change of frame intertwines the fixed complex structure exactly. -/
theorem stripPairedBoundaryFrame_intertwines (b : Basis (Sum ι ι) ℝ V)
    (J : V →L[ℝ] V) (hSq : ∀ v, J (J v) = -v)
    (hPair : ∀ i, J (b (Sum.inl i)) = b (Sum.inr i)) (u : ι → V) :
    J.comp (stripPairedBoundaryFrame b J u) = (stripPairedBoundaryFrame b J u).comp J := by
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro k
  have hRight (i : ι) : J (b (Sum.inr i)) = -b (Sum.inl i) := by
    rw [← hPair i, hSq]
  cases k with
  | inl i =>
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      stripPairedBoundaryFrame_apply_basis, Sum.elim_inl, Function.comp_apply, hPair, Sum.elim_inr]
  | inr i =>
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      stripPairedBoundaryFrame_apply_basis, Sum.elim_inr, Function.comp_apply,
      hSq, hRight, map_neg, Sum.elim_inl]

/-- The frame sends the original real plane to the span of the moving vectors. -/
theorem stripPairedBoundaryFrame_map_span (b : Basis (Sum ι ι) ℝ V)
    (J : V →L[ℝ] V) (u : ι → V) :
    (Submodule.span ℝ (range fun i ↦ b (Sum.inl i))).map
      (stripPairedBoundaryFrame b J u).toLinearMap = Submodule.span ℝ (range u) := by
  rw [Submodule.map_span, ← range_comp]
  refine congrArg (Submodule.span ℝ) (congrArg Set.range ?_)
  funext i
  exact stripPairedBoundaryFrame_apply_basis b J u (Sum.inl i)

/-- In the original paired frame the prescribed change is the identity. -/
theorem stripPairedBoundaryFrame_self (b : Basis (Sum ι ι) ℝ V)
    (J : V →L[ℝ] V) (hPair : ∀ i, J (b (Sum.inl i)) = b (Sum.inr i)) :
    stripPairedBoundaryFrame b J (fun i ↦ b (Sum.inl i)) = ContinuousLinearMap.id ℝ V := by
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro k
  cases k with
  | inl i =>
    simp only [ContinuousLinearMap.coe_coe, stripPairedBoundaryFrame_apply_basis,
      Sum.elim_inl, ContinuousLinearMap.id_apply]
  | inr i =>
    simp only [ContinuousLinearMap.coe_coe, stripPairedBoundaryFrame_apply_basis,
      Sum.elim_inr, Function.comp_apply, hPair, ContinuousLinearMap.id_apply]

/-- Smooth moving frame vectors give an operator-norm smooth change of frame. -/
theorem contDiffOn_stripPairedBoundaryFrame {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ∞ω} {U : Set X}
    (b : Basis (Sum ι ι) ℝ V) (J : V →L[ℝ] V) (u : X → ι → V)
    (hu : ∀ i, ContDiffOn ℝ n (fun z ↦ u z i) U) :
    ContDiffOn ℝ n (fun z ↦ stripPairedBoundaryFrame b J (u z)) U := by
  classical
  unfold stripPairedBoundaryFrame
  apply ContDiffOn.sum
  intro k _
  have hK : ContDiffOn ℝ n (fun z ↦ Sum.elim (u z) (J ∘ u z) k) U := by
    cases k with
    | inl i => exact hu i
    | inr i => exact J.contDiff.comp_contDiffOn (hu i)
  let L := (ContinuousLinearMap.smulRightL ℝ V V) (b.coord k).toContinuousLinearMap
  exact L.contDiff.comp_contDiffOn hK

end JainFirst.Native.Slice.Block
