module

public import JainFirst.NativeInterface.V2.AffineTreeWidths
public import JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
public import JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineRawSplice
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
The actual affine width recursion remains smooth when the original
component angles and the signed sewing coordinates vary. A positive-width
condition on all descendants gives an open parameter locus containing
every nonnegative sewing parameter.
-/

open Filter Set
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {E : Type*}

private theorem inputWidth_pos_of_stable {n : ℕ} (d : Domain n) (hn : 2 ≤ n) (h : 1 ≤ n) :
    0 < inputWidth d h := by
  apply sub_pos.mpr
  apply coordinate_strictMono d
  change 0 < n - 1
  omega

/-- Every assembled stable component has positive width at nonnegative sewing. -/
theorem assembledWidth_pos (T : DomainTree O) (hT : T.Valid) (q : Fin T.edges → ℝ)
    (hq : ∀ e, 0 ≤ q e) (v : Fin (T.edges + 1)) :
    0 < T.assembledWidth hT q v := by
  rw [assembledWidth]
  apply add_pos_of_pos_of_nonneg (inputWidth_pos_of_stable _ (hT.1 v) _)
  apply Finset.sum_nonneg
  intro e _
  split
  · have h := assembledWidth_nonneg T hT q hq e.succ
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (scale_nonneg (hq e))) h)
      (add_nonneg zero_le_one h)
  · exact le_rfl

/-- The very same widths of the tree with its moving domains installed. -/
def movingAssembledWidth (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ)
    (v : Fin (T.edges + 1)) (u : E) : ℝ :=
  (T.withComponentDomains (d u)).assembledWidth (withComponentDomains_valid hT (d u)) (q u) v

theorem movingAssembledWidth_pos (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ)
    (v : Fin (T.edges + 1)) (u : E) (hu : ∀ e, 0 ≤ q u e) :
    0 < T.movingAssembledWidth hT d q v u :=
  assembledWidth_pos (T.withComponentDomains (d u)) (withComponentDomains_valid hT (d u)) (q u) hu v

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Widths vary smoothly jointly with the body and signed gluing coordinates
at each parameter where the descendant widths are positive. -/
theorem contDiffAt_movingAssembledWidth (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ) (u : E)
    (hd : ∀ v, ContDiff ℝ ∞ (fun s ↦ (d s v).angle))
    (hq : ∀ e, ContDiff ℝ ∞ (fun s ↦ q s e))
    (hu : ∀ v, 0 < T.movingAssembledWidth hT d q v u) (v : Fin (T.edges + 1)) :
    ContDiffAt ℝ ∞ (T.movingAssembledWidth hT d q v) u := by
  let C (s : E) := inputWidth (d s v) (arity_pos hT v)
  let B (s : E) (e : Fin T.edges) : ℝ :=
    if T.parent e = v ∧ T.lastInput e then
      let w := T.movingAssembledWidth hT d q e.succ s
      (2 * oneNodeScale (q s e)) * w / (1 + w)
    else 0
  have hWidth (s : E) : T.movingAssembledWidth hT d q v s = C s + ∑ e, B s e := by
    unfold movingAssembledWidth
    rw [assembledWidth]
    change C s + ∑ e, (if _h : T.parent e = v ∧ T.lastInput e then
        (2 * oneNodeScale (q s e)) * T.movingAssembledWidth hT d q e.succ s /
          (1 + T.movingAssembledWidth hT d q e.succ s)
        else 0) = _
    simp only [B, dite_eq_ite]
  have hC : ContDiffAt ℝ ∞ C u := by
    dsimp only [C]
    simp only [inputWidth_eq_coordinateWidth]
    exact contDiffAt_coordinateWidth (contDiff_finiteCoordinates (hd v)).contDiffAt (arity_pos hT v)
  change ContDiffAt ℝ ∞ (fun s ↦ T.movingAssembledWidth hT d q v s) u
  simp only [hWidth]
  refine hC.add (ContDiffAt.sum fun e _ ↦ ?_)
  by_cases he : T.parent e = v ∧ T.lastInput e
  · simp only [B, ite_eq_left he]
    have hW := contDiffAt_movingAssembledWidth T hT d q u hd hq hu e.succ
    have hScale : ContDiffAt ℝ ∞ (fun s ↦ 2 * oneNodeScale (q s e)) u :=
      (contDiff_const.mul (contDiff_oneNodeScale.comp (hq e))).contDiffAt
    have hDen : 1 + T.movingAssembledWidth hT d q e.succ u ≠ 0 := (add_pos one_pos (hu e.succ)).ne'
    exact (hScale.mul hW).fun_div (contDiffAt_const.add hW) hDen
  · simp only [B, ite_eq_right he]
    exact contDiffAt_const
termination_by T.edges - v.val
decreasing_by
  have h : T.parent e = v ∧ T.lastInput e := by assumption
  have hPar := hT.2.1 e
  rw [h.1] at hPar
  change v.val < e.succ.val at hPar
  have _ := e.isLt
  simp only [Fin.val_succ] at hPar ⊢
  omega

/-- No signed width singularity occurs on this open parameter locus. -/
theorem isOpen_movingAssembledWidth_positive (T : DomainTree O) (hT : T.Valid)
    (d : E → ∀ v, Domain (T.arity v)) (q : E → Fin T.edges → ℝ)
    (hd : ∀ v, ContDiff ℝ ∞ (fun s ↦ (d s v).angle))
    (hq : ∀ e, ContDiff ℝ ∞ (fun s ↦ q s e)) :
    IsOpen {u : E | ∀ v, 0 < T.movingAssembledWidth hT d q v u} := by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  change ∀ v, 0 < T.movingAssembledWidth hT d q v u at hu
  change ∀ᶠ s in 𝓝 u, ∀ v, 0 < T.movingAssembledWidth hT d q v s
  rw [Filter.eventually_all]
  intro v
  exact (tendsto_const_nhds : Tendsto (fun _ : E ↦ (0 : ℝ)) (𝓝 u) (𝓝 0)).eventually_lt
    (contDiffAt_movingAssembledWidth T hT d q u hd hq hu v).continuousAt.tendsto (hu v)

end JainFirst.NativeInterface.V2.DomainTree
