module

public import JainFirst.NativeInterface.V2.TreeLimitMarkClusters
public import JainFirst.NativeInterface.V2.AffineParentMarkOrder
public import JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.TreeLimitMarkClusters
import all JainFirst.NativeInterface.V2.AffineNormalizedMovingCornerLimits
import all JainFirst.NativeInterface.V2.AffineCornerConformalLimit
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.TrackedCornerPlumbing
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Preorder.Finite

/-!
Surjectivity at the components and incidence along the edges assign
each external flag a distinct parent mark. Finite cardinality exhausts
the parent marks. Two flags can be compared in their first common
ancestor, so this assignment has the exact affine parent's order.
-/

open Filter Function Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

namespace DomainTree

variable {O : Type} {T : DomainTree O}

namespace DownPath

/-- The input of the initial vertex through which the chosen terminal input
is seen, including a path of length zero. -/
def firstSlot {v w : Fin (T.edges+1)} (P : DownPath T v w) (i : Fin (T.arity w)) : Fin (T.arity v) :=
  match P with
  | .nil _ => i
  | .cons e he _ => Fin.cast (congrArg T.arity he) (T.slot e)

end DownPath

private theorem externalFlagPaths_separate (T : DomainTree O) (hT : T.Valid)
    (v w : Fin (T.edges+1)) (i : Fin (T.arity v)) (j : Fin (T.arity w))
    (hi : (⟨v,i⟩ : T.InputFlag) ∉ range T.nodalInput) (hj : (⟨w,j⟩ : T.InputFlag) ∉ range T.nodalInput)
    (hne : (⟨v,i⟩ : T.InputFlag) ≠ ⟨w,j⟩) :
    ∃ (a : Fin (T.edges+1)) (P : T.DownPath a v) (Q : T.DownPath a w),
      P.firstSlot i ≠ Q.firstSlot j := by
  obtain ⟨a,F⟩ := DownPath.fork (DownPath.fromRoot T hT v) (DownPath.fromRoot T hT w)
  cases F with
  | left Q =>
    cases Q with
    | nil v =>
      exact ⟨v,.nil v,.nil v,fun h ↦ hne (congrArg (fun k ↦ (⟨v,k⟩ : T.InputFlag)) h)⟩
    | cons e he Q =>
      refine ⟨_, .nil _, .cons e he Q, fun h ↦ ?_⟩
      exact hi ⟨e, dependentFin_ext T.arity he (congrArg Fin.val h).symm⟩
  | right e he P =>
    refine ⟨_, .cons e he P, .nil _, fun h ↦ ?_⟩
    exact hj ⟨e, dependentFin_ext T.arity he (congrArg Fin.val h)⟩
  | split e f he hf hne' P Q =>
    refine ⟨a, .cons e he P, .cons f hf Q, fun h ↦ ?_⟩
    exact hne' (nodalInput_injective hT (dependentFin_ext T.arity (he.trans hf.symm) (congrArg Fin.val h)))

end DomainTree

namespace TreeLimitMarkClusters

open DomainTree

variable {O : Type} {T : DomainTree O} {n : ℕ}
variable {ds : ℕ → Domain n} {φ : Fin (T.edges+1) → ℕ → DiscAutomorphism}

theorem along_path (C : TreeLimitMarkClusters ds T φ) {a w : Fin (T.edges+1)}
    (P : T.DownPath a w) (i : Fin (n+1)) (j : Fin (T.arity w))
    (hj : C.cluster w i = j.succ) : C.cluster a i = (P.firstSlot j).succ := by
  induction P with
  | nil _ => exact hj
  | cons e he Q ih =>
    have h : C.cluster e.succ i ≠ 0 := by rw [ih j hj]; exact Fin.succ_ne_zero _
    cases he
    exact C.child_parent e i h

private theorem externalFlag_eq_of_shared_mark (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid)
    (x y : T.ExternalInput) (i : Fin (n+1))
    (hx : C.cluster x.val.1 i = x.val.2.succ) (hy : C.cluster y.val.1 i = y.val.2.succ) :
    x = y := by
  by_contra h
  have hne : x.val ≠ y.val := fun he ↦ h (Subtype.ext he)
  obtain ⟨a,P,Q,hneq⟩ := externalFlagPaths_separate T hT x.val.1 y.val.1 x.val.2 y.val.2
    x.property y.property hne
  exact hneq (Fin.succ_injective _ ((C.along_path P i x.val.2 hx).symm.trans
    (C.along_path Q i y.val.2 hy)))

variable {ds : ℕ → Domain T.sewnArity}

private theorem exists_externalMark (C : TreeLimitMarkClusters ds T φ) (x : T.ExternalInput) :
    ∃ j : Fin T.sewnArity, C.cluster x.val.1 j.succ = x.val.2.succ := by
  obtain ⟨i,hi⟩ := C.surj x.val.1 x.val.2.succ
  have hi' : i ≠ 0 := by
    rintro rfl
    rw [C.output] at hi
    exact Fin.succ_ne_zero x.val.2 hi.symm
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi'
  exact ⟨j,hi⟩

/-- All nonoutput parent marks are used once, at the external flags. -/
def externalIndex (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid) : T.ExternalInput ≃ Fin T.sewnArity := by
  classical
  let J (x : T.ExternalInput) := (C.exists_externalMark x).choose
  have hJ : Injective J := by
    intro x y h
    have hy := (C.exists_externalMark y).choose_spec
    change C.cluster y.val.1 (J y).succ = y.val.2.succ at hy
    rw [← h] at hy
    exact C.externalFlag_eq_of_shared_mark hT x y (J x).succ (C.exists_externalMark x).choose_spec hy
  let q := T.unitSewingParameter 0
  let K := T.affineParentExternalIndex hT q (T.unitSewingParameter_positive 0)
  exact Equiv.ofBijective J ⟨hJ,(Finite.injective_iff_surjective_of_equiv K).1 hJ⟩

theorem externalIndex_mark (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid) (x : T.ExternalInput) :
    C.cluster x.val.1 (C.externalIndex hT x).succ = x.val.2.succ :=
  (C.exists_externalMark x).choose_spec

theorem externalIndex_unique (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid)
    (x : T.ExternalInput) (j : Fin T.sewnArity) (hj : C.cluster x.val.1 j.succ = x.val.2.succ) :
    j = C.externalIndex hT x := by
  obtain ⟨y,hy⟩ := (C.externalIndex hT).surjective j
  have h := C.externalIndex_mark hT y
  rw [hy] at h
  exact hy.symm.trans (congrArg (C.externalIndex hT) (C.externalFlag_eq_of_shared_mark hT y x j.succ h hj))

private theorem externalIndex_lt_iff_firstSlots (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid)
    (x y : T.ExternalInput) {a : Fin (T.edges+1)}
    (P : T.DownPath a x.val.1) (Q : T.DownPath a y.val.1)
    (hneq : P.firstSlot x.val.2 ≠ Q.firstSlot y.val.2) :
    C.externalIndex hT x < C.externalIndex hT y ↔ P.firstSlot x.val.2 < Q.firstSlot y.val.2 := by
  let i := C.externalIndex hT x
  let j := C.externalIndex hT y
  have hX := C.along_path P i.succ x.val.2 (C.externalIndex_mark hT x)
  have hY := C.along_path Q j.succ y.val.2 (C.externalIndex_mark hT y)
  have hOrder (h : P.firstSlot x.val.2 < Q.firstSlot y.val.2) : i < j := by
    have H := C.finite_order a i.succ j.succ
    rw [hX,hY] at H
    exact Fin.succ_lt_succ_iff.mp (H (Fin.succ_ne_zero _) (Fin.succ_lt_succ_iff.mpr h))
  refine ⟨fun hij ↦ ?_,hOrder⟩
  rcases lt_or_gt_of_ne hneq with h | h
  · exact h
  have H := C.finite_order a j.succ i.succ
  rw [hX,hY] at H
  exact (hij.not_gt (Fin.succ_lt_succ_iff.mp (H (Fin.succ_ne_zero _) (Fin.succ_lt_succ_iff.mpr h)))).elim

/-- Ordered external mark assignment is independent of the sequence and
its conformal tree witness. -/
theorem externalIndex_eq (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid)
    {es : ℕ → Domain T.sewnArity} {ψ : Fin (T.edges+1) → ℕ → DiscAutomorphism}
    (D : TreeLimitMarkClusters es T ψ) : C.externalIndex hT = D.externalIndex hT := by
  let J := C.externalIndex hT
  let K := D.externalIndex hT
  have hm : StrictMono (K ∘ J.symm) := by
    intro i j hij
    let x := J.symm i
    let y := J.symm j
    have hxy : J x < J y := by
      change J (J.symm i) < J (J.symm j)
      rw [J.apply_symm_apply, J.apply_symm_apply]
      exact hij
    have hn : x.val ≠ y.val := fun h ↦ hxy.ne (congrArg J (Subtype.ext h))
    obtain ⟨a,P,Q,h⟩ := externalFlagPaths_separate T hT x.val.1 y.val.1 x.val.2 y.val.2
      x.property y.property hn
    exact (D.externalIndex_lt_iff_firstSlots hT x y P Q h).2
      ((C.externalIndex_lt_iff_firstSlots hT x y P Q h).1 hxy)
  apply Equiv.ext
  intro x
  have H := congrFun hm.eq_id (J x)
  simpa only [Function.comp_apply, Equiv.symm_apply_apply, id_eq] using H.symm

private theorem reference_treeConformalLimit (T : DomainTree O) (hT : T.Valid) {b : ℕ} :
    let seq (k : ℕ) : SewingParameters T.edges b := (fun _ ↦ 1 / ((k : ℝ) + 1), fun _ ↦ 0)
    let hseq (k : ℕ) : SewingPositive (seq k) := fun _ ↦ by positivity
    let G (v : Fin (T.edges+1)) (k : ℕ) :=
      (T.affineContract hT (seq k) (fun e ↦ (hseq k e).le)).gauge v
    let ds (k : ℕ) := T.affineParentDomain hT (seq k) (hseq k)
    TreeConformalLimit (T.affineParentLabels hT b) ds T G := by
  dsimp only
  let p : SewingParameters T.edges b := (fun _ ↦ 0, fun _ ↦ 0)
  let seq (k : ℕ) : SewingParameters T.edges b := (fun _ ↦ 1 / ((k : ℝ) + 1), fun _ ↦ 0)
  have hseq (k : ℕ) : SewingPositive (seq k) := fun _ ↦ by
    change 0 < 1 / ((k : ℝ) + 1)
    positivity
  have hp : ∀ e, 0 ≤ p.1 e := fun _ ↦ le_rfl
  have hlim : Tendsto seq atTop (𝓝 p) :=
    (tendsto_pi_nhds.mpr fun _ ↦ tendsto_one_div_add_atTop_nhds_zero_nat).prodMk_nhds tendsto_const_nhds
  have H := affineContract_corner_conformalLimit T hT p hp seq hseq hlim
  dsimp only at H
  have hA : T.affineContract hT p hp = affineIdentity T hT {e | p.1 e = 0} (fun _ ↦ rfl) :=
    affineBounded_identity_of_allZero T.edges T hT p.1 hp le_rfl (fun _ ↦ rfl)
  let A := T.affineContract hT p hp
  change TreeConformalLimit (T.affineParentLabels hT b) (fun k ↦ T.affineParentDomain hT (seq k) (hseq k))
    A.contraction.tree (fun v k ↦ (A.gauge (A.contraction.origin v)).symm.trans
      ((T.affineContract hT (seq k) (fun e ↦ (hseq k e).le)).gauge (A.contraction.origin v))) at H
  change A = _ at hA
  rw [hA] at H
  exact H

/-- Every marked tree limit uses exactly the fully sewn affine parent's
external flag indexing. -/
theorem externalIndex_eq_affine (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid) {b : ℕ}
    (q : SewingParameters T.edges b) (hq : SewingPositive q) :
    C.externalIndex hT = T.affineParentExternalIndex hT q hq := by
  let seq (k : ℕ) : SewingParameters T.edges b := (fun _ ↦ 1 / ((k : ℝ) + 1), fun _ ↦ 0)
  have hseq (k : ℕ) : SewingPositive (seq k) := fun _ ↦ by
    change 0 < 1 / ((k : ℝ) + 1)
    positivity
  let G (v : Fin (T.edges+1)) (k : ℕ) :=
    (T.affineContract hT (seq k) (fun e ↦ (hseq k e).le)).gauge v
  let es (k : ℕ) := T.affineParentDomain hT (seq k) (hseq k)
  let K := T.affineParentExternalIndex hT q hq
  have H : TreeConformalLimit (T.affineParentLabels hT b) es T G := reference_treeConformalLimit T hT
  let D := H.markClusters
  rw [C.externalIndex_eq hT D]
  apply Equiv.ext
  intro x
  have hMark : Tendsto (fun k ↦ (G x.val.1 k).invFun ((es k).puncture (K x).succ)) atTop
      (𝓝 (T.inputPoint x.val)) := by
    apply tendsto_const_nhds.congr
    intro k
    have h := affineParentExternalIndex_puncture T hT (seq k) (hseq k) x
    dsimp only at h
    rw [T.affineParentExternalIndex_eq hT (seq k) q (hseq k) hq] at h
    change T.inputPoint x.val = (G x.val.1 k).invFun ((es k).puncture (K x).succ)
    change (es k).puncture (K x).succ = (G x.val.1 k).toFun (T.inputPoint x.val) at h
    rw [h]
    exact ((G x.val.1 k).inverse.1 (sphere_subset_closedBall ((T.domain x.val.1).puncture_mem_discBoundary _))).symm
  have hx : D.cluster x.val.1 (K x).succ = x.val.2.succ :=
    V4.polygonDomain_puncture_injective _ (tendsto_nhds_unique (D.limit x.val.1 (K x).succ) hMark)
  exact (D.externalIndex_unique hT x (K x) hx).symm

theorem cluster_leftmostExternal (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid) (x : T.InputFlag) :
    C.cluster x.1 (C.externalIndex hT (T.leftmostExternal hT x)).succ = x.2.succ := by
  rw [leftmostExternal]
  split
  · rename_i h
    let e := h.choose
    let j := (C.externalIndex hT (T.leftmostExternal hT (T.firstFlag hT e.succ))).succ
    have hRec := C.cluster_leftmostExternal hT (T.firstFlag hT e.succ)
    have hNe : C.cluster e.succ j ≠ 0 := by
      change C.cluster e.succ j = _ at hRec
      rw [hRec]
      exact Fin.succ_ne_zero _
    have H : C.cluster (T.nodalInput e).1 j = (T.nodalInput e).2.succ := C.child_parent e j hNe
    have he : T.nodalInput e = x := h.choose_spec
    have H' : C.cluster x.1 j = x.2.succ := he ▸ H
    exact H'
  · rename_i h
    exact C.externalIndex_mark hT ⟨x, fun ⟨e,he⟩ ↦ h ⟨e,he⟩⟩
termination_by T.edges - x.1.val
decreasing_by
  let h : ∃ e, T.nodalInput e = x := by assumption
  exact externalRecMeasure hT x h.choose h.choose_spec

theorem cluster_rightmostExternal (C : TreeLimitMarkClusters ds T φ) (hT : T.Valid) (x : T.InputFlag) :
    C.cluster x.1 (C.externalIndex hT (T.rightmostExternal hT x)).succ = x.2.succ := by
  rw [rightmostExternal]
  split
  · rename_i h
    let e := h.choose
    let j := (C.externalIndex hT (T.rightmostExternal hT (T.lastFlag hT e.succ))).succ
    have hRec := C.cluster_rightmostExternal hT (T.lastFlag hT e.succ)
    have hNe : C.cluster e.succ j ≠ 0 := by
      change C.cluster e.succ j = _ at hRec
      rw [hRec]
      exact Fin.succ_ne_zero _
    have H : C.cluster (T.nodalInput e).1 j = (T.nodalInput e).2.succ := C.child_parent e j hNe
    have he : T.nodalInput e = x := h.choose_spec
    have H' : C.cluster x.1 j = x.2.succ := he ▸ H
    exact H'
  · rename_i h
    exact C.externalIndex_mark hT ⟨x, fun ⟨e,he⟩ ↦ h ⟨e,he⟩⟩
termination_by T.edges - x.1.val
decreasing_by
  let h : ∃ e, T.nodalInput e = x := by assumption
  exact externalRecMeasure hT x h.choose h.choose_spec

end TreeLimitMarkClusters

end JainFirst.NativeInterface.V2

