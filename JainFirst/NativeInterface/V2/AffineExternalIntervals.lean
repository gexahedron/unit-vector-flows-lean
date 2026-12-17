module

public import JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
public import JainFirst.NativeInterface.V2.TreeLimitExternalOrder
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.TreeLimitExternalOrder
import all JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineTreeBranchBounds
import all JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
The actual parent order separates marks in distinct branches. External
indices from one subtree form an interval. The first common ancestor
of the endpoints supplies finite coordinates for the whole interval.
-/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O}

namespace DownPath

/-- Branch separation persists at every nonnegative parameter. -/
theorem coordinate_lt_of_firstSlot_lt {a v w : Fin (T.edges+1)}
    (P : T.DownPath a v) (Q : T.DownPath a w) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e)
    (i : Fin (T.arity v)) (j : Fin (T.arity w)) (h : P.firstSlot i < Q.firstSlot j) :
    P.coordinate hT p (finiteCoordinate (T.domain v) i) <
      Q.coordinate hT p (finiteCoordinate (T.domain w) j) := by
  cases P with
  | nil a =>
    cases Q with
    | nil _ => exact (coordinate_strictMono _) h
    | cons f hf Q =>
      let k := Fin.cast (congrArg T.arity hf.symm) i
      have hk : finiteCoordinate (T.domain (T.parent f)) k = finiteCoordinate (T.domain a) i :=
        finiteCoordinate_eq_of_heq (congrArg T.arity hf) (dependent_apply_heq T.domain hf) rfl
      have hK : k < T.slot f := h
      have h₁ := (coordinate_strictMono (T.domain (T.parent f))) hK
      have hQ := Q.coordinate_mem_subtreeInterval hT p hp (finiteCoordinate_mem_subtreeInterval T hT p hp _ j)
      change finiteCoordinate (T.domain a) i < T.edgeCoordinate hT p f (Q.coordinate hT p (finiteCoordinate _ j))
      rw [← hk]
      exact h₁.trans_le (edgeCoordinate_bounds T hT p hp f hQ).1
  | cons e he P =>
    cases Q with
    | nil _ =>
      let k := Fin.cast (congrArg T.arity he.symm) j
      have hk : finiteCoordinate (T.domain (T.parent e)) k = finiteCoordinate (T.domain a) j :=
        finiteCoordinate_eq_of_heq (congrArg T.arity he) (dependent_apply_heq T.domain he) rfl
      have hs : (T.slot e).val < k.val := h
      have hP := P.coordinate_mem_subtreeInterval hT p hp (finiteCoordinate_mem_subtreeInterval T hT p hp _ i)
      change T.edgeCoordinate hT p e (P.coordinate hT p (finiteCoordinate _ i)) < finiteCoordinate _ j
      rw [← hk]
      exact edgeCoordinate_lt_later T hT p hp e hP k hs
    | cons f hf Q =>
      have hs : (T.slot e).val < (T.slot f).val := h
      have hP := P.coordinate_mem_subtreeInterval hT p hp (finiteCoordinate_mem_subtreeInterval T hT p hp _ i)
      have hQ := Q.coordinate_mem_subtreeInterval hT p hp (finiteCoordinate_mem_subtreeInterval T hT p hp _ j)
      exact edgeCoordinate_lt_of_slot_lt T hT p hp e f (he.trans hf.symm) hs hP hQ

end DownPath

theorem recoveryExternalIndex_lt_of_firstSlot_lt (T : DomainTree O) (hT : T.Valid)
    {a : Fin (T.edges+1)} {x y : T.ExternalInput}
    (P : T.DownPath a x.val.1) (Q : T.DownPath a y.val.1) (h : P.firstSlot x.val.2 < Q.firstSlot y.val.2) :
    T.recoveryExternalIndex hT x < T.recoveryExternalIndex hT y := by
  let q := T.unitSewingParameter 0
  let hq := T.unitSewingParameter_positive 0
  let d := T.affineParentDomain hT q hq
  apply (coordinate_strictMono d).lt_iff_lt.1
  change finiteCoordinate d (T.affineParentExternalIndex hT q hq x) <
    finiteCoordinate d (T.affineParentExternalIndex hT q hq y)
  rw [← T.affineExternalCoordinate_eq hT q hq x, ← T.affineExternalCoordinate_eq hT q hq y]
  change T.absoluteCoordinate hT q.1 x.val.1 (finiteCoordinate (T.domain x.val.1) x.val.2) <
    T.absoluteCoordinate hT q.1 y.val.1 (finiteCoordinate (T.domain y.val.1) y.val.2)
  rw [P.absolute_coordinate,Q.absolute_coordinate]
  exact add_lt_add_left
    (mul_lt_mul_of_pos_left (P.coordinate_lt_of_firstSlot_lt Q hT q.1 (fun e ↦ (hq e).le) _ _ h)
      (affinePathScale_pos T hT q.1 hq a)) _

theorem firstSlot_lt_of_recoveryExternalIndex_lt (T : DomainTree O) (hT : T.Valid)
    {a : Fin (T.edges+1)} {x y : T.ExternalInput}
    (P : T.DownPath a x.val.1) (Q : T.DownPath a y.val.1) (hne : P.firstSlot x.val.2 ≠ Q.firstSlot y.val.2)
    (h : T.recoveryExternalIndex hT x < T.recoveryExternalIndex hT y) :
    P.firstSlot x.val.2 < Q.firstSlot y.val.2 := by
  rcases lt_or_gt_of_ne hne with hPQ | hQP
  · exact hPQ
  · exact (h.not_gt (T.recoveryExternalIndex_lt_of_firstSlot_lt hT Q P hQP)).elim

/-- Every ordered intermediate external input is descended from any common
ancestor of both endpoints. -/
theorem external_input_between_descends (T : DomainTree O) (hT : T.Valid)
    (a : Fin (T.edges+1)) (x y z : T.ExternalInput)
    (P : T.DownPath a x.val.1) (Q : T.DownPath a z.val.1)
    (hxy : T.recoveryExternalIndex hT x ≤ T.recoveryExternalIndex hT y)
    (hyz : T.recoveryExternalIndex hT y ≤ T.recoveryExternalIndex hT z) :
    Nonempty (T.DownPath a y.val.1) := by
  rcases y with ⟨⟨w,j⟩,hj⟩
  let y : T.ExternalInput := ⟨⟨w,j⟩,hj⟩
  obtain ⟨l,F⟩ := DownPath.fork (DownPath.fromRoot T hT a) (DownPath.fromRoot T hT w)
  cases F with
  | left H => exact ⟨H⟩
  | right e he H =>
    let i : Fin (T.arity w) := Fin.cast (congrArg T.arity he) (T.slot e)
    have hNe : i ≠ j := fun h ↦ hj ⟨e,dependentFin_ext T.arity he (congrArg Fin.val h)⟩
    rcases lt_or_gt_of_ne hNe with h | h
    · let B : T.DownPath w z.val.1 := .cons e he (H.append Q)
      have hZY := T.recoveryExternalIndex_lt_of_firstSlot_lt hT (x := z) (y := y) B (.nil w) h
      exact (hyz.not_gt hZY).elim
    · let A : T.DownPath w x.val.1 := .cons e he (H.append P)
      have hYX := T.recoveryExternalIndex_lt_of_firstSlot_lt hT (x := y) (y := x) (.nil w) A h
      exact (hxy.not_gt hYX).elim
  | split e f he hf hne H K =>
    let i : Fin (T.arity l) := Fin.cast (congrArg T.arity he) (T.slot e)
    let j' : Fin (T.arity l) := Fin.cast (congrArg T.arity hf) (T.slot f)
    have hNe : i ≠ j' := fun h ↦ hne (nodalInput_injective hT
      (dependentFin_ext T.arity (he.trans hf.symm) (congrArg Fin.val h)))
    let D : T.DownPath l w := .cons f hf K
    rcases lt_or_gt_of_ne hNe with h | h
    · let B : T.DownPath l z.val.1 := .cons e he (H.append Q)
      have hZY := T.recoveryExternalIndex_lt_of_firstSlot_lt hT (x := z) (y := y) B D h
      exact (hyz.not_gt hZY).elim
    · let A : T.DownPath l x.val.1 := .cons e he (H.append P)
      have hYX := T.recoveryExternalIndex_lt_of_firstSlot_lt hT (x := y) (y := x) D A h
      exact (hxy.not_gt hYX).elim

/-- The marked interval is viewed in the common ancestor of its two
endpoints, where the endpoint branches are distinct. -/
structure ExternalIntervalFrame (T : DomainTree O) (hT : T.Valid) (l r : Fin T.sewnArity) where
  origin : Fin (T.edges+1)
  leftPath : T.DownPath origin ((T.recoveryExternalIndex hT).symm l).val.1
  rightPath : T.DownPath origin ((T.recoveryExternalIndex hT).symm r).val.1
  separated :
    leftPath.firstSlot ((T.recoveryExternalIndex hT).symm l).val.2 <
      rightPath.firstSlot ((T.recoveryExternalIndex hT).symm r).val.2

/-- Each proper external index interval has a separated representative
frame and actual descendant paths to all its marks. -/
theorem externalIntervalFrame_nonempty (T : DomainTree O) (hT : T.Valid) (l r : Fin T.sewnArity)
    (h : l < r) : Nonempty (T.ExternalIntervalFrame hT l r) := by
  let J := T.recoveryExternalIndex hT
  let x := J.symm l
  let y := J.symm r
  have hO : J x < J y := by
    change J (J.symm l) < J (J.symm r)
    rw [J.apply_symm_apply,J.apply_symm_apply]
    exact h
  have hne : x.val ≠ y.val := fun hx ↦ hO.ne (congrArg J (Subtype.ext hx))
  obtain ⟨a,P,Q,hPQ⟩ := externalFlagPaths_separate T hT x.val.1 y.val.1 x.val.2 y.val.2
    x.property y.property hne
  exact ⟨⟨a,P,Q,T.firstSlot_lt_of_recoveryExternalIndex_lt hT P Q hPQ hO⟩⟩

namespace ExternalIntervalFrame

variable {l r : Fin T.sewnArity} {hT : T.Valid}

theorem path_nonempty (F : T.ExternalIntervalFrame hT l r) (i : Fin T.sewnArity)
    (hi : i ∈ Icc l r) :
    Nonempty (T.DownPath F.origin ((T.recoveryExternalIndex hT).symm i).val.1) := by
  apply T.external_input_between_descends hT F.origin
    ((T.recoveryExternalIndex hT).symm l) ((T.recoveryExternalIndex hT).symm i) ((T.recoveryExternalIndex hT).symm r)
    F.leftPath F.rightPath
  · simpa only [Equiv.apply_symm_apply] using hi.1
  · simpa only [Equiv.apply_symm_apply] using hi.2

end ExternalIntervalFrame

end JainFirst.NativeInterface.V2.DomainTree

