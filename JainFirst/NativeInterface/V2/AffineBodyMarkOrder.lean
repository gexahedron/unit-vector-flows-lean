module

public import JainFirst.NativeInterface.V2.AffineMovingEdgeData
public import JainFirst.NativeInterface.V2.AffineParentMarkOrder
public import JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineMovingEdgeData
import all JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Preorder.Finite

/-!
# The ordered external flags of the moving body family

The root-frame coordinates are the actual parent coordinates at their
ordered original flags. Positivity and continuity along a straight
parameter segment prevent two external flags from changing order.
-/

open Filter Function Set
open scoped Topology ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

/-- The actual original external flag at a moving parent's finite index. -/
def affineBodyExternalIndex (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    T.ExternalInput ≃ Fin T.sewnArity :=
  let d := T.bodyDomains hT p.2
  ((T.withComponentDomains d).affineParentExternalIndex (withComponentDomains_valid hT d) p hp).trans
    (finCongr (withComponentDomains_sewnArity T d))

private def affineBodyExternalCoordinate (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (x : T.ExternalInput) : ℝ :=
  let d := T.bodyDomains hT p.2
  (T.withComponentDomains d).affineExternalCoordinate (withComponentDomains_valid hT d) p.1 x

private theorem affineBodyExternalCoordinate_eq (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) (x : T.ExternalInput) :
    affineBodyExternalCoordinate T hT p x =
      finiteCoordinate (T.affineBodyPositiveDomain hT p hp) (T.affineBodyExternalIndex hT p hp x) := by
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  let j := U.affineParentExternalIndex hU p hp x
  have h₁ : affineBodyExternalCoordinate T hT p x = finiteCoordinate (U.affineParentDomain hU p hp) j :=
    U.affineExternalCoordinate_eq hU p hp x
  exact h₁.trans (finiteCoordinate_eq_of_heq (withComponentDomains_sewnArity T d)
    (T.affineBodyPositiveDomain_heq hT p hp) rfl)

private theorem affineBodyExternalCoordinate_injective (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    Injective (affineBodyExternalCoordinate T hT p) := by
  intro x y he
  rw [affineBodyExternalCoordinate_eq T hT p hp, affineBodyExternalCoordinate_eq T hT p hp] at he
  exact (T.affineBodyExternalIndex hT p hp).injective ((coordinate_strictMono _).injective he)

private theorem affineBodyExternalCoordinate_continuousAt (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) (x : T.ExternalInput) :
    ContinuousAt (fun q ↦ affineBodyExternalCoordinate T hT q x) p := by
  let d (q : SewingParameters T.edges T.bodyCount) := T.bodyDomains hT q.2
  have H := contDiffAt_movingPathCoefficients T hT d Prod.fst p
    (affineBody_angleFamily_smooth T hT) (sewingCoordinate_smooth T T.bodyCount)
    (fun v ↦ T.movingAssembledWidth_pos hT d Prod.fst v p hp) x.val.1
  have hc : ContinuousAt (fun q : SewingParameters T.edges T.bodyCount ↦
      finiteCoordinate (d q x.val.1) x.val.2) p :=
    ((continuous_finiteCoordinate x.val.2).comp ((T.bodyDomains_continuous hT x.val.1).comp continuous_snd)).continuousAt
  exact (H.continuousAt.fst.mul hc).add H.continuousAt.snd

private theorem affineBodyExternalCoordinate_lt (T : DomainTree O) (hT : T.Valid)
    (p q : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) (hq : SewingPositive q)
    (x y : T.ExternalInput) (hxy : affineBodyExternalCoordinate T hT p x < affineBodyExternalCoordinate T hT p y) :
    affineBodyExternalCoordinate T hT q x < affineBodyExternalCoordinate T hT q y := by
  let P (t : ℝ) : SewingParameters T.edges T.bodyCount :=
    (fun e ↦ (1-t) * p.1 e + t * q.1 e, fun j ↦ (1-t) * p.2 j + t * q.2 j)
  let f (t : ℝ) := affineBodyExternalCoordinate T hT (P t) y - affineBodyExternalCoordinate T hT (P t) x
  have hP (t : ℝ) (ht : t ∈ Icc 0 1) : SewingPositive (P t) := by
    intro e
    obtain ⟨h₀,h₁⟩ := ht
    by_cases ht1 : t = 1
    · simpa [P, ht1] using hq e
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne h₁ ht1)) (hp e))
        (mul_nonneg h₀ (hq e).le)
  have hc : Continuous P := (continuous_pi fun _ ↦ by fun_prop).prodMk
    (continuous_pi fun _ ↦ by fun_prop)
  have hf : ContinuousOn f (Icc 0 1) := by
    intro t ht
    have H (z : T.ExternalInput) := affineBodyExternalCoordinate_continuousAt T hT (P t)
      (fun e ↦ (hP t ht e).le) z
    exact (((H y).comp hc.continuousAt).sub ((H x).comp hc.continuousAt)).continuousWithinAt
  have hne : x ≠ y := fun h ↦ hxy.ne (congrArg _ h)
  by_contra hn
  have h₀ : 0 ≤ f 0 := by
    have h : P 0 = p := Prod.ext (funext fun _ ↦ by simp [P]) (funext fun _ ↦ by simp [P])
    simpa only [f, h, sub_nonneg] using hxy.le
  have h₁ : f 1 ≤ 0 := by
    have h : P 1 = q := Prod.ext (funext fun _ ↦ by simp [P]) (funext fun _ ↦ by simp [P])
    simpa only [f, h, sub_nonpos] using le_of_not_gt hn
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf ⟨h₁,h₀⟩
  exact hne ((affineBodyExternalCoordinate_injective T hT (P t) (hP t ht)) (sub_eq_zero.mp he).symm)

/-- The exact external indexing is independent of both positive sewing
coordinates and component body coordinates. -/
theorem affineBodyExternalIndex_eq (T : DomainTree O) (hT : T.Valid)
    (p q : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) (hq : SewingPositive q) :
    T.affineBodyExternalIndex hT p hp = T.affineBodyExternalIndex hT q hq := by
  let P := T.affineBodyExternalIndex hT p hp
  let Q := T.affineBodyExternalIndex hT q hq
  have hm : StrictMono (Q ∘ P.symm) := by
    intro i j hij
    have h : affineBodyExternalCoordinate T hT p (P.symm i) <
        affineBodyExternalCoordinate T hT p (P.symm j) := by
      rw [affineBodyExternalCoordinate_eq T hT p hp, affineBodyExternalCoordinate_eq T hT p hp]
      change finiteCoordinate _ (P (P.symm i)) < finiteCoordinate _ (P (P.symm j))
      rw [P.apply_symm_apply, P.apply_symm_apply]
      exact (coordinate_strictMono _) hij
    have H := affineBodyExternalCoordinate_lt T hT p q hp hq _ _ h
    rw [affineBodyExternalCoordinate_eq T hT q hq, affineBodyExternalCoordinate_eq T hT q hq] at H
    exact (coordinate_strictMono _).lt_iff_lt.1 H
  apply Equiv.ext
  intro x
  have H := congrFun hm.eq_id (P x)
  simpa only [Function.comp_apply, Equiv.symm_apply_apply, id_eq] using H.symm

end JainFirst.NativeInterface.V2.DomainTree

