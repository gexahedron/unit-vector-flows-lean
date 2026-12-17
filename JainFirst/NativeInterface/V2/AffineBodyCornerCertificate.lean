module

public import JainFirst.NativeInterface.V2.AffineBodyParent
public import JainFirst.NativeInterface.V2.TrackedCornerPlumbing
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.TrackedCornerPlumbing
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
# A corner certificate for moving affine bodies

The retained-edge and ordered-flag certificate uses the actual bodies at
the limiting parameter. The positive parent is the existing moving-body
family with its fixed ordered labels.
-/

open Filter Function Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

theorem bodyTree_affineParentLabels (T : DomainTree O) (hT : T.Valid)
    (u : Fin T.bodyCount → ℝ) (b : ℕ) :
    HEq ((T.bodyTree hT u).affineParentLabels (T.bodyTree_valid hT u) b) (T.affineParentLabels hT b) := by
  let U := T.bodyTree hT u
  let hU := T.bodyTree_valid hT u
  let p := T.unitSewingParameter b
  let hp := T.unitSewingParameter_positive b
  exact (heq_of_eq (U.affineParentLabels_eq hU p hp)).trans
    ((affineParentLabelsAt_withComponentDomains T hT (T.bodyDomains hT u) p hp).trans
      (heq_of_eq (T.affineParentLabels_eq hT p hp).symm))

private theorem affineContract_heq_congr {T U : DomainTree O} (h : T = U)
    (hT : T.Valid) (hU : U.Valid) {b : ℕ} (p : SewingParameters T.edges b) (q : SewingParameters U.edges b)
    (he : HEq p q) (hp : ∀ e, 0 ≤ p.1 e) (hq : ∀ e, 0 ≤ q.1 e) :
    HEq (T.affineContract hT p hp) (U.affineContract hU q hq) := by
  subst U
  cases he
  rfl

/-- On the centre slice the moving and original contractions agree,
including their gauges and ordered flags. -/
theorem affineBodyContraction_center (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) (hCenter : p.2 = T.bodyCenter hT) :
    let ds := T.bodyDomains hT p.2
    HEq ((T.withComponentDomains ds).affineContract (withComponentDomains_valid hT ds) p hp)
      (T.affineContract hT p hp) := by
  have h : T.bodyTree hT p.2 = T := by rw [hCenter, T.bodyTree_center hT]
  exact affineContract_heq_congr h (T.bodyTree_valid hT p.2) hT p p HEq.rfl hp hp

private theorem affineContract_tree_eq_congr {T U : DomainTree O} (h : T = U)
    (hT : T.Valid) (hU : U.Valid) {b : ℕ} (p : SewingParameters T.edges b) (q : SewingParameters U.edges b)
    (he : HEq p q) (hp : ∀ e, 0 ≤ p.1 e) (hq : ∀ e, 0 ≤ q.1 e) :
    (T.affineContract hT p hp).contraction.tree = (U.affineContract hU q hq).contraction.tree := by
  subst U
  cases he
  rfl

theorem affineBodyContraction_center_tree (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) (hCenter : p.2 = T.bodyCenter hT) :
    let ds := T.bodyDomains hT p.2
    ((T.withComponentDomains ds).affineContract (withComponentDomains_valid hT ds) p hp).contraction.tree =
      (T.affineContract hT p hp).contraction.tree := by
  have h : T.bodyTree hT p.2 = T := by rw [hCenter, T.bodyTree_center hT]
  exact affineContract_tree_eq_congr h (T.bodyTree_valid hT p.2) hT p p HEq.rfl hp hp

/-- The conformal corner limit is certified on the exact affine contraction
of the bodies at the limiting parameters, with their fixed parent labels. -/
def AffineBodyTrackedCornerLimit (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) : Prop :=
  let ds := T.bodyDomains hT p.2
  let U := T.withComponentDomains ds
  let hU := withComponentDomains_valid hT ds
  let A := (U.affineContract hU p hp).contraction
  A.OrderedSplices ∧
    ∀ seq, (hseq : ∀ k, SewingPositive (seq k)) → Tendsto seq atTop (𝓝 p) →
      ∃ φ, TreeConformalLimit (T.affineParentLabels hT T.bodyCount)
        (fun k ↦ T.affineBodyPositiveDomain hT (seq k) (hseq k)) A.tree φ

/-- The moving certificate gives the tracked corner for the actual body tree
and the existing total parent family, with the fixed ordered labels. -/
theorem AffineBodyTrackedCornerLimit.toTrackedCornerLimit
    {T : DomainTree O} {hT : T.Valid} {p : SewingParameters T.edges T.bodyCount}
    {hp : ∀ e, 0 ≤ p.1 e} (h : T.AffineBodyTrackedCornerLimit hT p hp) :
    let ds := T.bodyDomains hT p.2
    TrackedCornerLimit (T.withComponentDomains ds) (withComponentDomains_valid hT ds)
      (T.affineParentLabels hT T.bodyCount) (T.affineBodyParentDomain hT) p := by
  obtain ⟨hA,hLimit⟩ := h
  let A := ((T.bodyTree hT p.2).affineContract (T.bodyTree_valid hT p.2) p hp).contraction
  refine ⟨A,hA,fun seq hseq hlim ↦ ?_⟩
  obtain ⟨φ,hφ⟩ := hLimit seq hseq hlim
  refine ⟨φ,?_⟩
  have hEq : (fun k ↦ T.affineBodyParentDomain hT (seq k)) =
      (fun k ↦ T.affineBodyPositiveDomain hT (seq k) (hseq k)) :=
    funext fun k ↦ T.affineBodyParentDomain_positive hT (seq k) (hseq k)
  rw [hEq]
  exact hφ

end JainFirst.NativeInterface.V2.DomainTree

