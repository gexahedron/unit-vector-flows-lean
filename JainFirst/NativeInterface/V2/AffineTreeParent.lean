module

public import JainFirst.NativeInterface.V2.AffinePositiveConformalLimit
import all JainFirst.NativeInterface.V2.AffinePositiveConformalLimit
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
A fully sewn affine tree has one actual domain of the predicted arity.
Its ordered parent labels are independent of the positive coordinates.
-/

open Filter Function Set
open scoped BigOperators Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

/-- Arity after sewing every edge of a stable domain tree. -/
def sewnArity (T : DomainTree O) : ℕ := (∑ v, T.arity v) - T.edges

theorem affineContract_positive_root_arity (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    (T.affineContract hT p (fun e ↦ (hp e).le)).contraction.tree.arity 0 = T.sewnArity := by
  let A := (T.affineContract hT p (fun e ↦ (hp e).le)).contraction
  have hEdge := affineContract_positive_edges T hT p hp
  have h := A.parent_arity
  change A.tree.edges = 0 at hEdge
  rw [sum_arity_zeroEdges A.tree hEdge] at h
  change A.tree.arity 0 = (∑ v, T.arity v) - T.edges
  omega

/-- The actual fully sewn domain, typed by the stable tree arity formula. -/
def affineParentDomain (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) : Domain T.sewnArity :=
  affineContract_positive_root_arity T hT p hp ▸
    (T.affineContract hT p (fun e ↦ (hp e).le)).contraction.tree.domain 0

theorem affineParentDomain_heq (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    HEq
      ((T.affineContract hT p (fun e ↦ (hp e).le)).contraction.tree.domain 0)
      (T.affineParentDomain hT p hp) := by
  unfold affineParentDomain
  exact (eqRec_heq _ _).symm

theorem affineParentDomain_surface (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    (T.affineParentDomain hT p hp).surface =
      ((T.affineContract hT p (fun e ↦ (hp e).le)).contraction.tree.domain 0).surface :=
  (TwoEdgeCorner.surface_eq_of_heq_domains (affineContract_positive_root_arity T hT p hp)
    (affineParentDomain_heq T hT p hp)).symm

/-- The actual ordered labels of the fully sewn affine parent at this parameter. -/
def affineParentLabelsAt (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) : Fin (T.sewnArity + 1) → O :=
  affineContract_positive_root_arity T hT p hp ▸
    (T.affineContract hT p (fun e ↦ (hp e).le)).contraction.tree.labels 0

theorem affineParentLabelsAt_heq (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    HEq
      ((T.affineContract hT p (fun e ↦ (hp e).le)).contraction.tree.labels 0)
      (T.affineParentLabelsAt hT p hp) := by
  unfold affineParentLabelsAt
  have hcast {n m : ℕ} (h : n = m) (L : Fin (n + 1) → O) :
      HEq L ((h ▸ L) : Fin (m + 1) → O) := by
    cases h
    rfl
  exact hcast _ _

/-- The fully sewn parent labels are identical for any two positive parameters. -/
theorem affineParentLabelsAt_eq (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p q : SewingParameters T.edges b) (hp : SewingPositive p) (hq : SewingPositive q) :
    T.affineParentLabelsAt hT p hp = T.affineParentLabelsAt hT q hq := by
  let seq (k : ℕ) := if k = 0 then p else q
  have hseq (k : ℕ) : SewingPositive (seq k) := by
    by_cases hk : k = 0
    · simpa only [seq, ite_eq_left hk] using hp
    · simpa only [seq, ite_eq_right hk] using hq
  have hlim : Tendsto seq atTop (𝓝 q) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun _ hk ↦ by
      simp only [seq, ite_eq_right hk.ne'])
  obtain ⟨_, _, hlabel, _⟩ := affineContract_positive_conformalLimit T hT seq q hseq hq hlim
  have h : HEq
      ((T.affineContract hT p (fun e ↦ (hp e).le)).contraction.tree.labels 0)
      ((T.affineContract hT q (fun e ↦ (hq e).le)).contraction.tree.labels 0) := hlabel 0
  exact eq_of_heq (((affineParentLabelsAt_heq T hT p hp).symm.trans h).trans
    (affineParentLabelsAt_heq T hT q hq))

/-- A fixed positive parameter used to choose the common labelled parent. -/
def unitSewingParameter (T : DomainTree O) (b : ℕ) : SewingParameters T.edges b :=
  (fun _ ↦ 1, fun _ ↦ 0)

theorem unitSewingParameter_positive (T : DomainTree O) (b : ℕ) :
    SewingPositive (T.unitSewingParameter b) := fun _ ↦ one_pos

/-- The common parent labels throughout the positive affine family. -/
def affineParentLabels (T : DomainTree O) (hT : T.Valid) (b : ℕ) : Fin (T.sewnArity + 1) → O :=
  T.affineParentLabelsAt hT (T.unitSewingParameter b) (T.unitSewingParameter_positive b)

theorem affineParentLabels_eq (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    T.affineParentLabels hT b = T.affineParentLabelsAt hT p hp :=
  affineParentLabelsAt_eq T hT _ _ (T.unitSewingParameter_positive b) hp

end JainFirst.NativeInterface.V2.DomainTree
