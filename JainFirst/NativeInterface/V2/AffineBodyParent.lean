module

public import JainFirst.NativeInterface.V2.AffineTreeBodyCharts
public import JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
The parent of the moving body chart is the actual affine contraction of
the moved tree. Its ordered labels do not depend on the component moduli.
-/

open Filter
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

set_option maxHeartbeats 1000000 in
theorem affineParentLabelsAt_withComponentDomains (T : DomainTree O) (hT : T.Valid)
    (d : ∀ v, Domain (T.arity v)) {b : ℕ} (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    HEq ((T.withComponentDomains d).affineParentLabelsAt (withComponentDomains_valid hT d) p hp)
      (T.affineParentLabelsAt hT p hp) := by
  let ds (k : ℕ) : ∀ v, Domain (T.arity v) := if k = 0 then d else T.domain
  have hds (v : Fin (T.edges + 1)) : Tendsto (fun k ↦ ds k v) atTop (𝓝 (T.domain v)) := by
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun k hk ↦ ?_)
    simp only [ds, ite_eq_right hk.ne']
  obtain ⟨es, hEq, _⟩ := affineBounded_positive_family T.edges T hT ds hds
    (fun _ ↦ p.1) p.1 (fun _ ↦ hp) hp (fun _ ↦ tendsto_const_nhds) le_rfl
  let U := (T.affineContract hT p (fun e ↦ (hp e).le)).contraction.tree
  let W := T.withComponentDomains d
  let Q := (W.affineContract (withComponentDomains_valid hT d) p (fun e ↦ (hp e).le)).contraction.tree
  have h : Q = U.withComponentDomains (es 0) := hEq 0
  have hLabel : HEq (Q.labels 0) (U.labels 0) := by
    rw [h]
    rfl
  exact ((affineParentLabelsAt_heq W (withComponentDomains_valid hT d) p hp).symm.trans hLabel).trans
    (affineParentLabelsAt_heq T hT p hp)

theorem affineParentLabels_body (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    let d := T.bodyDomains hT p.2
    HEq (T.affineParentLabels hT T.bodyCount)
      ((T.withComponentDomains d).affineParentLabelsAt (withComponentDomains_valid hT d) p hp) :=
  (heq_of_eq (T.affineParentLabels_eq hT p hp)).trans
    (affineParentLabelsAt_withComponentDomains T hT (T.bodyDomains hT p.2) p hp).symm

theorem withComponentDomains_sewnArity (T : DomainTree O) (d : ∀ v, Domain (T.arity v)) :
    (T.withComponentDomains d).sewnArity = T.sewnArity := by
  unfold sewnArity
  rfl

/-- The actual parent at a positive parameter, typed by the original tree's arity. -/
def affineBodyPositiveDomain (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) : Domain T.sewnArity :=
  let d := T.bodyDomains hT p.2
  withComponentDomains_sewnArity T d ▸
    (T.withComponentDomains d).affineParentDomain (withComponentDomains_valid hT d) p hp

private theorem heq_domain_cast {m n : ℕ} (h : m = n) (d : Domain m) :
    HEq d (show Domain n from h ▸ d) := by
  cases h
  rfl

theorem affineBodyPositiveDomain_heq (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    let d := T.bodyDomains hT p.2
    HEq ((T.withComponentDomains d).affineParentDomain (withComponentDomains_valid hT d) p hp)
      (T.affineBodyPositiveDomain hT p hp) := by
  dsimp only [affineBodyPositiveDomain]
  exact heq_domain_cast (withComponentDomains_sewnArity T _) _

private theorem surface_eq_of_domain_cast {m n : ℕ} (h : m = n) (d : Domain m) :
    (show Domain n from h ▸ d).surface = d.surface := by
  cases h
  rfl

theorem affineBodyPositiveDomain_surface (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    let d := T.bodyDomains hT p.2
    (T.affineBodyPositiveDomain hT p hp).surface =
      ((T.withComponentDomains d).affineParentDomain (withComponentDomains_valid hT d) p hp).surface :=
  surface_eq_of_domain_cast (withComponentDomains_sewnArity T _) _

/-- The actual positive parent of the moving body chart, with a fixed value
on the unused nonpositive parent field. -/
def affineBodyParentDomain (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) : Domain T.sewnArity := by
  classical
  exact if hp : SewingPositive p then
    T.affineBodyPositiveDomain hT p hp
  else T.affineParentDomain hT (T.unitSewingParameter T.bodyCount) (T.unitSewingParameter_positive T.bodyCount)

theorem affineBodyParentDomain_positive (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    T.affineBodyParentDomain hT p = T.affineBodyPositiveDomain hT p hp := by
  unfold affineBodyParentDomain
  exact dite_eq_left hp

theorem affineBodyParentDomain_center (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) (hc : p.2 = T.bodyCenter hT) :
    T.affineBodyParentDomain hT p = T.affineParentDomain hT p hp := by
  rw [affineBodyParentDomain_positive T hT p hp]
  let f (ds : ∀ v, Domain (T.arity v)) : Domain T.sewnArity :=
    withComponentDomains_sewnArity T ds ▸
      (T.withComponentDomains ds).affineParentDomain (withComponentDomains_valid hT ds) p hp
  change f (T.bodyDomains hT p.2) = T.affineParentDomain hT p hp
  rw [hc, bodyDomains_center]
  cases T
  rfl

end JainFirst.NativeInterface.V2.DomainTree
