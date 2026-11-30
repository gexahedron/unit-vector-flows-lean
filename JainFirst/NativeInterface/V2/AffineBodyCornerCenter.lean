module

public import JainFirst.NativeInterface.V2.AffineBodyCornerCertificate
public import JainFirst.NativeInterface.V2.AffineCornerConformalLimit
import all JainFirst.NativeInterface.V2.AffineBodyCornerCertificate
import all JainFirst.NativeInterface.V2.AffineCornerConformalLimit
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.TrackedCornerPlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc

open Filter
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

/-- Holding the body centres fixed realizes the actual moving-family slice.
The same fixed parent labels, actual component domains and ordered flags
are used on this slice. -/
theorem affineBody_center_corner_conformalLimit (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e)
    (hCenter : p.2 = T.bodyCenter hT) :
    let ds := T.bodyDomains hT p.2
    let U := T.withComponentDomains ds
    let hU := withComponentDomains_valid hT ds
    let A := (U.affineContract hU p hp).contraction
    A.OrderedSplices ∧
    ∀ seq, (hseq : ∀ k, SewingPositive (seq k)) → Tendsto seq atTop (𝓝 p) →
      (∀ k, (seq k).2 = T.bodyCenter hT) →
      ∃ φ, TreeConformalLimit (T.affineParentLabels hT T.bodyCount)
        (fun k ↦ T.affineBodyPositiveDomain hT (seq k) (hseq k)) A.tree φ := by
  dsimp only
  let ds := T.bodyDomains hT p.2
  let U := T.withComponentDomains ds
  let hU := withComponentDomains_valid hT ds
  let A := (U.affineContract hU p hp).contraction
  let B := (T.affineContract hT p hp).contraction
  refine ⟨U.affineContract_ordered hU p hp,?_⟩
  intro seq hseq hlim hseqBody
  have hTree : A.tree = B.tree := T.affineBodyContraction_center_tree hT p hp hCenter
  have hParent : (fun k ↦ T.affineBodyPositiveDomain hT (seq k) (hseq k)) =
      (fun k ↦ T.affineParentDomain hT (seq k) (hseq k)) :=
    funext fun k ↦ (T.affineBodyParentDomain_positive hT (seq k) (hseq k)).symm.trans
      (T.affineBodyParentDomain_center hT (seq k) (hseq k) (hseqBody k))
  change ∃ φ, TreeConformalLimit (T.affineParentLabels hT T.bodyCount)
    (fun k ↦ T.affineBodyPositiveDomain hT (seq k) (hseq k)) A.tree φ
  rw [hParent,hTree]
  exact ⟨_, T.affineContract_corner_conformalLimit hT p hp seq hseq hlim⟩

/-- The actual moving-body certificate follows when every body parameter
space is zero-dimensional. -/
theorem affineBodyTrackedCornerLimit_of_bodyCount_zero (T : DomainTree O) (hT : T.Valid)
    (hb : T.bodyCount = 0) (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) :
    T.AffineBodyTrackedCornerLimit hT p hp := by
  have hCenter (u : Fin T.bodyCount → ℝ) : u = T.bodyCenter hT := by
    funext i
    have h := i.isLt
    omega
  have h := T.affineBody_center_corner_conformalLimit hT p hp (hCenter p.2)
  exact ⟨h.1, fun seq hseq hlim ↦ h.2 seq hseq hlim (fun k ↦ hCenter (seq k).2)⟩

end JainFirst.NativeInterface.V2.DomainTree

