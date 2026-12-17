module

public import JainFirst.NativeInterface.V2.AffineBodyCornerConformalLimit
public import JainFirst.NativeInterface.V2.AffineNormalizedCornerLimits
import all JainFirst.NativeInterface.V2.AffineBodyCornerConformalLimit
import all JainFirst.NativeInterface.V2.AffineBodyEdgeComparison
import all JainFirst.NativeInterface.V2.AffineNormalizedCornerLimits
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineParentFrame
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.TreeMarkedParentTransport
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
The positive normalized moving parents converge to the actual ordered
corner on the limiting bodies. The witnesses are the raw moving-corner
gauges postcomposed with the exact parent normalization.
-/

open Filter
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

/-- Exact forward convergence of the actual normalized moving parent. -/
theorem affineNormalizedBody_corner_conformalLimit (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges T.bodyCount) (hseq : ∀ k, SewingPositive (seq k))
    (hlim : Tendsto seq atTop (𝓝 p)) :
    let U := T.withComponentDomains (T.bodyDomains hT p.2)
    let hU := withComponentDomains_valid hT (T.bodyDomains hT p.2)
    let A := U.affineContract hU p hp
    let W := A.contraction.tree
    let D (k : ℕ) := (T.affineNormalizedBodyParent hT (seq k)).val
    let φ (v : Fin (W.edges + 1)) (k : ℕ) := T.affineBodyCornerGauge hT p (seq k) hp (hseq k) v
    let ψ (v : Fin (W.edges + 1)) (k : ℕ) := (φ v k).trans
      (stableNormalizer (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT (seq k) (hseq k)))
    TreeConformalLimit (T.affineParentLabels hT T.bodyCount) D W ψ := by
  dsimp only
  have hD : (fun k ↦ (T.affineNormalizedBodyParent hT (seq k)).val) =
      (fun k ↦ (stableNormalizedDomain (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT (seq k) (hseq k))).val) :=
    funext fun k ↦ congrArg Subtype.val (affineNormalizedBodyParent_positive T hT (seq k) (hseq k))
  rw [hD]
  exact (T.affineBodyCorner_conformalLimit hT p hp seq hseq hlim).normalize_parents (T.sewnArity_stable hT)

/-- The checked normalized body patches realize the exact ordered
contraction at every nonnegative moving-body parameter. -/
theorem affineNormalizedBodyTrackedCornerLimit (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) :
    let ds := T.bodyDomains hT p.2
    TrackedCornerLimit (T.withComponentDomains ds) (withComponentDomains_valid hT ds)
      (T.affineNormalizedBodySewingPatch hT 0).parentLabels
      (T.affineNormalizedBodySewingPatch hT 0).parentDomain p :=
  (T.affineBodyTrackedCornerLimit hT p hp).toNormalizedPatch

private theorem affineBounded_identity_of_allZero (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e) (hF : T.edges ≤ fuel) (h0 : ∀ e, p e = 0) :
    affineBounded fuel T hT p hp hF = affineIdentity T hT {e | p e = 0} h0 := by
  cases fuel with
  | zero => rw [affineBounded]
  | succ fuel => rw [affineBounded, dite_eq_left h0]

/-- At the deepest corner the limit gauges are the actual positive patch
gauges on all the original moving body representatives. -/
theorem affineNormalizedBody_nodal_conformalLimit (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (h0 : SewingNodal p)
    (seq : ℕ → SewingParameters T.edges T.bodyCount) (hseq : ∀ k, SewingPositive (seq k))
    (hlim : Tendsto seq atTop (𝓝 p)) :
    TreeConformalLimit (T.affineParentLabels hT T.bodyCount)
      (fun k ↦ (T.affineNormalizedBodyParent hT (seq k)).val)
      (T.withComponentDomains (T.bodyDomains hT p.2))
      (fun v k ↦ T.affineNormalizedBodyGauge hT v (seq k) (hseq k)) := by
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  let hp : ∀ e, 0 ≤ p.1 e := fun e ↦ (h0 e).ge
  let A := U.affineContract hU p hp
  let N (k : ℕ) := stableNormalizer (T.sewnArity_stable hT) (T.affineBodyPositiveDomain hT (seq k) (hseq k))
  have H := affineNormalizedBody_corner_conformalLimit T hT p hp seq hseq hlim
  change TreeConformalLimit (T.affineParentLabels hT T.bodyCount)
    (fun k ↦ (T.affineNormalizedBodyParent hT (seq k)).val) A.contraction.tree
    (fun v k ↦ ((A.gauge (A.contraction.origin v)).symm.trans
      (T.affineBodyPositiveGauge hT (seq k) (hseq k) (A.contraction.origin v))).trans (N k)) at H
  have hA : A = affineIdentity U hU {e | p.1 e = 0} h0 :=
    affineBounded_identity_of_allZero T.edges U hU p.1 hp le_rfl h0
  rw [hA] at H
  exact H

private theorem treeConformalLimit_transfer_limitTree {n : ℕ} {X : Fin (n + 1) → O}
    {ds : ℕ → Domain n} {U V : DomainTree O} (h : U = V)
    {φ : Fin (U.edges + 1) → ℕ → DiscAutomorphism} {ψ : Fin (V.edges + 1) → ℕ → DiscAutomorphism}
    (hφ : HEq φ ψ) (H : TreeConformalLimit X ds U φ) : TreeConformalLimit X ds V ψ := by
  cases h
  cases eq_of_heq hφ
  exact H

/-- The centered nodal limit is the given original tree, and the
forward limit uses the same gauges as the normalized positive patches. -/
theorem affineNormalizedBody_center_nodal_conformalLimit (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (h0 : SewingNodal p) (hc : p.2 = T.bodyCenter hT)
    (seq : ℕ → SewingParameters T.edges T.bodyCount) (hseq : ∀ k, SewingPositive (seq k))
    (hlim : Tendsto seq atTop (𝓝 p)) :
    TreeConformalLimit (T.affineParentLabels hT T.bodyCount)
      (fun k ↦ (T.affineNormalizedBodyParent hT (seq k)).val) T
      (fun v k ↦ T.affineNormalizedBodyGauge hT v (seq k) (hseq k)) := by
  have hU : T.withComponentDomains (T.bodyDomains hT p.2) = T := by
    rw [hc, bodyDomains_center]
    cases T
    rfl
  exact treeConformalLimit_transfer_limitTree hU HEq.rfl (affineNormalizedBody_nodal_conformalLimit T hT p h0 seq hseq hlim)

end JainFirst.NativeInterface.V2.DomainTree
