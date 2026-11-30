module

public import JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
public import JainFirst.NativeInterface.V2.AffineBodyCornerCenter
public import JainFirst.NativeInterface.V2.AffineBodyParentContinuity
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineBodyCornerCenter
import all JainFirst.NativeInterface.V2.AffineBodyCornerCertificate
import all JainFirst.NativeInterface.V2.AffineCornerConformalLimit
import all JainFirst.NativeInterface.V2.TreeMarkedParentTransport
import all JainFirst.NativeInterface.V2.AffineParentFrame
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.TrackedCornerPlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
Transport the actual tracked corner, including its exact ordered splice
certificate, to the normalized marked parent family.
-/

open Filter
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {b n : ℕ}

/-- Parent normalization leaves the exact same retained flags, labelled
corner components and ordered splice certificate. -/
theorem TrackedCornerLimit.normalize_parent {T : DomainTree O} {hT : T.Valid}
    {X : Fin (n + 1) → O} {parent : SewingParameters T.edges b → Domain n}
    {p : SewingParameters T.edges b} (h : TrackedCornerLimit T hT X parent p) (hn : 2 ≤ n) :
    TrackedCornerLimit T hT X (fun q ↦ (stableNormalizedDomain hn (parent q)).val) p := by
  obtain ⟨A, hA, hLimit⟩ := h
  refine ⟨A, hA, fun seq hseq hlim ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hLimit seq hseq hlim
  exact ⟨_, hφ.normalize_parents hn⟩

namespace DomainTree

/-- The normalized parent varies continuously on the whole positive
moving-body parameter space. -/
theorem affineNormalizedBodyParent_continuousOn_positive (T : DomainTree O) (hT : T.Valid) :
    ContinuousOn (T.affineNormalizedBodyParent hT) {p | SewingPositive p} :=
  (continuous_stableNormalizedDomain (T.sewnArity_stable hT)).comp_continuousOn
    (T.affineBodyParentDomain_continuousOn_positive hT)

/-- The checked fixed-body conformal-limit theorem transfers to the
normalized positive sequence by actual gauge postcomposition. -/
theorem affineContract_normalized_corner_conformalLimit (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges b) (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p)) :
    let A := T.affineContract hT p hp
    let U := A.contraction.tree
    let ds (k : ℕ) := T.affineParentDomain hT (seq k) (hseq k)
    let D (k : ℕ) := (stableNormalizedDomain (T.sewnArity_stable hT) (ds k)).val
    let φ (v : Fin (U.edges + 1)) (k : ℕ) := T.affineCornerGauge hT p (seq k) hp (fun e ↦ (hseq k e).le) v
    let ψ (v : Fin (U.edges + 1)) (k : ℕ) := (φ v k).trans (stableNormalizer (T.sewnArity_stable hT) (ds k))
    TreeConformalLimit (T.affineParentLabels hT b) D U ψ :=
  (affineContract_corner_conformalLimit T hT p hp seq hseq hlim).normalize_parents (T.sewnArity_stable hT)

/-- The normalized patch of the installed body tree uses exactly the same
ordered corner certificate as the corresponding raw moving family. -/
theorem AffineBodyTrackedCornerLimit.toNormalizedPatch {T : DomainTree O} {hT : T.Valid}
    {p : SewingParameters T.edges T.bodyCount} {hp : ∀ e, 0 ≤ p.1 e}
    (h : T.AffineBodyTrackedCornerLimit hT p hp) :
    let ds := T.bodyDomains hT p.2
    TrackedCornerLimit (T.withComponentDomains ds) (withComponentDomains_valid hT ds)
      (T.affineNormalizedBodySewingPatch hT 0).parentLabels
      (T.affineNormalizedBodySewingPatch hT 0).parentDomain p :=
  h.toTrackedCornerLimit.normalize_parent (T.sewnArity_stable hT)

/-- In the absence of moving-body degrees of freedom, the actual normalized
patch has a checked tracked limit at every nonnegative parameter. -/
theorem affineNormalizedBodyTrackedCornerLimit_of_bodyCount_zero (T : DomainTree O) (hT : T.Valid)
    (hb : T.bodyCount = 0) (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) :
    let ds := T.bodyDomains hT p.2
    TrackedCornerLimit (T.withComponentDomains ds) (withComponentDomains_valid hT ds)
      (T.affineNormalizedBodySewingPatch hT 0).parentLabels
      (T.affineNormalizedBodySewingPatch hT 0).parentDomain p :=
  (affineBodyTrackedCornerLimit_of_bodyCount_zero T hT hb p hp).toNormalizedPatch

end DomainTree
end JainFirst.NativeInterface.V2
