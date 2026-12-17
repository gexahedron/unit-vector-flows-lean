module

public import JainFirst.NativeInterface.V2.AffineBackwardCoverage
public import JainFirst.NativeInterface.V2.AffineNormalizedMovingCornerLimits
import all JainFirst.NativeInterface.V2.AffineBackwardCoverage
import all JainFirst.NativeInterface.V2.AffineNormalizedMovingCornerLimits
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.TrackedCornerPlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc

/-!
One normalized patch family has the actual centered forward limit,
the exact arbitrary-witness backward recovery, and the actual installed
body contraction at each counted corner.
-/

open Filter Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

/-- The normalized moving-body atlas realizes the full tree plumbing
predicate on the same actual component gauges and exact parent sequence. -/
theorem affineNormalizedBodyAtlas_treeRealization (O : Type) :
    TreePlumbingRealization (affineNormalizedBodyAtlas O) := by
  classical
  intro T hT
  let C := T.affineNormalizedBodySewingPatch hT
  let p₀ : SewingParameters T.edges T.bodyCount := (fun _ ↦ 0, T.bodyCenter hT)
  have h₀ : SewingNodal p₀ := fun _ ↦ rfl
  let φ (v : Fin (T.edges + 1)) (p : SewingParameters T.edges T.bodyCount) : DiscAutomorphism :=
    if hp : SewingPositive p then T.affineNormalizedBodyGauge hT v p hp else DiscAutomorphism.refl
  refine ⟨T.bodyCount, T.sewnArity, C, p₀, φ, h₀, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    refine ⟨⟨T, hT, v, rfl, rfl, rfl, rfl, HEq.rfl⟩, ?_, rfl⟩
    exact congrFun (T.bodyDomains_center hT) v
  · intro v w p
    exact ⟨rfl, rfl⟩
  · intro v p hp
    change EqOn ((C v).embed p)
      ((if h : SewingPositive p then T.affineNormalizedBodyGauge hT v p h else DiscAutomorphism.refl).toFun)
      {z | (p, z) ∈ (C v).region}
    rw [dite_eq_left hp]
    exact T.affineNormalizedBodySewingPatch_eq_actual hT v p hp
  · intro seq hseq hlim
    have hφ : (fun v k ↦ φ v (seq k)) = (fun v k ↦ T.affineNormalizedBodyGauge hT v (seq k) (hseq k)) := by
      funext v k
      simp only [φ, dite_eq_left (hseq k)]
    rw [hφ]
    exact T.affineNormalizedBody_center_nodal_conformalLimit hT p₀ h₀ rfl seq hseq hlim
  · intro ds hds h
    exact T.affineNormalizedBodySewingPatch_recovers hT ds hds h
  · intro p hp
    exact (T.affineNormalizedBodyTrackedCornerLimit hT p hp).toCounted

end JainFirst.NativeInterface.V2
