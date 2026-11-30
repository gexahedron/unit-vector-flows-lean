module

public import JainFirst.NativeInterface.V2.AffineBodyCornerMarkers
public import JainFirst.NativeInterface.V2.AffineBodyCornerNodes
public import JainFirst.NativeInterface.V2.AffineBodyCornerCertificate
import all JainFirst.NativeInterface.V2.AffineBodyCornerMarkers
import all JainFirst.NativeInterface.V2.AffineBodyCornerNodes
import all JainFirst.NativeInterface.V2.AffineBodyCornerCertificate
import all JainFirst.NativeInterface.V2.AffineBodyCornerCoordinates
import all JainFirst.NativeInterface.V2.AffineCornerConformalLimit
import all JainFirst.NativeInterface.V2.AffineCornerClusters
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineRealMarkSides
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc

/-!
# Labelled varying-body limits of the actual mixed corners

The moving parent has the same ordered external flags as the frozen
family at the limiting bodies. Marker limits preserve that ordering and
its exact side labels. The same body-dependent gauges give both nodal
collapse directions in the actual ordered contraction.
-/

open Filter Function Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

set_option maxHeartbeats 1800000 in
/-- Positive affine parents with varying body coordinates converge in the
exact relative gauges to the ordered mixed corner on the limiting bodies. -/
theorem affineBodyCorner_conformalLimit (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e)
    (seq : ℕ → SewingParameters T.edges T.bodyCount) (hseq : ∀ k, SewingPositive (seq k))
    (hlim : Tendsto seq atTop (𝓝 p)) :
    let U := T.withComponentDomains (T.bodyDomains hT p.2)
    let hU := withComponentDomains_valid hT (T.bodyDomains hT p.2)
    let A := U.affineContract hU p hp
    let W := A.contraction.tree
    let ds (k : ℕ) := T.affineBodyPositiveDomain hT (seq k) (hseq k)
    let φ (v : Fin (W.edges+1)) (k : ℕ) := T.affineBodyCornerGauge hT p (seq k) hp (hseq k) v
    TreeConformalLimit (T.affineParentLabels hT T.bodyCount) ds W φ := by
  dsimp only
  let U := T.withComponentDomains (T.bodyDomains hT p.2)
  let hU := withComponentDomains_valid hT (T.bodyDomains hT p.2)
  let A := U.affineContract hU p hp
  let W := A.contraction.tree
  let X := T.affineParentLabels hT T.bodyCount
  let ds (k : ℕ) := T.affineBodyPositiveDomain hT (seq k) (hseq k)
  let φ (v : Fin (W.edges+1)) (k : ℕ) := T.affineBodyCornerGauge hT p (seq k) hp (hseq k) v
  have hn : 1 ≤ T.sewnArity := (by decide : 1 ≤ 2).trans (sewingArity_stable T hT T.bodyCount)
  have hX : U.affineParentLabels hU T.bodyCount = X :=
    eq_of_heq (T.bodyTree_affineParentLabels hT p.2 T.bodyCount)
  refine ⟨A.contraction.valid, A.contraction.parent_arity.symm, ?_,
    T.affineBodyCorner_retainedNodeLimits hT p hp seq hseq hlim⟩
  intro v
  let d := W.domain v
  let a := A.contraction.origin v
  let Y := W.labels v
  let U' (k : ℕ) := T.withComponentDomains (T.bodyDomains hT (seq k).2)
  let hU' (k : ℕ) := withComponentDomains_valid hT (T.bodyDomains hT (seq k).2)
  let E (k : ℕ) := (U' k).affinePathCoefficients (hU' k) (seq k).1 a
  have hScale (k : ℕ) : 0 < (E k).1 := affinePathScale_pos (U' k) (hU' k) (seq k).1 (hseq k) a
  let F (k : ℕ) : BoundaryAffine := ⟨(E k).1, hScale k, (E k).2⟩
  let c (k : ℕ) := T.affineBodyCornerPulledCoordinate hT p (seq k) hp (hseq k) v
  have hm : 1 ≤ W.arity v := (by decide : 1 ≤ 2).trans (A.contraction.valid.1 v)
  obtain ⟨π,hπSurj,hπZero,hπ⟩ := U.affineCorner_markedClusters hU p hp seq hseq hlim v
  have hM (j : Fin (T.sewnArity + 1)) :
      Tendsto (fun k ↦ (φ v k).invFun ((ds k).puncture j)) atTop (𝓝 (d.puncture (π j))) := by
    obtain ⟨z,hMoving,hFrozen⟩ := T.affineBodyCorner_puncture_commonLimit hT p hp seq hseq hlim v j
    let H := withComponentDomains_sewnArity T (T.bodyDomains hT p.2)
    have hCast : Fin.cast (congrArg (· + 1) H.symm) j = j := Fin.ext rfl
    change Tendsto (fun k ↦ (U.affineCornerGauge hU p (seq k) hp (fun e ↦ (hseq k e).le) v).invFun
      ((U.affineParentDomain hU (seq k) (hseq k)).puncture (Fin.cast (congrArg (· + 1) H.symm) j)))
      atTop (𝓝 z) at hFrozen
    rw [hCast] at hFrozen
    rw [tendsto_nhds_unique hFrozen (hπ j)] at hMoving
    exact hMoving
  have hOrder (k : ℕ) : StrictMono (c k) := by
    intro i j hij
    change (finiteCoordinate (ds k) i - (E k).2) / (E k).1 <
      (finiteCoordinate (ds k) j - (E k).2) / (E k).1
    exact div_lt_div_of_pos_right (sub_lt_sub_right ((coordinate_strictMono (ds k)) hij) _) (hScale k)
  have hSide := labelledSides_of_affine_clusterExtrema hn hm X Y ds d (φ v) π F c hOrder
  refine as_componentLimit hn hm X Y ds d (φ v) π hπSurj hπZero hM (hSide ?_ ?_ ?_ hM ?_ ?_)
  · intro k j
    change finiteCoordinate (ds k) j =
      (E k).1 * ((finiteCoordinate (ds k) j - (E k).2) / (E k).1) + (E k).2
    field_simp [(hScale k).ne']
    ring
  · intro k x
    exact T.affineBodyCornerGauge_real hT p (seq k) hp (hseq k) v x
  · intro k j
    have h := T.affineBodyCornerPulledCoordinate_puncture hT p (seq k) hp (hseq k) v j
    change (φ v k).invFun ((ds k).puncture j.succ) = (outputFrame d).invFun (realBoundaryPoint (c k j)) at h
    rw [h, (outputFrame d).inverse.2 (realBoundaryPoint_mem_closed _)]
  · intro i
    obtain ⟨j,hj,hFirst,hLabel⟩ := (exactClusterEndpoints U hU p hp seq hseq hlim v i π hπ).1
    rw [hX] at hLabel
    exact ⟨j,hj,hFirst,hLabel⟩
  · intro i hi
    obtain ⟨j,hj,hLast,hLabel⟩ := (exactClusterEndpoints U hU p hp seq hseq hlim v i π hπ).2
    have hI : i.succ = Fin.last (W.arity v) := Fin.ext (by simpa only [Fin.val_succ, Fin.val_last] using hi)
    rw [hX] at hLabel
    exact ⟨j,hj,hLast,hLabel.trans (congrArg Y hI)⟩

/-- At every nonnegative parameter, the exact moving-body contraction gives
the ordered corner certificate for all convergent positive sequences. -/
theorem affineBodyTrackedCornerLimit (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) :
    T.AffineBodyTrackedCornerLimit hT p hp := by
  let U := T.withComponentDomains (T.bodyDomains hT p.2)
  let hU := withComponentDomains_valid hT (T.bodyDomains hT p.2)
  refine ⟨U.affineContract_ordered hU p hp, ?_⟩
  intro seq hseq hlim
  exact ⟨_, T.affineBodyCorner_conformalLimit hT p hp seq hseq hlim⟩

end JainFirst.NativeInterface.V2.DomainTree

