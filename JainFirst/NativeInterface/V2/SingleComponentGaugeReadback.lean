module

public import JainFirst.NativeInterface.V2.SingleComponentRecoveredBody
public import JainFirst.NativeInterface.V2.SingleComponentCompactGeometry
public import JainFirst.NativeInterface.V2.AffineNormalizedGaugeAnchors
import all JainFirst.NativeInterface.V2.SingleComponentRecoveredBody
import all JainFirst.NativeInterface.V2.SingleComponentCalibration
import all JainFirst.NativeInterface.V2.AffineNormalizedGaugeAnchors
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineRecoveryBodies
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.NativeInterface.Coherence

/-! The exact positive affine gauge agrees with the one-component
calibration once its parent is the measured marked disc. -/

open Filter Function Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.SingleComponentRecovery

open Floer DomainTree

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {n m : ℕ}
  {X : Fin (n+2) → O} {Y : Fin (m+2) → O} {ds : ℕ → Domain (n+1)}
  {d : Domain (m+1)} {φ : ℕ → DiscAutomorphism} {π : Fin (n+2) → Fin (m+2)}
  (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)

local notation "L" => (layout hm hφ)
local notation "T" => (tree hm hφ)
local notation "v" => ComponentBlockLayout.center (layout hm hφ)
local notation "hT" => (valid hm hφ)
local notation "hA" => (parentArity hm hφ)
local notation "hC" => (centerArity hm hφ)

def calibratedGauge (k : ℕ) : DiscAutomorphism :=
  ComponentCalibration.gauge hm d (ds k) ((L).first 0) ((L).first (Fin.last m))
    (first_lt_last_anchor hm hφ)

theorem calibratedGauge_puncture_tendsto (i : Fin (n+2)) :
    Tendsto (fun k ↦ (calibratedGauge hm hφ k).invFun ((ds k).puncture i)) atTop (𝓝 (d.puncture (π i))) :=
  ComponentCalibration.gauge_puncture_tendsto hm hφ (first_lt_last_anchor hm hφ)
    (cluster_firstFiniteClusterIndex _ _ (0 : Fin (m+1)))
    (cluster_firstFiniteClusterIndex _ _ (Fin.last m)) i

theorem calibratedGauge_tendsto_jets (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ d.surface) (r : ℕ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r ((φ k).invFun ∘ (calibratedGauge hm hφ k).toFun) d.surface)
      (iteratedFDerivWithin ℝ r (id : ℂ → ℂ) d.surface) atTop K :=
  ComponentCalibration.relative_tendsto_jets hm hφ (first_lt_last_anchor hm hφ)
    (cluster_firstFiniteClusterIndex _ _ (0 : Fin (m+1)))
    (cluster_firstFiniteClusterIndex _ _ (Fin.last m)) K hK hKS r

private theorem center_affineComponentFrameIndex (i : Fin 3) :
    Fin.cast (congrArg (·+1) hC) ((T).affineComponentFrameIndex hT v i) =
      frameIndex (show 2 ≤ m+1 by omega) i := by
  apply Fin.ext
  fin_cases i
  · rfl
  · rfl
  · exact hC

private theorem center_affineNormalizedFrameIndex (i : Fin 3) :
    Fin.cast (congrArg (·+1) hA) ((T).affineNormalizedFrameIndex hT v i) =
      ComponentCalibration.sourceAnchor ((L).first 0) ((L).first (Fin.last m)) i := by
  fin_cases i
  · exact Fin.ext rfl
  · have hI := centerFlagIndex hm hφ ((T).firstFlag hT v).2
    change Fin.cast hA ((T).recoveryFlagIndex hT ((T).firstFlag hT v)) = (L).first 0 at hI
    exact Fin.ext (congrArg (fun a : Fin (n+1) ↦ a.val+1) hI)
  · have hI := centerFlagIndex hm hφ ((T).lastFlag hT v).2
    have hJ : Fin.cast hC ((T).lastFlag hT v).2 = Fin.last m := by
      apply Fin.ext
      have hl : ((T).lastFlag hT v).2.val+1 = (T).arity v :=
        congrArg Fin.val (lastFlag_succ_eq (T) hT v)
      change ((T).lastFlag hT v).2.val = m
      have hAr : (T).arity v = m+1 := hC
      omega
    rw [hJ] at hI
    exact Fin.ext (congrArg (fun a : Fin (n+1) ↦ a.val+1) hI)

/-- Exact agreement of the selected gauge with the observed calibration
at every original source point, including its open boundary sides. -/
theorem affineGauge_eqOn_calibratedGauge (k : ℕ)
    (p : SewingParameters (T).edges (T).bodyCount) (hp : SewingPositive p)
    (hD : ((T).affineNormalizedBodyParent hT p).val = typedParent hm hφ k) :
    EqOn ((T).affineNormalizedBodyGauge hT v p hp).toFun
      (calibratedGauge hm hφ k).toFun closedDisc := by
  let a := (L).first 0
  let b := (L).first (Fin.last m)
  let A := (T).affineNormalizedBodyGauge hT v p hp
  let B := calibratedGauge hm hφ k
  let anchors (i : Fin 3) := d.puncture (frameIndex (show 2 ≤ m+1 by omega) i)
  have hInj : Injective anchors := (V4.polygonDomain_puncture_injective d).comp
    (frameIndex_strictMono (show 2 ≤ m+1 by omega)).injective
  have hCl (i : Fin 3) : anchors i ∈ closedDisc := Metric.sphere_subset_closedBall
    (d.puncture_mem_discBoundary _)
  apply discGauge_eqOn_of_three_matches A B anchors hInj hCl
  intro i
  have hA' := (T).affineNormalizedBodyGauge_frame hT v p hp i
  have hSrc := TwoEdgeCorner.puncture_eq_of_heq_domains hC (centerDomain_heq hm hφ)
    (i := (T).affineComponentFrameIndex hT v i)
    (j := frameIndex (show 2 ≤ m+1 by omega) i)
    (congrArg Fin.val (center_affineComponentFrameIndex hm hφ i))
  rw [hSrc,hD,typedParent_puncture hm hφ,center_affineNormalizedFrameIndex hm hφ i] at hA'
  have hInv := ComponentCalibration.gauge_inv_anchor hm d (ds k) a b (first_lt_last_anchor hm hφ) i
  change B.invFun ((ds k).puncture (ComponentCalibration.sourceAnchor a b i)) = anchors i at hInv
  have hB' : B.toFun (anchors i) = (ds k).puncture (ComponentCalibration.sourceAnchor a b i) := by
    rw [← hInv, B.inverse.2 (Metric.sphere_subset_closedBall ((ds k).puncture_mem_discBoundary _))]
  exact hA'.trans hB'.symm

end JainFirst.NativeInterface.V2.SingleComponentRecovery
