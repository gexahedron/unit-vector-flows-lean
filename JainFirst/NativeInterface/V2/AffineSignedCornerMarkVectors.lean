module

public import JainFirst.NativeInterface.V2.AffineSignedCornerMarks
public import JainFirst.NativeInterface.V2.AffineBodyCornerConformalLimit
public import JainFirst.NativeInterface.V2.TreeLimitMarkClusters
import all JainFirst.NativeInterface.V2.AffineSignedCornerMarks
import all JainFirst.NativeInterface.V2.AffineRecoveryPositiveReadback
import all JainFirst.NativeInterface.V2.AffineBodyCornerCoordinates
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.TreeLimitMarkClusters
import all JainFirst.NativeInterface.Coherence

/-! The jointly smooth finite vector of signed, relatively framed marks
takes the actual conformal cluster values at the corner. -/

open Filter Function Set
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

local notation "Param" => SewingParameters T.edges T.bodyCount
local notation "d" => (fun p : Param ↦ T.bodyDomains hT (Prod.snd p))
local notation "U" => (fun p : Param ↦ T.withComponentDomains (d p))
local notation "hU" => (fun p : Param ↦ withComponentDomains_valid hT (d p))

local notation "cornerTree" => (fun r hr ↦
  EdgeSetContraction.tree (AffineContraction.contraction (affineContract (U r) (hU r) r hr)))

set_option maxHeartbeats 2000000 in
theorem affineBodyCornerMarkVector_exists_signedSmoothOn (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e)
    (v : Fin ((cornerTree p hp).edges+1)) :
    ∃ (V : Set Param) (F : Param → Fin T.sewnArity → ℂ), IsOpen V ∧ p ∈ V ∧ ContDiffOn ℝ ∞ F V ∧
      ∀ (q : Param) (hq : SewingPositive q) (j : Fin T.sewnArity),
        F q j = realBoundaryPoint (T.affineBodyCornerPulledCoordinate hT p q hp hq v j) := by
  let x (j : Fin T.sewnArity) := (T.recoveryExternalIndex hT).symm j
  have H (j : Fin T.sewnArity) := T.affineBodyCornerMark_exists_signedSmoothOn hT p hp v (x j)
  choose V f hOpen hMem hSmooth hEq using H
  refine ⟨⋂ j, V j,fun q j ↦ f j q,isOpen_iInter_of_finite hOpen,mem_iInter.mpr hMem,?_,?_⟩
  · exact contDiffOn_pi.mpr fun j ↦ (hSmooth j).mono (iInter_subset _ j)
  intro q hq j
  change f j q = _
  rw [hEq j q hq, affineBodyExternalIndex_eq_recoveryExternalIndex T hT q hq]
  exact congrArg (realBoundaryPoint ∘ T.affineBodyCornerPulledCoordinate hT p q hp hq v)
    ((T.recoveryExternalIndex hT).apply_symm_apply j)

theorem affineBodyCornerMarkVector_exists_signedSmooth (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e)
    (v : Fin ((cornerTree p hp).edges+1)) :
    ∃ F : Param → Fin T.sewnArity → ℂ, ContDiffAt ℝ ∞ F p ∧
      ∀ (q : Param) (hq : SewingPositive q) (j : Fin T.sewnArity),
        F q j = realBoundaryPoint (T.affineBodyCornerPulledCoordinate hT p q hp hq v j) := by
  obtain ⟨V,F,hV,hpV,hF,hEq⟩ := T.affineBodyCornerMarkVector_exists_signedSmoothOn hT p hp v
  exact ⟨F,hF.contDiffAt (hV.mem_nhds hpV),hEq⟩

set_option maxHeartbeats 2300000 in
/-- The signed model takes the exact framed cluster value for each parent
mark along any positive sequence converging to the given corner. -/
theorem affineBodyCornerMarkVector_value_of_clusters (p : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e)
    (v : Fin ((cornerTree p hp).edges+1))
    (F : Param → Fin T.sewnArity → ℂ) (hF : ContDiffAt ℝ ∞ F p)
    (hEq : ∀ (q : Param) (hq : SewingPositive q) (j : Fin T.sewnArity),
      F q j = realBoundaryPoint (T.affineBodyCornerPulledCoordinate hT p q hp hq v j))
    (seq : ℕ → Param) (hseq : ∀ k, SewingPositive (seq k)) (hlim : Tendsto seq atTop (𝓝 p))
    (π : Fin (T.sewnArity+1) → Fin (((cornerTree p hp).arity v)+1))
    (hMark : ∀ i, Tendsto (fun k ↦ (T.affineBodyCornerGauge hT p (seq k) hp (hseq k) v).invFun
      ((T.affineBodyPositiveDomain hT (seq k) (hseq k)).puncture i)) atTop
      (𝓝 (((cornerTree p hp).domain v).puncture (π i)))) (j : Fin T.sewnArity) :
    F p j = (outputFrame ((cornerTree p hp).domain v)).toFun (((cornerTree p hp).domain v).puncture (π j.succ)) := by
  let P := (cornerTree p hp).domain v
  have ht := ((continuous_apply j).continuousAt.comp hF.continuousAt).tendsto.comp hlim
  have hFrame := (outputFrame_toFun_continuous P).continuousAt.tendsto.comp (hMark j.succ)
  apply tendsto_nhds_unique ht
  apply hFrame.congr
  intro k
  have h := T.affineBodyCornerPulledCoordinate_puncture hT p (seq k) hp (hseq k) v j
  change (outputFrame P).toFun ((T.affineBodyCornerGauge hT p (seq k) hp (hseq k) v).invFun
      ((T.affineBodyPositiveDomain hT (seq k) (hseq k)).puncture j.succ)) = F (seq k) j
  rw [h,hEq (seq k) (hseq k) j]
  exact (outputFrame P).inverse.2 (realBoundaryPoint_mem_closed _)

end JainFirst.NativeInterface.V2.DomainTree
