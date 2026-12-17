module

public import JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
public import JainFirst.NativeInterface.V2.AffineRecoveryPositiveReadback
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineRecoveryPositiveReadback
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.AffineRecoveryCalibration
import all JainFirst.NativeInterface.V2.AffineBodyMarkOrder
import all JainFirst.NativeInterface.V2.AffineBodyExtremalFlags
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineBodyAnchors
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc

/-! The normalized gauge sends each fixed component frame to the actual
corresponding marked anchors in the measured normalized parent. -/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

theorem affineNormalizedBodyGauge_output (v : Fin (T.edges+1))
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    (T.affineNormalizedBodyGauge hT v p hp).toFun ((T.bodyDomains hT p.2 v).puncture 0) =
      (T.affineNormalizedBodyParent hT p).val.puncture 0 := by
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  let A := U.affineContract hU p (fun e ↦ (hp e).le)
  let D := T.affineBodyPositiveDomain hT p hp
  let N := stableNormalizer (T.sewnArity_stable hT) D
  have hA := A.outputPoint_eq v
  change (A.gauge v).toFun ((d v).puncture 0) =
    (A.contraction.tree.domain (A.contraction.vertex v)).puncture 0 at hA
  rw [affinePositiveVertex_eq_zero U hU p hp (A.contraction.vertex v)] at hA
  have hAr : A.contraction.tree.arity 0 = T.sewnArity :=
    (affineContract_positive_root_arity U hU p hp).trans (withComponentDomains_sewnArity T d)
  have hD : HEq (A.contraction.tree.domain 0) D :=
    (affineParentDomain_heq U hU p hp).trans (affineBodyPositiveDomain_heq T hT p hp)
  have hOut := TwoEdgeCorner.puncture_eq_of_heq_domains hAr hD
    (i := 0) (j := 0) rfl
  rw [T.affineNormalizedBodyParent_positive hT p hp]
  change N.toFun ((A.gauge v).toFun ((d v).puncture 0)) = (stableNormalizedDomain _ D).val.puncture 0
  rw [hA,hOut]
  exact stableNormalizer_puncture _ _ _

theorem affineNormalizedBodyGauge_input (v : Fin (T.edges+1)) (i : Fin (T.arity v))
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    (T.affineNormalizedBodyGauge hT v p hp).toFun ((T.bodyDomains hT p.2 v).puncture i.succ) =
      (T.affineNormalizedBodyParent hT p).val.puncture (T.recoveryFlagIndex hT ⟨v,i⟩).succ := by
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  let A := U.affineContract hU p (fun e ↦ (hp e).le)
  let D := T.affineBodyPositiveDomain hT p hp
  let N := stableNormalizer (T.sewnArity_stable hT) D
  let x : T.InputFlag := ⟨v,i⟩
  let y := U.leftmostExternal hU x
  let j := U.affineParentExternalIndex hU p hp y
  let k := T.recoveryFlagIndex hT x
  have hY : (y : T.ExternalInput) = T.leftmostExternal hT x :=
    Subtype.ext (leftmostExternal_withComponentDomains T hT d x)
  have hJ : Fin.cast (withComponentDomains_sewnArity T d) j = k := by
    have hIdx := congrFun (congrArg Equiv.toFun
      (affineBodyExternalIndex_eq_recoveryExternalIndex T hT p hp)) (T.leftmostExternal hT x)
    change Fin.cast (withComponentDomains_sewnArity T d)
      (U.affineParentExternalIndex hU p hp (T.leftmostExternal hT x)) = k at hIdx
    rwa [← hY] at hIdx
  have hD := TwoEdgeCorner.puncture_eq_of_heq_domains
    (withComponentDomains_sewnArity T d) (T.affineBodyPositiveDomain_heq hT p hp)
    (i := j.succ) (j := k.succ) (congrArg (fun i ↦ Fin.val i+1) hJ)
  have hRaw := U.affineParentExternalIndex_puncture hU p hp y
  have hSrc := U.affineContract_leftmostExternal_point hU p hp x
  change (U.affineParentDomain hU p hp).puncture j.succ =
    (A.gauge y.val.1).toFun (U.inputPoint y.val) at hRaw
  change (A.gauge y.val.1).toFun (U.inputPoint y.val) =
    (A.gauge v).toFun ((d v).puncture i.succ) at hSrc
  have hGoal : (A.gauge v).toFun ((d v).puncture i.succ) = D.puncture k.succ :=
    hSrc.symm.trans (hRaw.symm.trans hD)
  rw [T.affineNormalizedBodyParent_positive hT p hp]
  change N.toFun ((A.gauge v).toFun ((d v).puncture i.succ)) = (stableNormalizedDomain _ D).val.puncture k.succ
  rw [hGoal]
  exact stableNormalizer_puncture _ _ _

/-- The parent readback of the three fixed component anchors. -/
def affineNormalizedFrameIndex (v : Fin (T.edges+1)) : Fin 3 → Fin (T.sewnArity+1) :=
  ![0,(T.recoveryFlagIndex hT (T.firstFlag hT v)).succ,
    (T.recoveryFlagIndex hT (T.lastFlag hT v)).succ]

/-- The source indices of the three fixed component anchors. -/
def affineComponentFrameIndex (v : Fin (T.edges+1)) : Fin 3 → Fin (T.arity v+1) :=
  frameIndex (hT.1 v)

/-- The three fixed component marks map to the actual measured parent
anchors throughout the positive moving chart. -/
theorem affineNormalizedBodyGauge_frame (v : Fin (T.edges+1))
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) (i : Fin 3) :
    (T.affineNormalizedBodyGauge hT v p hp).toFun
      ((T.domain v).puncture (T.affineComponentFrameIndex hT v i)) =
    (T.affineNormalizedBodyParent hT p).val.puncture (T.affineNormalizedFrameIndex hT v i) := by
  let j := T.affineComponentFrameIndex hT v i
  have hJ : j = 0 ∨ j.val = 1 ∨ j = Fin.last (T.arity v) := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hAngle : (T.bodyDomains hT p.2 v).angle j = (T.domain v).angle j :=
    componentBodyChart_angle_anchor (T.domain v) (hT.1 v) _ j hJ
  have hMark : (T.bodyDomains hT p.2 v).puncture (T.affineComponentFrameIndex hT v i) =
      (T.domain v).puncture (T.affineComponentFrameIndex hT v i) := by
    unfold PolygonDomain.puncture
    change Complex.exp (((T.bodyDomains hT p.2 v).angle j : ℂ) * Complex.I) = _
    rw [hAngle]
  rw [← hMark]
  fin_cases i
  · exact T.affineNormalizedBodyGauge_output hT v p hp
  · exact T.affineNormalizedBodyGauge_input hT v (T.firstFlag hT v).2 p hp
  · have hL : frameIndex (hT.1 v) 2 = (T.lastFlag hT v).2.succ := (lastFlag_succ_eq T hT v).symm
    change (T.affineNormalizedBodyGauge hT v p hp).toFun
      ((T.bodyDomains hT p.2 v).puncture (frameIndex (hT.1 v) 2)) =
      (T.affineNormalizedBodyParent hT p).val.puncture (T.recoveryFlagIndex hT (T.lastFlag hT v)).succ
    rw [hL]
    exact T.affineNormalizedBodyGauge_input hT v (T.lastFlag hT v).2 p hp

end JainFirst.NativeInterface.V2.DomainTree
