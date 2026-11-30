module

public import JainFirst.NativeInterface.V2.AffineRecoveryBodies
public import JainFirst.NativeInterface.V2.AffineNormalizedBodyRecovery
import all JainFirst.NativeInterface.V2.AffineRecoveryBodies
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyRecovery
import all JainFirst.NativeInterface.V2.AffineNormalizedSewingRecovery
import all JainFirst.NativeInterface.V2.AffineNormalizedMarkCoordinates
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineBodyMarkOrder
import all JainFirst.NativeInterface.V2.AffineBodyCoordinates
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineBodyExtremalFlags
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
The shared recovery formulas give the actual left inverse on the whole
positive moving-body chart.
-/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private theorem affineBodyExternalIndex_eq_recoveryExternalIndex (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    T.affineBodyExternalIndex hT p hp = T.recoveryExternalIndex hT := by
  let q : SewingParameters T.edges T.bodyCount := (fun _ ↦ 1, T.bodyCenter hT)
  have hq : SewingPositive q := fun _ ↦ one_pos
  rw [affineBodyExternalIndex_eq T hT p q hp hq]
  let F (d : ∀ v, Domain (T.arity v)) : T.ExternalInput ≃ Fin T.sewnArity :=
    ((T.withComponentDomains d).affineParentExternalIndex (withComponentDomains_valid hT d) q hq).trans
      (finCongr (withComponentDomains_sewnArity T d))
  change F (T.bodyDomains hT (T.bodyCenter hT)) = T.recoveryExternalIndex hT
  rw [bodyDomains_center]
  cases T
  rfl

set_option maxHeartbeats 2800000 in
/-- The shared readback returns the actual positive sewing scales and
moving body coordinates. -/
theorem affineNormalizedBodyParent_recover_scales_bodies (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    let D := (T.affineNormalizedBodyParent hT p).val
    (∀ e, T.recoverySewingScale hT D e = oneNodeScale (p.1 e)) ∧
      T.recoveryBodyCoordinates hT D = p.2 := by
  let D := (T.affineNormalizedBodyParent hT p).val
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  have hIndex := affineBodyExternalIndex_eq_recoveryExternalIndex T hT p hp
  have hExternal (x : T.ExternalInput) :
      T.recoveryExternalCoordinate hT D x = normalizedParentExternalCoordinate U hU p hp x := by
    unfold recoveryExternalCoordinate
    rw [← hIndex]
    exact (normalizedBodyExternalCoordinate_eq T hT p hp x).symm
  have hFlag (x : T.InputFlag) :
      T.recoveryFlagCoordinate hT D x = U.normalizedParentFlagCoordinate hU p hp x := by
    have hL : U.leftmostExternal hU x = T.leftmostExternal hT x :=
      Subtype.ext (leftmostExternal_withComponentDomains T hT d x)
    change T.recoveryExternalCoordinate hT D (T.leftmostExternal hT x) =
      normalizedParentExternalCoordinate U hU p hp (U.leftmostExternal hU x)
    rw [hL]
    exact hExternal _
  have hScale (v : Fin (T.edges + 1)) :
      T.recoveryComponentScale hT D v = U.normalizedParentComponentScale hU p hp v := by
    let L := T.firstFlag hT v
    let R := T.lastFlag hT v
    let h : 1 ≤ T.arity v := (by decide : 1 ≤ 2).trans (hT.1 v)
    change (T.recoveryFlagCoordinate hT D R - T.recoveryFlagCoordinate hT D L) / inputWidth (T.domain v) h =
      (U.normalizedParentFlagCoordinate hU p hp R - U.normalizedParentFlagCoordinate hU p hp L) / inputWidth (d v) h
    rw [hFlag R, hFlag L, show inputWidth (d v) h = inputWidth (T.domain v) h from bodyDomains_inputWidth T hT p.2 v]
  have hLocal (v : Fin (T.edges + 1)) (i : Fin (T.arity v)) :
      T.recoveryLocalCoordinate hT D v i = finiteCoordinate (d v) i := by
    let x : T.InputFlag := ⟨v, i⟩
    let L := T.firstFlag hT v
    have hFirst : U.firstFiniteCoordinate hU v = T.firstFiniteCoordinate hT v :=
      bodyDomains_firstFiniteCoordinate T hT p.2 v
    change T.firstFiniteCoordinate hT v +
      (T.recoveryFlagCoordinate hT D x - T.recoveryFlagCoordinate hT D L) / T.recoveryComponentScale hT D v =
        finiteCoordinate (d v) i
    rw [hFlag x, hFlag L, hScale v, ← hFirst]
    exact (finiteCoordinate_eq_normalizedParentMarks U hU p hp v i).symm
  have hDomains (v : Fin (T.edges + 1)) : T.recoveryBodyDomains hT D v = d v := by
    apply domain_eq_of_finiteCoordinates
    · exact (bodyDomains_outputAngle T hT p.2 v).symm
    · intro i
      rw [recoveryBody_finiteCoordinate]
      exact hLocal v i
  have hWidth (v : Fin (T.edges + 1)) :
      T.recoveryFullWidth hT D v = U.normalizedParentFullWidth hU p hp v := by
    let L := T.firstFlag hT v
    let R := T.lastFlag hT v
    have hR : U.rightmostExternal hU R = T.rightmostExternal hT R :=
      Subtype.ext (rightmostExternal_withComponentDomains T hT d R)
    change (T.recoveryExternalCoordinate hT D (T.rightmostExternal hT R) -
        T.recoveryFlagCoordinate hT D L) / T.recoveryComponentScale hT D v =
      (normalizedParentExternalCoordinate U hU p hp (U.rightmostExternal hU R) -
        U.normalizedParentFlagCoordinate hU p hp L) / U.normalizedParentComponentScale hU p hp v
    rw [hR, hExternal, hFlag L, hScale v]
  refine ⟨?_, ?_⟩
  · intro a
    let v := T.parent a
    let g := inputGap (d v) (T.slot a)
    have hG : T.recoveryEdgeGap hT D a = g := (recoveryBody_gap T hT D a).symm.trans
      (congrArg (fun E ↦ inputGap E (T.slot a)) (hDomains v))
    change (T.recoveryComponentScale hT D a.succ / T.recoveryComponentScale hT D v) *
      (T.recoveryEdgeGap hT D a + T.recoveryFullWidth hT D a.succ) / (2 * T.recoveryEdgeGap hT D a) =
        oneNodeScale (p.1 a)
    rw [hScale a.succ, hScale v, hG, hWidth a.succ]
    exact normalizedParentSewingScale_eq U hU p hp a
  · change T.bodyCoordinates hT (T.recoveryBodyDomains hT D) = p.2
    rw [show T.recoveryBodyDomains hT D = d from funext hDomains]
    exact bodyCoordinates_bodyDomains T hT p.2

/-- The shared logarithmic inverse returns both actual parameter blocks. -/
theorem affineNormalizedBodyParent_recover_coordinates (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    let D := (T.affineNormalizedBodyParent hT p).val
    ((fun e ↦ -Real.log (1 - 4 * T.recoverySewingScale hT D e)), T.recoveryBodyCoordinates hT D) = p := by
  obtain ⟨hScale, hBody⟩ := affineNormalizedBodyParent_recover_scales_bodies T hT p hp
  refine Prod.ext (funext fun e ↦ ?_) hBody
  change -Real.log (1 - 4 * T.recoverySewingScale hT (T.affineNormalizedBodyParent hT p).val e) = p.1 e
  rw [hScale e, oneNodeScale]
  rw [show 1 - 4 * ((1 - Real.exp (-p.1 e)) / 4) = Real.exp (-p.1 e) by ring, Real.log_exp, neg_neg]

end JainFirst.NativeInterface.V2.DomainTree
