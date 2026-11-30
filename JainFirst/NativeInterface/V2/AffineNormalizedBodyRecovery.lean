module

public import JainFirst.NativeInterface.V2.AffineNormalizedSewingRecovery
public import JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
public import JainFirst.NativeInterface.V2.AffineBodyMarkOrder
public import JainFirst.NativeInterface.V2.AffineBodyExtremalFlags
public import JainFirst.NativeInterface.V2.AffineBodyAnchors
import all JainFirst.NativeInterface.V2.AffineNormalizedSewingRecovery
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineBodyMarkOrder
import all JainFirst.NativeInterface.V2.AffineBodyExtremalFlags
import all JainFirst.NativeInterface.V2.AffineBodyAnchors
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.NormalizedRepresentativePatch
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
The normalized marked parent determines every moving body and every
positive sewing parameter in the same labelled affine tree chart.
-/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private theorem normalizedFiniteCoordinate_cast {n m : ℕ} (h : n = m)
    {d : Domain n} {e : Domain m} (he : HEq d e)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (i : Fin n) :
    finiteCoordinate (stableNormalizedDomain hn d).val i =
      finiteCoordinate (stableNormalizedDomain hm e).val (Fin.cast h i) := by
  cases h
  cases eq_of_heq he
  rfl

private theorem normalizedBodyExternalCoordinate_eq (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) (x : T.ExternalInput) :
    let d := T.bodyDomains hT p.2
    let U := T.withComponentDomains d
    let hU := withComponentDomains_valid hT d
    normalizedParentExternalCoordinate U hU p hp x =
      finiteCoordinate (T.affineNormalizedBodyParent hT p).val (T.affineBodyExternalIndex hT p hp x) := by
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  dsimp only
  rw [affineNormalizedBodyParent_positive T hT p hp]
  exact normalizedFiniteCoordinate_cast (withComponentDomains_sewnArity T d) (affineBodyPositiveDomain_heq T hT p hp)
    (U.sewnArity_stable hU) (T.sewnArity_stable hT) (U.affineParentExternalIndex hU p hp x)

private theorem bodyDomains_firstFiniteCoordinate (T : DomainTree O) (hT : T.Valid)
    (u : Fin T.bodyCount → ℝ) (v : Fin (T.edges + 1)) :
    let d := T.bodyDomains hT u
    (T.withComponentDomains d).firstFiniteCoordinate (withComponentDomains_valid hT d) v =
      T.firstFiniteCoordinate hT v :=
  bodyDomains_finiteCoordinate_anchor T hT u v ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (hT.1 v)⟩ (Or.inl rfl)

private theorem bodyDomains_inputWidth (T : DomainTree O) (hT : T.Valid)
    (u : Fin T.bodyCount → ℝ) (v : Fin (T.edges + 1)) :
    inputWidth (T.bodyDomains hT u v) ((by decide : 1 ≤ 2).trans (hT.1 v)) =
      inputWidth (T.domain v) ((by decide : 1 ≤ 2).trans (hT.1 v)) := by
  let h : 1 ≤ T.arity v := (by decide : 1 ≤ 2).trans (hT.1 v)
  let i : Fin (T.arity v) := ⟨0, h⟩
  let j : Fin (T.arity v) := ⟨T.arity v - 1, by omega⟩
  have hi : i.val = 0 := rfl
  have hj : j.val + 1 = T.arity v := by
    change T.arity v - 1 + 1 = T.arity v
    omega
  change finiteCoordinate (T.bodyDomains hT u v) j - finiteCoordinate (T.bodyDomains hT u v) i =
    finiteCoordinate (T.domain v) j - finiteCoordinate (T.domain v) i
  rw [bodyDomains_finiteCoordinate_anchor T hT u v j (Or.inr hj),
    bodyDomains_finiteCoordinate_anchor T hT u v i (Or.inl hi)]

private theorem bodyDomains_outputAngle (T : DomainTree O) (hT : T.Valid)
    (u : Fin T.bodyCount → ℝ) (v : Fin (T.edges + 1)) :
    (T.bodyDomains hT u v).angle 0 = (T.domain v).angle 0 :=
  componentBodyChart_angle_anchor (T.domain v) (hT.1 v) _ 0 (Or.inl rfl)

private theorem domain_eq_of_finiteCoordinates {n : ℕ} {d e : Domain n} (h0 : d.angle 0 = e.angle 0)
    (h : ∀ i, finiteCoordinate d i = finiteCoordinate e i) : d = e := by
  apply domain_eq_of_angles
  funext i
  refine Fin.cases h0 (fun j ↦ ?_) i
  have hj := strictMonoOn_boundaryCayleyCoordinate.injOn (angle_gap_mem d j) (angle_gap_mem e j) (h j)
  linarith

set_option maxHeartbeats 3000000 in
/-- The actual normalized parent is injective in both the positive sewing
coordinates and the moving component moduli. -/
theorem affineNormalizedBodyParent_injOn_positive (T : DomainTree O) (hT : T.Valid) :
    InjOn (T.affineNormalizedBodyParent hT) {p | SewingPositive p} := by
  intro p hp q hq hEq
  let d := T.bodyDomains hT p.2
  let e := T.bodyDomains hT q.2
  let U := T.withComponentDomains d
  let V := T.withComponentDomains e
  let hU := withComponentDomains_valid hT d
  let hV := withComponentDomains_valid hT e
  have hIndex := affineBodyExternalIndex_eq T hT p q hp hq
  have hExternal (x : T.ExternalInput) :
      normalizedParentExternalCoordinate U hU p hp x = normalizedParentExternalCoordinate V hV q hq x := by
    calc
      normalizedParentExternalCoordinate U hU p hp x =
          finiteCoordinate (T.affineNormalizedBodyParent hT p).val (T.affineBodyExternalIndex hT p hp x) :=
        normalizedBodyExternalCoordinate_eq T hT p hp x
      _ = finiteCoordinate (T.affineNormalizedBodyParent hT q).val (T.affineBodyExternalIndex hT q hq x) := by
        rw [hEq, hIndex]
      _ = normalizedParentExternalCoordinate V hV q hq x := (normalizedBodyExternalCoordinate_eq T hT q hq x).symm
  have hFlag (x : T.InputFlag) :
      U.normalizedParentFlagCoordinate hU p hp x = V.normalizedParentFlagCoordinate hV q hq x := by
    change normalizedParentExternalCoordinate U hU p hp (U.leftmostExternal hU x) =
      normalizedParentExternalCoordinate V hV q hq (V.leftmostExternal hV x)
    have hu : U.leftmostExternal hU x = T.leftmostExternal hT x :=
      Subtype.ext (leftmostExternal_withComponentDomains T hT d x)
    have hv : V.leftmostExternal hV x = T.leftmostExternal hT x :=
      Subtype.ext (leftmostExternal_withComponentDomains T hT e x)
    rw [hu, hv]
    exact hExternal _
  have hRight (x : T.InputFlag) :
      normalizedParentExternalCoordinate U hU p hp (U.rightmostExternal hU x) =
        normalizedParentExternalCoordinate V hV q hq (V.rightmostExternal hV x) := by
    have hu : U.rightmostExternal hU x = T.rightmostExternal hT x :=
      Subtype.ext (rightmostExternal_withComponentDomains T hT d x)
    have hv : V.rightmostExternal hV x = T.rightmostExternal hT x :=
      Subtype.ext (rightmostExternal_withComponentDomains T hT e x)
    rw [hu, hv]
    exact hExternal _
  have hScale (v : Fin (T.edges + 1)) :
      U.normalizedParentComponentScale hU p hp v = V.normalizedParentComponentScale hV q hq v := by
    let L := T.firstFlag hT v
    let R := T.lastFlag hT v
    let h : 1 ≤ T.arity v := (by decide : 1 ≤ 2).trans (hT.1 v)
    change (U.normalizedParentFlagCoordinate hU p hp R - U.normalizedParentFlagCoordinate hU p hp L) /
        inputWidth (d v) h =
      (V.normalizedParentFlagCoordinate hV q hq R - V.normalizedParentFlagCoordinate hV q hq L) /
        inputWidth (e v) h
    have hWidth : inputWidth (d v) h = inputWidth (e v) h :=
      (bodyDomains_inputWidth T hT p.2 v).trans (bodyDomains_inputWidth T hT q.2 v).symm
    rw [hFlag R, hFlag L, hWidth]
  have hFull (v : Fin (T.edges + 1)) :
      U.normalizedParentFullWidth hU p hp v = V.normalizedParentFullWidth hV q hq v := by
    let L := T.firstFlag hT v
    let R := T.lastFlag hT v
    change (normalizedParentExternalCoordinate U hU p hp (U.rightmostExternal hU R) -
        U.normalizedParentFlagCoordinate hU p hp L) / U.normalizedParentComponentScale hU p hp v =
      (normalizedParentExternalCoordinate V hV q hq (V.rightmostExternal hV R) -
        V.normalizedParentFlagCoordinate hV q hq L) / V.normalizedParentComponentScale hV q hq v
    rw [hRight R, hFlag L, hScale v]
  have hDomains (v : Fin (T.edges + 1)) : d v = e v := by
    apply domain_eq_of_finiteCoordinates
    · exact (bodyDomains_outputAngle T hT p.2 v).trans (bodyDomains_outputAngle T hT q.2 v).symm
    · intro i
      let x : T.InputFlag := ⟨v, i⟩
      let L := T.firstFlag hT v
      have hFirst : U.firstFiniteCoordinate hU v = V.firstFiniteCoordinate hV v :=
        (bodyDomains_firstFiniteCoordinate T hT p.2 v).trans (bodyDomains_firstFiniteCoordinate T hT q.2 v).symm
      have hP := finiteCoordinate_eq_normalizedParentMarks U hU p hp v i
      have hQ := finiteCoordinate_eq_normalizedParentMarks V hV q hq v i
      change finiteCoordinate (d v) i = U.firstFiniteCoordinate hU v +
        (U.normalizedParentFlagCoordinate hU p hp x - U.normalizedParentFlagCoordinate hU p hp L) /
          U.normalizedParentComponentScale hU p hp v at hP
      change finiteCoordinate (e v) i = V.firstFiniteCoordinate hV v +
        (V.normalizedParentFlagCoordinate hV q hq x - V.normalizedParentFlagCoordinate hV q hq L) /
          V.normalizedParentComponentScale hV q hq v at hQ
      rw [hFirst, hFlag x, hFlag L, hScale v] at hP
      exact hP.trans hQ.symm
  have hBody : p.2 = q.2 := T.bodyDomains_injective hT (funext hDomains)
  refine Prod.ext (funext fun a ↦ ?_) hBody
  let v := T.parent a
  let g₁ := inputGap (d v) (T.slot a)
  let g₂ := inputGap (e v) (T.slot a)
  have hG : g₁ = g₂ := congrArg (fun D ↦ inputGap D (T.slot a)) (hDomains v)
  have hS : U.normalizedParentSewingScale hU p hp a = V.normalizedParentSewingScale hV q hq a := by
    change (U.normalizedParentComponentScale hU p hp a.succ / U.normalizedParentComponentScale hU p hp v) *
        (g₁ + U.normalizedParentFullWidth hU p hp a.succ) / (2 * g₁) =
      (V.normalizedParentComponentScale hV q hq a.succ / V.normalizedParentComponentScale hV q hq v) *
        (g₂ + V.normalizedParentFullWidth hV q hq a.succ) / (2 * g₂)
    rw [hScale a.succ, hScale v, hFull a.succ, hG]
  rw [normalizedParentSewingScale_eq, normalizedParentSewingScale_eq] at hS
  unfold oneNodeScale at hS
  have hExp : Real.exp (-p.1 a) = Real.exp (-q.1 a) := by linarith
  exact neg_injective (Real.exp_injective hExp)

end JainFirst.NativeInterface.V2.DomainTree
