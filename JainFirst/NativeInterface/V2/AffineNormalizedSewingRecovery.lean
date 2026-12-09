module

public import JainFirst.NativeInterface.V2.AffineNormalizedMarkCoordinates
public import JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.AffineNormalizedMarkCoordinates
import all JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
The marked parent determines the actual sewing coordinates when the
original component domains are fixed. The two inherited span measurements
read the edge dilation and the actual assembled width of its child.
-/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private def normalizedParentExternalCoordinate (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (x : T.ExternalInput) : ℝ :=
  finiteCoordinate (stableNormalizedDomain (T.sewnArity_stable hT) (T.affineParentDomain hT p hp)).val
    (T.affineParentExternalIndex hT p hp x)

private theorem normalizedParentExternalCoordinate_eq (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (x : T.ExternalInput) :
    normalizedParentExternalCoordinate T hT p hp x = triangleCayleyCoordinate normalizedTriangle 1 +
      T.normalizedParentScale hT p.1 * (T.absoluteFlagCoordinate hT p.1 x.val - T.firstFiniteCoordinate hT 0) := by
  unfold normalizedParentExternalCoordinate normalizedParentScale
  rw [stableNormalizedDomain_finiteCoordinate]
  obtain ⟨hFirst, hWidth⟩ := affineParentDomain_anchors T hT p hp
  rw [hFirst, hWidth, ← affineExternalCoordinate_eq T hT p hp]
  rfl

/-- The original finite marks themselves are read in the normalized parent
by the two-anchor scale and the displacement from the first input. -/
theorem finiteCoordinate_eq_normalizedParentMarks (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (v : Fin (T.edges + 1)) (i : Fin (T.arity v)) :
    finiteCoordinate (T.domain v) i = T.firstFiniteCoordinate hT v +
      (T.normalizedParentFlagCoordinate hT p hp ⟨v, i⟩ -
        T.normalizedParentFlagCoordinate hT p hp ⟨v, ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (hT.1 v)⟩⟩) /
          T.normalizedParentComponentScale hT p hp v := by
  rw [normalizedParentFlagCoordinate_eq, normalizedParentFlagCoordinate_eq, normalizedParentComponentScale_eq]
  have hS := normalizedParentScale_pos T hT p.1 (fun e ↦ (hp e).le)
  have hPath := affinePathScale_pos T hT p.1 hp v
  let S := T.normalizedParentScale hT p.1
  let P := T.affinePathCoefficients hT p.1 v
  let a := T.firstFiniteCoordinate hT v
  let x := finiteCoordinate (T.domain v) i
  let A := T.firstFiniteCoordinate hT 0
  let c := triangleCayleyCoordinate normalizedTriangle 1
  change x = a + ((c + S * (P.1 * x + P.2 - A)) - (c + S * (P.1 * a + P.2 - A))) / (S * P.1)
  have hDiff : (c + S * (P.1 * x + P.2 - A)) - (c + S * (P.1 * a + P.2 - A)) =
      (x - a) * (S * P.1) := by ring
  rw [hDiff, mul_div_cancel_right₀ _ (show S * P.1 ≠ 0 from (mul_pos hS hPath).ne')]
  ring

/-- Full assembled width read from the normalized parent's actual
leftmost and rightmost external marks of this component. -/
def normalizedParentFullWidth (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (v : Fin (T.edges + 1)) : ℝ :=
  (normalizedParentExternalCoordinate T hT p hp (T.rightmostExternal hT (T.lastFlag hT v)) -
    T.normalizedParentFlagCoordinate hT p hp (T.firstFlag hT v)) / T.normalizedParentComponentScale hT p hp v

theorem normalizedParentFullWidth_eq (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (v : Fin (T.edges + 1)) :
    T.normalizedParentFullWidth hT p hp v = T.assembledWidth hT p.1 v := by
  unfold normalizedParentFullWidth
  rw [normalizedParentExternalCoordinate_eq, rightmostExternal_absoluteCoordinate,
    lastFlagRightCoordinate, normalizedParentFlagCoordinate_eq, normalizedParentComponentScale_eq]
  have hS := normalizedParentScale_pos T hT p.1 (fun e ↦ (hp e).le)
  have hPath := affinePathScale_pos T hT p.1 hp v
  apply (div_eq_iff (mul_pos hS hPath).ne').2
  change triangleCayleyCoordinate normalizedTriangle 1 + T.normalizedParentScale hT p.1 *
      ((T.affinePathCoefficients hT p.1 v).1 * (T.firstFiniteCoordinate hT v + T.assembledWidth hT p.1 v) +
        (T.affinePathCoefficients hT p.1 v).2 - T.firstFiniteCoordinate hT 0) -
    (triangleCayleyCoordinate normalizedTriangle 1 + T.normalizedParentScale hT p.1 *
      ((T.affinePathCoefficients hT p.1 v).1 * T.firstFiniteCoordinate hT v +
        (T.affinePathCoefficients hT p.1 v).2 - T.firstFiniteCoordinate hT 0)) = _
  ring

/-- The sewing scale read directly from the normalized parent and the fixed
input gap of the original source edge. -/
def normalizedParentSewingScale (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (e : Fin T.edges) : ℝ :=
  let g := inputGap (T.domain (T.parent e)) (T.slot e)
  (T.normalizedParentComponentScale hT p hp e.succ / T.normalizedParentComponentScale hT p hp (T.parent e)) *
    (g + T.normalizedParentFullWidth hT p hp e.succ) / (2 * g)

theorem normalizedParentSewingScale_eq (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (e : Fin T.edges) :
    T.normalizedParentSewingScale hT p hp e = oneNodeScale (p.1 e) := by
  unfold normalizedParentSewingScale
  rw [← edgeDilation_eq_normalizedParentComponentScale_ratio T hT p hp e, normalizedParentFullWidth_eq]
  let g := inputGap (T.domain (T.parent e)) (T.slot e)
  let w := T.assembledWidth hT p.1 e.succ
  have hg : 0 < g := inputGap_pos _ _
  have hw : 0 < w := assembledWidth_pos T hT p.1 (fun f ↦ (hp f).le) e.succ
  change ((2 * oneNodeScale (p.1 e)) * g / (g + w)) * (g + w) / (2 * g) = _
  rw [div_mul_cancel₀ _ (add_pos hg hw).ne']
  field_simp [hg.ne']

/-- Equality of normalized parents recovers every positive sewing
coordinate for the same original domains and ordered flags. -/
theorem sewing_eq_of_normalizedAffineParents_eq (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p q : SewingParameters T.edges b) (hp : SewingPositive p) (hq : SewingPositive q)
    (hEq : stableNormalizedDomain (T.sewnArity_stable hT) (T.affineParentDomain hT p hp) =
      stableNormalizedDomain (T.sewnArity_stable hT) (T.affineParentDomain hT q hq)) :
    p.1 = q.1 := by
  have hIndex := affineParentExternalIndex_eq T hT p q hp hq
  have hCoord (x : T.ExternalInput) :
      normalizedParentExternalCoordinate T hT p hp x = normalizedParentExternalCoordinate T hT q hq x := by
    unfold normalizedParentExternalCoordinate
    rw [hIndex, hEq]
  have hFlag (x : T.InputFlag) :
      T.normalizedParentFlagCoordinate hT p hp x = T.normalizedParentFlagCoordinate hT q hq x :=
    hCoord (T.leftmostExternal hT x)
  have hScale (v : Fin (T.edges + 1)) :
      T.normalizedParentComponentScale hT p hp v = T.normalizedParentComponentScale hT q hq v := by
    unfold normalizedParentComponentScale
    rw [hFlag, hFlag]
  have hWidth (v : Fin (T.edges + 1)) :
      T.normalizedParentFullWidth hT p hp v = T.normalizedParentFullWidth hT q hq v := by
    unfold normalizedParentFullWidth
    rw [hCoord, hFlag, hScale]
  funext e
  have hSew : T.normalizedParentSewingScale hT p hp e = T.normalizedParentSewingScale hT q hq e := by
    unfold normalizedParentSewingScale
    rw [hScale, hScale, hWidth]
  rw [normalizedParentSewingScale_eq, normalizedParentSewingScale_eq] at hSew
  unfold oneNodeScale at hSew
  have hExp : Real.exp (-p.1 e) = Real.exp (-q.1 e) := by linarith
  exact neg_injective (Real.exp_injective hExp)

/-- The positive normalized family with fixed component bodies is
injective in all its sewing parameters. -/
theorem normalizedAffineParent_fixedBody_injective (T : DomainTree O) (hT : T.Valid) :
    Injective (fun p : {p : SewingParameters T.edges 0 // SewingPositive p} ↦
      stableNormalizedDomain (T.sewnArity_stable hT) (T.affineParentDomain hT p.val p.property)) := by
  intro p q h
  apply Subtype.ext
  exact Prod.ext (sewing_eq_of_normalizedAffineParents_eq T hT p.val q.val p.property q.property h)
    (Subsingleton.elim _ _)

end JainFirst.NativeInterface.V2.DomainTree
