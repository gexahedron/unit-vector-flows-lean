module

public import JainFirst.NativeInterface.V2.AffineParentFrame
public import JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
public import JainFirst.NativeInterface.V2.AffineMovingWidths
public import JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineParentFrame
import all JainFirst.NativeInterface.V2.AffineTreeExtremalFlags
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
Each original finite flag appears at the leftmost external mark in its
branch. Two such marks from the original first and final inputs read off
the component dilation in the normalized parent.
-/

open Complex Set

public noncomputable section

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

/-- Three-anchor normalization has the expected real affine formula at
every finite marked input. -/
theorem stableNormalizedDomain_finiteCoordinate {n : ℕ} (hn : 2 ≤ n) (d : Domain n) (i : Fin n) :
    finiteCoordinate (stableNormalizedDomain hn d).val i =
      triangleCayleyCoordinate normalizedTriangle 1 +
        ((triangleCayleyCoordinate normalizedTriangle 2 - triangleCayleyCoordinate normalizedTriangle 1) /
          inputWidth d (by omega : 1 ≤ n)) *
          (finiteCoordinate d i - finiteCoordinate d ⟨0, by omega⟩) := by
  let B := frameTriangle hn d
  let k := triangleGaugeScale B normalizedTriangle
  have hk : k = (triangleCayleyCoordinate normalizedTriangle 2 - triangleCayleyCoordinate normalizedTriangle 1) /
      inputWidth d (by omega : 1 ≤ n) := by
    dsimp only [k, B, triangleGaugeScale]
    rw [frameFirstCoordinate, frameLastCoordinate]
    rfl
  let E := stableNormalizedDomain hn d
  change boundaryCayleyCoordinate (E.val.angle i.succ - E.val.angle 0) = _
  rw [E.property.1, sub_zero]
  change boundaryCayleyCoordinate (normalizedAngle hn d i.succ) = _
  rw [normalizedAngle, ite_eq_right i.succ_ne_zero, boundaryCayleyCoordinate_angle]
  change k * finiteCoordinate d i + triangleGaugeShift B normalizedTriangle = _
  rw [triangleGaugeShift, show triangleGaugeScale B normalizedTriangle = k from rfl,
    show triangleCayleyCoordinate B 1 = finiteCoordinate d ⟨0, by omega⟩ from frameFirstCoordinate hn d, ← hk]
  ring

namespace DomainTree

variable {O : Type}

/-- Positive scale taking the raw root output frame to the normalized frame. -/
def normalizedParentScale (T : DomainTree O) (hT : T.Valid) (q : Fin T.edges → ℝ) : ℝ :=
  (triangleCayleyCoordinate normalizedTriangle 2 - triangleCayleyCoordinate normalizedTriangle 1) /
    T.assembledWidth hT q 0

theorem normalizedParentScale_pos (T : DomainTree O) (hT : T.Valid) (q : Fin T.edges → ℝ)
    (hq : ∀ e, 0 ≤ q e) :
    0 < T.normalizedParentScale hT q :=
  div_pos (sub_pos.mpr (triangleCayleyCoordinate_lt normalizedTriangle)) (assembledWidth_pos T hT q hq 0)

/-- In the normalized parent, the original flag is read at the first
external mark descended from that flag. -/
def normalizedParentFlagCoordinate (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (x : T.InputFlag) : ℝ :=
  let D := (stableNormalizedDomain (T.sewnArity_stable hT) (T.affineParentDomain hT p hp)).val
  finiteCoordinate D (T.affineParentExternalIndex hT p hp (T.leftmostExternal hT x))

theorem normalizedParentFlagCoordinate_eq (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (x : T.InputFlag) :
    T.normalizedParentFlagCoordinate hT p hp x = triangleCayleyCoordinate normalizedTriangle 1 +
      T.normalizedParentScale hT p.1 * (T.absoluteFlagCoordinate hT p.1 x - T.firstFiniteCoordinate hT 0) := by
  unfold normalizedParentFlagCoordinate
  rw [stableNormalizedDomain_finiteCoordinate]
  obtain ⟨hFirst, hWidth⟩ := affineParentDomain_anchors T hT p hp
  rw [hFirst, hWidth, ← affineExternalCoordinate_eq T hT p hp]
  change _ + T.normalizedParentScale hT p.1 *
    (T.absoluteFlagCoordinate hT p.1 (T.leftmostExternal hT x).val - T.firstFiniteCoordinate hT 0) = _
  rw [leftmostExternal_absoluteCoordinate]

/-- Dilation in the normalized parent measured by the two original
extremal input flags of this component. -/
def normalizedParentComponentScale (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (v : Fin (T.edges + 1)) : ℝ :=
  (T.normalizedParentFlagCoordinate hT p hp (T.lastFlag hT v) -
    T.normalizedParentFlagCoordinate hT p hp (T.firstFlag hT v)) /
      inputWidth (T.domain v) ((by decide : 1 ≤ 2).trans (hT.1 v))

theorem normalizedParentComponentScale_eq (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (v : Fin (T.edges + 1)) :
    T.normalizedParentComponentScale hT p hp v =
      T.normalizedParentScale hT p.1 * (T.affinePathCoefficients hT p.1 v).1 := by
  let w := inputWidth (T.domain v) ((by decide : 1 ≤ 2).trans (hT.1 v))
  have hW : 0 < w := inputWidth_pos_of_stable (T.domain v) (hT.1 v) _
  unfold normalizedParentComponentScale
  rw [normalizedParentFlagCoordinate_eq, normalizedParentFlagCoordinate_eq]
  change _ / w = _
  apply (div_eq_iff hW.ne').2
  change triangleCayleyCoordinate normalizedTriangle 1 + T.normalizedParentScale hT p.1 *
      ((T.affinePathCoefficients hT p.1 v).1 * finiteCoordinate (T.domain v) (T.lastFlag hT v).2 +
        (T.affinePathCoefficients hT p.1 v).2 - T.firstFiniteCoordinate hT 0) -
    (triangleCayleyCoordinate normalizedTriangle 1 + T.normalizedParentScale hT p.1 *
      ((T.affinePathCoefficients hT p.1 v).1 * finiteCoordinate (T.domain v) (T.firstFlag hT v).2 +
        (T.affinePathCoefficients hT p.1 v).2 - T.firstFiniteCoordinate hT 0)) =
      T.normalizedParentScale hT p.1 * (T.affinePathCoefficients hT p.1 v).1 *
        (finiteCoordinate (T.domain v) (T.lastFlag hT v).2 - finiteCoordinate (T.domain v) (T.firstFlag hT v).2)
  ring

/-- The actual edge dilation is recovered from a ratio of normalized parent
spans. The common root normalization cancels. -/
theorem edgeDilation_eq_normalizedParentComponentScale_ratio (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (e : Fin T.edges) :
    T.edgeDilation hT p.1 e =
      T.normalizedParentComponentScale hT p hp e.succ /
        T.normalizedParentComponentScale hT p hp (T.parent e) := by
  rw [normalizedParentComponentScale_eq, normalizedParentComponentScale_eq, affinePathCoefficients_succ]
  have hN := normalizedParentScale_pos T hT p.1 (fun f ↦ (hp f).le)
  have hP := affinePathScale_pos T hT p.1 hp (T.parent e)
  exact (eq_div_iff (mul_pos hN hP).ne').2 (by dsimp only; ring)

end DomainTree
end JainFirst.NativeInterface.V2
