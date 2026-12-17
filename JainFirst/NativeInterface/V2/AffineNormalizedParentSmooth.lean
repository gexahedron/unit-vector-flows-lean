module

public import JainFirst.NativeInterface.V2.AffineNormalizedBodyRecovery
public import JainFirst.NativeInterface.V2.AffineMovingEdgeData
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyRecovery
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedMarkCoordinates
import all JainFirst.NativeInterface.V2.AffineParentFrame
import all JainFirst.NativeInterface.V2.AffineMovingEdgeData
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.AffineBodyMarkOrder
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineRawSplice
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.StableNormalizationSmooth
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
The actual positive normalized parents have jointly smooth marked angles.
Their finite coordinates use a fixed original-flag index and admit the
same smooth formulas in the adjoining signed regions of positive widths.
-/

open Function Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private def widthAtBody (T : DomainTree O) (hT : T.Valid)
    (v : Fin (T.edges + 1)) (p : SewingParameters T.edges T.bodyCount) : ℝ :=
  T.movingAssembledWidth hT (fun q ↦ T.bodyDomains hT q.2) Prod.fst v p

private def externalFlagAtIndex (T : DomainTree O) (hT : T.Valid) (i : Fin T.sewnArity) : T.ExternalInput :=
  (T.affineBodyExternalIndex hT (T.unitSewingParameter T.bodyCount) (T.unitSewingParameter_positive T.bodyCount)).symm i

/-- The normalized finite marker, evaluated by a signed formula using the fixed
original external flag order. -/
def affineNormalizedBodyFiniteCoordinate (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (i : Fin T.sewnArity) : ℝ :=
  triangleCayleyCoordinate normalizedTriangle 1 +
    ((triangleCayleyCoordinate normalizedTriangle 2 - triangleCayleyCoordinate normalizedTriangle 1) /
      widthAtBody T hT 0 p) *
      (affineBodyExternalCoordinate T hT p (externalFlagAtIndex T hT i) - T.firstFiniteCoordinate hT 0)

/-- The signed formula evaluates exactly to the actual positive marked coordinate. -/
theorem affineNormalizedBodyFiniteCoordinate_eq (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) (i : Fin T.sewnArity) :
    T.affineNormalizedBodyFiniteCoordinate hT p i =
      finiteCoordinate (T.affineNormalizedBodyParent hT p).val i := by
  let x := externalFlagAtIndex T hT i
  have hx : T.affineBodyExternalIndex hT p hp x = i := by
    rw [affineBodyExternalIndex_eq T hT p (T.unitSewingParameter T.bodyCount) hp
      (T.unitSewingParameter_positive T.bodyCount)]
    exact (T.affineBodyExternalIndex hT (T.unitSewingParameter T.bodyCount)
      (T.unitSewingParameter_positive T.bodyCount)).apply_symm_apply i
  have hMark := affineBodyExternalCoordinate_eq T hT p hp x
  rw [hx] at hMark
  obtain ⟨hFirst, hWidth⟩ := affineBodyPositiveDomain_anchors T hT p hp
  have hF : finiteCoordinate (T.affineBodyPositiveDomain hT p hp)
      ⟨0, (by decide : 1 ≤ 2).trans (T.sewnArity_stable hT)⟩ = T.firstFiniteCoordinate hT 0 :=
    hFirst.trans (bodyDomains_firstFiniteCoordinate T hT p.2 0)
  rw [affineNormalizedBodyParent_positive T hT p hp, stableNormalizedDomain_finiteCoordinate, hF, hWidth, ← hMark]
  rfl

private theorem contDiffAt_affineBodyExternalCoordinate (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hw : ∀ v, 0 < widthAtBody T hT v p)
    (x : T.ExternalInput) :
    ContDiffAt ℝ ∞ (fun q ↦ affineBodyExternalCoordinate T hT q x) p := by
  let d (q : SewingParameters T.edges T.bodyCount) := T.bodyDomains hT q.2
  have H := contDiffAt_movingPathCoefficients T hT d Prod.fst p
    (affineBody_angleFamily_smooth T hT) (sewingCoordinate_smooth T T.bodyCount) hw x.val.1
  have hc : ContDiffAt ℝ ∞ (fun q : SewingParameters T.edges T.bodyCount ↦ finiteCoordinate (d q x.val.1) x.val.2) p :=
    contDiffAt_finiteCoordinate (d := fun q ↦ d q x.val.1)
      ((affineBody_angleFamily_smooth T hT x.val.1).contDiffAt) x.val.2
  exact (H.fst.mul hc).add H.snd

private theorem contDiffAt_affineNormalizedBodyFiniteCoordinate (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hw : ∀ v, 0 < widthAtBody T hT v p) (i : Fin T.sewnArity) :
    ContDiffAt ℝ ∞ (fun q ↦ T.affineNormalizedBodyFiniteCoordinate hT q i) p := by
  let d (q : SewingParameters T.edges T.bodyCount) := T.bodyDomains hT q.2
  have hWidth : ContDiffAt ℝ ∞ (widthAtBody T hT 0) p :=
    contDiffAt_movingAssembledWidth T hT d Prod.fst p
      (affineBody_angleFamily_smooth T hT) (sewingCoordinate_smooth T T.bodyCount) hw 0
  have hMarker := contDiffAt_affineBodyExternalCoordinate T hT p hw (externalFlagAtIndex T hT i)
  unfold affineNormalizedBodyFiniteCoordinate
  exact contDiffAt_const.add ((contDiffAt_const.fun_div hWidth (hw 0).ne').mul
    (hMarker.sub contDiffAt_const))

/-- All normalized marked angles are jointly smooth on the actual
positive sewing and body parameter space. -/
theorem affineNormalizedBodyParent_angle_contDiffOn_positive (T : DomainTree O) (hT : T.Valid) :
    ContDiffOn ℝ ∞ (fun p ↦ (T.affineNormalizedBodyParent hT p).val.angle) {p | SewingPositive p} := by
  apply contDiffOn_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact (contDiffOn_const (c := (0 : ℝ))).congr fun p _ ↦ (T.affineNormalizedBodyParent hT p).property.1
  · have hFin : ContDiffOn ℝ ∞ (fun p ↦ T.affineNormalizedBodyFiniteCoordinate hT p j) {p | SewingPositive p} := by
      intro p hp
      have hw (v : Fin (T.edges + 1)) : 0 < widthAtBody T hT v p :=
        movingAssembledWidth_pos T hT (fun q : SewingParameters T.edges T.bodyCount ↦ T.bodyDomains hT q.2)
          Prod.fst v p (fun e ↦ (hp e).le)
      exact (contDiffAt_affineNormalizedBodyFiniteCoordinate T hT p hw j).contDiffWithinAt
    refine (contDiff_boundaryCayleyAngle.comp_contDiffOn hFin).congr fun p hp ↦ ?_
    let D := T.affineNormalizedBodyParent hT p
    have hAngle : D.val.angle j.succ ∈ Ioo 0 (2 * Real.pi) := by
      refine ⟨?_, D.val.angle_lt _⟩
      simpa only [D.property.1] using D.val.ordered (Fin.succ_pos j)
    change D.val.angle j.succ = boundaryCayleyAngle (T.affineNormalizedBodyFiniteCoordinate hT p j)
    rw [affineNormalizedBodyFiniteCoordinate_eq T hT p hp, finiteCoordinate, D.property.1, sub_zero,
      boundaryCayleyAngle_coordinate hAngle]

end JainFirst.NativeInterface.V2.DomainTree
