module

public import JainFirst.Pairwise.TrineHeightCriticalDiscClasses
public import JainFirst.Pairwise.TrineHeightCriticalClassSource
public import JainFirst.Pairwise.TrineKleinHilbertHeightStationary
import all JainFirst.Floer.ScaledStripData

/-!
# Classified physical discs on the selected first-height datum

The original Hilbert family fixes both complete boundary structures.
Consequently every actual critical first disc has an original class in
the finite round list. The same physical witness retains punctured
uniform convergence of the original compactified strip maps, including
both full ends. The marked node and the neck require their separate
image estimate.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct StripCompactness
open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Equality of the physical time-boundary endomorphisms identifies the
entire frozen smooth structure used by the extracted disc equation. -/
theorem trineHeightBoundaryFreeze_eq_round (D : StripData trineProductForm)
    (hBoundary : ∀ side : Bool, ∀ p : TrineProduct,
      D.complexStructure.tangentEndomorphism ((if side then 1 else 0), p) =
        triangleProductStructure.toEndomorphism p) (side : Bool) :
    D.complexStructure.freezeSmooth (if side then 1 else 0) = triangleProductStructure := by
  apply SmoothAlmostComplexStructure.ext_almostComplexStructureAt
  intro p
  ext v
  change (D.complexStructure.freezeSmooth (if side then 1 else 0)).almostComplexStructureAt p v =
    triangleProductStructure.almostComplexStructureAt p v
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  change (D.complexStructure.freezeSmooth (if side then 1 else 0)).toEndomorphism p v =
    triangleProductStructure.toEndomorphism p v
  rw [D.freezeSmooth_endomorphism, hBoundary]

/-- The actual selected Hilbert family has the prescribed round frozen
disc structures at both physical boundaries, for every parameter. -/
theorem TrineKleinHilbertHeightFamily.freezeBoundary_round
    {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters) (side : Bool) :
    (F.data a).complexStructure.freezeSmooth (if side then 1 else 0) =
      triangleProductStructure :=
  trineHeightBoundaryFreeze_eq_round (F.data a) (F.roundBoundary a) side

/-- On a datum with the prescribed boundary structures, the same actual
critical first disc has one of the original finite round classes. -/
theorem trineHeight_physicalCriticalDisc_class
    {D : StripData trineProductForm}
    (hBoundary : ∀ side : Bool, ∀ p : TrineProduct,
      D.complexStructure.tangentEndomorphism ((if side then 1 else 0), p) =
        triangleProductStructure.toEndomorphism p)
    (upper : Bool)
    (d : HolomorphicDisc triangleModel (if upper then globalEquators else globalTrine)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hArea : d.val.area trineProductForm = 2 * Real.pi) :
    ∃ i : TrineNativeMinimalDiscIndex upper,
      d.val.relClass = trineNativeMinimalDiscClass upper i := by
  let d₀ : HolomorphicDisc triangleModel (if upper then globalEquators else globalTrine)
      triangleProductStructure :=
    ⟨d.val, (trineHeightBoundaryFreeze_eq_round D hBoundary upper) ▸ d.property⟩
  exact trineNativeRoundDisc_class_of_area upper d₀ hArea

/-- The source, physical rescaling, actual minimal disc, original integral
class and punctured whole-square convergence all belong to one witness.
The theorem constructs them from the critical selected profile. -/
theorem TrineHeightCriticalBoundaryProfile.exists_classifiedPhysicalFirstDisc
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    {input output : HamiltonianChord (F.data a) globalTrine globalEquators}
    {u : ℕ → Strip (F.data a) input output} (P : TrineHeightCriticalBoundaryProfile u) :
    ∃ (upper : Bool)
      (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
        upper P.point (2 * Real.pi)),
      P.point.im = (if upper then 1 else 0) ∧
      ∃ (d : HolomorphicDisc triangleModel (if upper then globalEquators else globalTrine)
          ((F.data a).complexStructure.freezeSmooth (if upper then 1 else 0)))
        (i : TrineNativeMinimalDiscIndex upper),
        w.component = Sum.inr d ∧ d.val.Nonconstant ∧
        d.val.area trineProductForm = 2 * Real.pi ∧
        trineNativeBoundaryMaslov upper d.val.relClass = 2 ∧
        d.val.relClass = trineNativeMinimalDiscClass upper i ∧
        (∀ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop,
          ∀ z : ChordInterval × ChordInterval,
            ρ ≤ dist z (stripParameter P.point.re, chordParameter P.point.im) →
              dist ((P.shiftedSource (w.sub n)).map z) (P.principalStrip.map z) < η) := by
  obtain ⟨upper, w, hPoint, d, hDisc, hNonconstant, hArea, hMaslov⟩ :=
    P.exists_physicalFirstDisc_maslovTwo
  obtain ⟨i, hClass⟩ := trineHeight_physicalCriticalDisc_class (F.roundBoundary a) upper d hArea
  exact ⟨upper, w, hPoint, d, i, hDisc, hNonconstant, hArea, hMaslov, hClass,
    P.physicalFirstBubble_compact_body ε (F.height a) hε hπ w⟩

end JainFirst.Pairwise.TrineAmbient
