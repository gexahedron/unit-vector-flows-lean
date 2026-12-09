module

public import JainFirst.Unconditional.DiscFaceBuildings.Main
public import JainFirst.Pairwise.TrineHeightCriticalDiscSelection
import all JainFirst.Unconditional.DiscFaceBuildings.Face
import all JainFirst.Floer.GeometricCounts

/-!
# The literal physical disc as a native minimal-disc face

The supplied physical disc is transported only across the proved equality of
its frozen target structure with the original round label structure. Its map,
area, original labelled integral class and mark one remain fixed. The native
face and its normalized representative are constructed from that literal disc;
no quotient representative is selected with `Quotient.out`.

This supports construction of a chosen canonical limit. It does not identify
an arbitrary supplied full-building limit with the face building.
-/

@[expose] public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeTrineCriticalNativeLimit

open JainFirst.Floer JainFirst.NativeInterface.V2
  JainFirst.Unconditional.DiscFaceBuildings
  JainFirst.Unconditional.NativeRetainedUnaryGeometry
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Lₜ" => stripLabels globalTrine globalEquators
local notation "Jₜ" => Trine.boundaryStructure
local notation "μₜ" => Trine.boundaryMaslov

private abbrev NativeFibreDatum :=
  Σ l : Bool, Σ p : Lₜ l, MaslovTwoEvaluationFiber (Jₜ l) (μₜ l) p

/-- Transporting a normalized representative across an equality of its entire
label/evaluation/fibre datum preserves the literal map, area and labelled class. -/
private theorem normalizedRep_transport_reads {s t : NativeFibreDatum} (h : s = t)
    (v : NormalizedRep s.2.2) :
    ∃ v' : NormalizedRep t.2.2,
      v'.val.map.val.toFun = v.val.map.val.toFun ∧
      v'.val.map.val.area trineProductForm = v.val.map.val.area trineProductForm ∧
      PolygonClass.disc (X := TopCat.of TrineProduct) Lₜ t.1 v'.val.map.val.relClass =
        PolygonClass.disc (X := TopCat.of TrineProduct) Lₜ s.1 v.val.map.val.relClass := by
  subst h
  exact ⟨v, rfl, rfl, rfl⟩

private def literalMarked {l : Bool} (d : HolomorphicDisc triangleModel (Lₜ l) (Jₜ l)) :
    MarkedDisc (Jₜ l) 1 d.val.relClass :=
  ⟨d, rfl, markOne⟩

private def literalFibre {l : Bool} (p : Lₜ l)
    (d : HolomorphicDisc triangleModel (Lₜ l) (Jₜ l))
    (hμ : μₜ l d.val.relClass = 2) (hp : d.val 1 = (p : TrineProduct)) :
    MaslovTwoEvaluationFiber (Jₜ l) (μₜ l) p := by
  refine ⟨⟨d.val.relClass, hμ⟩, ⟨Quotient.mk _ (literalMarked d), ?_⟩⟩
  apply Subtype.ext
  change d.val 1 = (p : TrineProduct)
  exact hp

private def literalNormalized {l : Bool} (p : Lₜ l)
    (d : HolomorphicDisc triangleModel (Lₜ l) (Jₜ l))
    (hμ : μₜ l d.val.relClass = 2) (hp : d.val 1 = (p : TrineProduct)) :
    NormalizedRep (literalFibre p d hμ hp) :=
  ⟨literalMarked d, rfl, rfl⟩

/-- The same physical first disc defines a native Maslov-two face and a
normalized representative with its literal map, area, integral labelled
class and mark one unchanged. Both physical boundary sides are included. -/
theorem exists_literalFaceRepresentative
    {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (aL : JainFirst.Analysis.HilbertParameters)
    (z : HamiltonianChord (F.data aL) globalTrine globalEquators) (upper : Bool)
    (d : HolomorphicDisc triangleModel (if upper then globalEquators else globalTrine)
      ((F.data aL).complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hNode : d.val 1 = z.val (sideEnd upper))
    (hMaslov : trineNativeBoundaryMaslov upper d.val.relClass = 2) :
    ∃ (f : Floer.V2.StationaryBubbleAt (Trine.geometry F aL) Jₜ μₜ false true z z)
      (v : FaceRep f),
      faceUpper f = upper ∧
      v.val.map.val.toFun = d.val.toFun ∧
      v.val.map.val.area trineProductForm = d.val.area trineProductForm ∧
      PolygonClass.disc (X := TopCat.of TrineProduct) Lₜ (faceFibre f).1
        v.val.map.val.relClass = (trineNativeBoundaryClosedClass upper d.val.relClass).val ∧
      (v.val.mark 0 : ℂ) = 1 := by
  cases upper with
  | false =>
      let d₀ : HolomorphicDisc triangleModel globalTrine (Jₜ false) :=
        ⟨d.val, (congrArg (fun J' ↦ d.val.IsHolomorphic J')
          (F.freezeBoundary_round aL false)).mp d.property⟩
      let p : globalTrine := ⟨z.val chordStart, z.property.1⟩
      have hμ : μₜ false d₀.val.relClass = 2 := hMaslov
      have hp : d₀.val 1 = (p : TrineProduct) := hNode
      let a := literalFibre (l := false) p d₀ hμ hp
      let v₀ := literalNormalized (l := false) p d₀ hμ hp
      let f : Floer.V2.StationaryBubbleAt (Trine.geometry F aL) Jₜ μₜ false true z z :=
        bubbleOfData rfl (Sum.inl a)
      have hFibre : (faceFibre f : NativeFibreDatum) = ⟨false, p, a⟩ :=
        (face_inl (D := Trine.geometry F aL) (J := Jₜ) (μ := μₜ) (a := false) (b := true)
          (input := z) (z := z) a (rfl : z = z)).2.2.1
      obtain ⟨v, hMap, hArea, hClass⟩ := normalizedRep_transport_reads hFibre.symm v₀
      refine ⟨f, v, (face_inl (D := Trine.geometry F aL) (J := Jₜ) (μ := μₜ) (a := false) (b := true)
          (input := z) (z := z) a (rfl : z = z)).1, hMap, hArea, hClass, v.property.2⟩
  | true =>
      let d₀ : HolomorphicDisc triangleModel globalEquators (Jₜ true) :=
        ⟨d.val, (congrArg (fun J' ↦ d.val.IsHolomorphic J')
          (F.freezeBoundary_round aL true)).mp d.property⟩
      let p : globalEquators := ⟨z.val chordFinish, z.property.2.1⟩
      have hμ : μₜ true d₀.val.relClass = 2 := hMaslov
      have hp : d₀.val 1 = (p : TrineProduct) := hNode
      let a := literalFibre (l := true) p d₀ hμ hp
      let v₀ := literalNormalized (l := true) p d₀ hμ hp
      let f : Floer.V2.StationaryBubbleAt (Trine.geometry F aL) Jₜ μₜ false true z z :=
        bubbleOfData rfl (Sum.inr a)
      have hFibre : (faceFibre f : NativeFibreDatum) = ⟨true, p, a⟩ :=
        (face_inr (D := Trine.geometry F aL) (J := Jₜ) (μ := μₜ) (a := false) (b := true)
          (input := z) (z := z) a (rfl : z = z)).2.2.1
      obtain ⟨v, hMap, hArea, hClass⟩ := normalizedRep_transport_reads hFibre.symm v₀
      refine ⟨f, v, (face_inr (D := Trine.geometry F aL) (J := Jₜ) (μ := μₜ) (a := false) (b := true)
          (input := z) (z := z) a (rfl : z = z)).1, hMap, hArea, hClass, v.property.2⟩

/-- The class of the fibre itself is the original physical disc's included
class; the normalized representative is the one constructed above. -/
theorem literalFaceRepresentative_fibre_class
    {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    {z : HamiltonianChord (F.data aL) globalTrine globalEquators}
    {upper : Bool}
    {d : HolomorphicDisc triangleModel (if upper then globalEquators else globalTrine)
      ((F.data aL).complexStructure.freezeSmooth (if upper then 1 else 0))}
    {f : Floer.V2.StationaryBubbleAt (Trine.geometry F aL) Jₜ μₜ false true z z}
    (v : FaceRep f)
    (hClass : PolygonClass.disc (X := TopCat.of TrineProduct) Lₜ (faceFibre f).1
      v.val.map.val.relClass = (trineNativeBoundaryClosedClass upper d.val.relClass).val) :
    PolygonClass.disc (X := TopCat.of TrineProduct) Lₜ (faceFibre f).1
      (faceFibre f).2.2.1.val = (trineNativeBoundaryClosedClass upper d.val.relClass).val := by
  rw [← v.val.class_eq]
  exact hClass

end JainFirst.Unconditional.NativeTrineCriticalNativeLimit
