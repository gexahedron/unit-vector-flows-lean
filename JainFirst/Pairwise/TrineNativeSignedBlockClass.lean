module

public import JainFirst.Pairwise.TrineProductReindex
public import JainFirst.TiltedTorusLocal
public import JainFirst.Native.BlockC2ClassNaturality
public import JainFirst.Floer.StripQuotientClass
public import JainFirst.Floer.SignedSquareRepeatedLabel

/-!
# Signed native strip classes in the zero-slope block

Regroup the three sphere coordinates and interchange only the labels: the
trine is the native lower label and the block upper label, while the
equator product is the native upper label and the zero-slope block lower
label. The pushforward keeps the orientation of each square.
-/

public noncomputable section

open CategoryTheory Set TauCeti
open scoped Manifold

namespace JainFirst.Pairwise.TrineReindex

open Floer NativeTorusWeights TiltedTorus

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "A" => TopCat.of TrineProduct
local notation "B" => TopCat.of (Fin 3 → UnitSphere)
local notation "L" => stripLabels (nativeLabels false) (nativeLabels true)
local notation "K" => stripLabels (vertexTorus 0) trine
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The actual smooth regrouping, viewed as a map of underlying spaces. -/
def trineNativeBlockMap : A ⟶ B := TopCat.ofHom ⟨toPi, contMDiff_toPi.continuous⟩

/-- Exactly the two support names change under the coordinate map. -/
theorem trineNativeBlockMap_mapsTo (b : Bool) : MapsTo trineNativeBlockMap (L b) (K (!b)) := by
  intro p hp
  cases b
  · exact (toPi_mem_piLabels false p).mpr hp
  · have h := (toPi_mem_piLabels true p).mpr hp
    change (∀ i : Fin 3, (toPi p i : Vec3) 2 = 0) at h
    change toPi p ∈ vertexTorus 0
    simpa [vertexTorus, circle] using And.intro (h 0) (And.intro (h 1) (h 2))

/-- The ordinary relative pair for one label, retaining the actual coordinate map. -/
def trineNativeBlockPair (b : Bool) :
    TopPair.ofSubset (X := A) (L b) ⟶ TopPair.ofSubset (X := B) (K (!b)) :=
  TopPair.ofSubsetMap trineNativeBlockMap (trineNativeBlockMap_mapsTo b)

/-- The integral labelled pushforward swaps the support names but not the square. -/
def trineNativeBlockClassMap : PolygonClass A L ⟶ PolygonClass B K :=
  PolygonClass.map (X := A) (Y := B) L K trineNativeBlockMap
    (fun b ↦ !b) trineNativeBlockMap_mapsTo

/-- Restriction to one label applies the actual ordinary relative pair map. -/
theorem trineNativeBlockClassMap_disc (b : Bool)
    (c : ↥((TopPair.ofSubset (X := A) (L b)).singularHomology Zₘ 2)) :
    trineNativeBlockClassMap (PolygonClass.disc (X := A) L b c) =
      PolygonClass.disc (X := B) K (!b)
        (TopPair.singularHomologyMap (trineNativeBlockPair b) Zₘ 2 c) :=
  Native.Slice.Block.polygonClass_map_disc (X := A) (Y := B) L K trineNativeBlockMap
    (fun b ↦ !b) trineNativeBlockMap_mapsTo b c

variable {D : StripData (I := I₃) trineProductForm}
  {a b : HamiltonianChord D (nativeLabels false) (nativeLabels true)}

/-- The representation on the zero-slope block has the original signed square
orientation and the original geometric sides after coordinate regrouping. -/
theorem trineNativeBlockClassMap_strip (u : Strip D a b) :
    trineNativeBlockClassMap u.polygonClass =
      signedSquareClass K true false (trineNativeBlockMap.hom.comp u.map)
        (fun s ↦ trineNativeBlockMap_mapsTo false (u.atLower s))
        (fun s ↦ trineNativeBlockMap_mapsTo true (u.atUpper s)) := by
  exact (congrArg (fun c : PolygonClass A L ↦ trineNativeBlockClassMap c)
    u.polygonClass_eq_signedSquareClass).trans
      (signedSquareClass_map (Y := TrineProduct) (W := Fin 3 → UnitSphere)
        L K false true u.map u.atLower u.atUpper
        trineNativeBlockMap (fun b ↦ !b) trineNativeBlockMap_mapsTo)

/-- For a signed strip difference, swapping the label names introduces no sign. -/
theorem trineNativeBlockClassMap_strip_sub (u v : Strip D a b) :
    trineNativeBlockClassMap (u.polygonClass - v.polygonClass) =
      signedSquareClass K true false (trineNativeBlockMap.hom.comp u.map)
        (fun s ↦ trineNativeBlockMap_mapsTo false (u.atLower s))
        (fun s ↦ trineNativeBlockMap_mapsTo true (u.atUpper s)) -
      signedSquareClass K true false (trineNativeBlockMap.hom.comp v.map)
        (fun s ↦ trineNativeBlockMap_mapsTo false (v.atLower s))
        (fun s ↦ trineNativeBlockMap_mapsTo true (v.atUpper s)) := by
  exact (trineNativeBlockClassMap.hom.map_sub u.polygonClass v.polygonClass).trans
    (congrArg₂ (· - ·) (trineNativeBlockClassMap_strip u) (trineNativeBlockClassMap_strip v))

/-- The reindexed signed class of two strips with the same chords has exactly
zero labelled end chain, so it is in the domain of the block Maslov integer. -/
theorem trineNativeBlockClassMap_strip_sub_closed (u v : Strip D a b) :
    PolygonClass.boundary (X := B) K (trineNativeBlockClassMap (u.polygonClass - v.polygonClass)) =
      0 := by
  let F := trineNativeBlockMap.hom.comp u.map
  let G := trineNativeBlockMap.hom.comp v.map
  have hl (t : ChordInterval) : F (0, t) = G (0, t) :=
    congrArg trineNativeBlockMap ((u.atOutput t).trans (v.atOutput t).symm)
  have hr (t : ChordInterval) : F (1, t) = G (1, t) :=
    congrArg trineNativeBlockMap ((u.atInput t).trans (v.atInput t).symm)
  have h := signedSquareClass_boundary_eq_of_ends K true false F G
    (fun s ↦ trineNativeBlockMap_mapsTo false (u.atLower s))
    (fun s ↦ trineNativeBlockMap_mapsTo true (u.atUpper s))
    (fun s ↦ trineNativeBlockMap_mapsTo false (v.atLower s))
    (fun s ↦ trineNativeBlockMap_mapsTo true (v.atUpper s)) hl hr
  rw [trineNativeBlockClassMap_strip_sub, map_sub, h, sub_self]

end JainFirst.Pairwise.TrineReindex
