module

public import JainFirst.Pairwise.MixedStageMaslovSections
public import JainFirst.Floer.StripQuotientClass
import JainFirst.Pairwise.NativeGraphCoefficientTopology
import JainFirst.LabelledDeterminantMaslov
import JainFirst.StripCompactnessStripClassesCore
import JainFirst.Native.BlockC2ClassNaturality
import all JainFirst.Floer.StripClassCore
import all TauCeti.Topology.Category.TopPair
import all Mathlib.Topology.Category.TopPair
import all TauCeti.AlgebraicTopology.Singular.Relative

/-!
# The two genuine relative classes of a same-ended proper-stage pair

The common ordered Hamiltonian chords cancel as entire singular chains.
The resulting literal difference in the two-label complex decomposes into
ordinary relative classes for precisely the vertex brane and the selected
stage. Relabelling these two sides into the family of all stages does not
change any triangle or its orientation.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V E : Type} [Fintype E] (G : Graph V E)

local notation "D" => Dart E
local notation "𝔐" => (D → UnitSphere)
local notation "𝔛" => TopCat.of 𝔐
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Core" => squaredDeterminantCore (sphereProductComplexTangentCore D)
local notation "L" => mixedStageLabels G
local notation "K" s:max => stripLabels G.vertexConstraint (edgeStage s)

/-- Forget no geometry: the two actual labels are embedded in the stage family. -/
def mixedStagePairLabels (s : Finset E) (b : Bool) : Option (Finset E) :=
  if b then some s else none

theorem mixedStagePairLabels_mapsTo (s : Finset E) (b : Bool) :
    MapsTo (𝟙 𝔛) ((K s) b) (L (mixedStagePairLabels s b)) := by
  cases b <;> exact fun _ h ↦ h

/-- This map preserves the ambient square and only names its two boundary labels. -/
def mixedStagePairClassMap (s : Finset E) : PolygonClass 𝔛 (K s) ⟶ PolygonClass 𝔛 L :=
  PolygonClass.map (X := 𝔛) (Y := 𝔛) (K s) L (𝟙 𝔛) (mixedStagePairLabels s)
    (mixedStagePairLabels_mapsTo G s)

theorem mixedStagePairClassMap_disc_lower (s : Finset E)
    (a : DiscClass (M := 𝔐) G.vertexConstraint) :
    mixedStagePairClassMap G s (PolygonClass.disc (X := 𝔛) (K s) false a) =
      PolygonClass.disc (X := 𝔛) L none a := by
  have h := polygonClass_map_disc (X := 𝔛) (Y := 𝔛) (K s) L (𝟙 𝔛)
    (mixedStagePairLabels s) (mixedStagePairLabels_mapsTo G s) false a
  change _ = PolygonClass.disc (X := 𝔛) L none
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 𝔛)
      (mixedStagePairLabels_mapsTo G s false)) Zₘ 2 a) at h
  have he : TopPair.ofSubsetMap (𝟙 𝔛) (mixedStagePairLabels_mapsTo G s false) =
      𝟙 (TopPair.ofSubset (X := 𝔛) G.vertexConstraint) := by
    apply TopPair.hom_ext_of_fst
    rfl
  let Q := TopPair.ofSubset (X := 𝔛) G.vertexConstraint
  have hh := (congrArg (fun (f : Q ⟶ Q) ↦ TopPair.singularHomologyMap f Zₘ 2) he).trans
    (TopPair.singularHomologyMap_id Q Zₘ 2)
  have ha := ConcreteCategory.congr_hom hh a
  change _ = a at ha
  exact h.trans (congrArg _ ha)

theorem mixedStagePairClassMap_disc_upper (s : Finset E)
    (a : DiscClass (M := 𝔐) (edgeStage s)) :
    mixedStagePairClassMap G s (PolygonClass.disc (X := 𝔛) (K s) true a) =
      PolygonClass.disc (X := 𝔛) L (some s) a := by
  have h := polygonClass_map_disc (X := 𝔛) (Y := 𝔛) (K s) L (𝟙 𝔛)
    (mixedStagePairLabels s) (mixedStagePairLabels_mapsTo G s) true a
  change _ = PolygonClass.disc (X := 𝔛) L (some s)
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 𝔛)
      (mixedStagePairLabels_mapsTo G s true)) Zₘ 2 a) at h
  have he : TopPair.ofSubsetMap (𝟙 𝔛) (mixedStagePairLabels_mapsTo G s true) =
      𝟙 (TopPair.ofSubset (X := 𝔛) (edgeStage s)) := by
    apply TopPair.hom_ext_of_fst
    rfl
  let Q := TopPair.ofSubset (X := 𝔛) (edgeStage s)
  have hh := (congrArg (fun (f : Q ⟶ Q) ↦ TopPair.singularHomologyMap f Zₘ 2) he).trans
    (TopPair.singularHomologyMap_id Q Zₘ 2)
  have ha := ConcreteCategory.congr_hom hh a
  change _ = a at ha
  exact h.trans (congrArg _ ha)

variable {data : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (Dart E))} {s : Finset E}
  {input output : mixedStageChord G data s}

/-- The actual Thom class is the same signed native polygon-class difference.
In particular, its lower side is still the lower side. -/
theorem mixedStageClosedStripDifference_val_eq_native (u v : Strip data input output) :
    (mixedStageClosedStripDifference G u v).val =
      mixedStagePairClassMap G s (u.polygonClass - v.polygonClass) := by
  change signedSquareClass L none (some s) u.map u.atLower u.atUpper -
    signedSquareClass L none (some s) v.map v.atLower v.atUpper = _
  rw [map_sub, u.polygonClass_eq_signedSquareClass, v.polygonClass_eq_signedSquareClass]
  change _ =
    PolygonClass.map (K s) L (𝟙 𝔛) (mixedStagePairLabels s) (mixedStagePairLabels_mapsTo G s)
      (signedSquareClass (K s) false true u.map u.atLower u.atUpper) -
    PolygonClass.map (K s) L (𝟙 𝔛) (mixedStagePairLabels s) (mixedStagePairLabels_mapsTo G s)
      (signedSquareClass (K s) false true v.map v.atLower v.atUpper)
  rw [signedSquareClass_map, signedSquareClass_map]
  rfl

variable [Fintype V] [DecidableEq E] (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The actual ordinary relative Maslov evaluation on a selected literal label. -/
def mixedStageDiscMaslov (j : Option (Finset E)) :
    DiscClass (M := 𝔐) (L j) →+ ℤ :=
  (complexLineSectionWinding
    (determinantSquareSectionPairMap (P := TopPair.ofSubset (X := 𝔛) (L j)) (C := Core)
      (mixedStageDeterminantSquareSection G φ j)
      (continuous_mixedStageDeterminantSquareSection G φ j)
      (mixedStageDeterminantSquareSection_ne_zero G φ j))).hom.toAddMonoidHom

/-- Exact ordinary relative restriction of the native integer, with positive
sign for an attached positively oriented disc on either physical side. -/
theorem mixedStageClosedDeterminantMaslov_disc (j : Option (Finset E))
    (a : DiscClass (M := 𝔐) (L j)) :
    mixedStageClosedDeterminantMaslov G φ
      ⟨PolygonClass.disc (X := 𝔛) L j a, PolygonClass.boundary_disc (X := 𝔛) L j a⟩ =
        mixedStageDiscMaslov G φ j a :=
  closedDeterminantMaslov_disc (X := 𝔛) Core L (mixedStageDeterminantSquareSection G φ)
    (continuous_mixedStageDeterminantSquareSection G φ)
    (mixedStageDeterminantSquareSection_ne_zero G φ) j a

/-- For every pair of actual same-ended proper-stage strips, decompose the
literal native difference into classes on just its two physical supports.
The same pair of ordinary classes gives the exact native Maslov change. -/
theorem exists_mixedStage_discClass_difference (u v : Strip data input output) :
    ∃ (a : DiscClass (M := 𝔐) G.vertexConstraint) (b : DiscClass (M := 𝔐) (edgeStage s)),
      u.polygonClass - v.polygonClass =
        PolygonClass.disc (X := 𝔛) (K s) false a + PolygonClass.disc (X := 𝔛) (K s) true b ∧
      mixedStageClosedDeterminantMaslov G φ (mixedStageClosedStripDifference G u v) =
        mixedStageDiscMaslov G φ none a + mixedStageDiscMaslov G φ (some s) b := by
  have hc : PolygonClass.boundary (X := 𝔛) (K s) (u.polygonClass - v.polygonClass) = 0 := by
    rw [map_sub, u.boundary_polygonClass_eq v, sub_self]
  have hX : (SSet.chainComplex (TopCat.toSSet.obj 𝔛) Zₘ).ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact GraphCoefficients.ambient_homologyOne_zero (E := E)
  obtain ⟨q, hq⟩ := StripCompactness.exists_disc_sum_of_boundary_eq_zero
    (X := 𝔛) (K s) false hX (u.polygonClass - v.polygonClass) hc
  have hpair : u.polygonClass - v.polygonClass =
      PolygonClass.disc (X := 𝔛) (K s) false (q false) +
      PolygonClass.disc (X := 𝔛) (K s) true (q true) := by
    exact hq.trans ((Fintype.sum_bool _).trans (add_comm _ _))
  refine ⟨q false, q true, hpair, ?_⟩
  let a : (PolygonClass.boundary (X := 𝔛) L).ker :=
    ⟨PolygonClass.disc (X := 𝔛) L none (q false),
      PolygonClass.boundary_disc (X := 𝔛) L none (q false)⟩
  let b : (PolygonClass.boundary (X := 𝔛) L).ker :=
    ⟨PolygonClass.disc (X := 𝔛) L (some s) (q true),
      PolygonClass.boundary_disc (X := 𝔛) L (some s) (q true)⟩
  have hd : mixedStageClosedStripDifference G u v = a + b := by
    apply Subtype.ext
    rw [mixedStageClosedStripDifference_val_eq_native G u v, hpair, map_add,
      mixedStagePairClassMap_disc_lower, mixedStagePairClassMap_disc_upper]
    rfl
  rw [hd, map_add]
  exact congrArg₂ (· + ·) (mixedStageClosedDeterminantMaslov_disc G φ none _)
    (mixedStageClosedDeterminantMaslov_disc G φ (some s) _)

omit [Fintype V] [DecidableEq E] in
/-- The orientation of the closed class is exactly the order of the two
actual strips; changing the order negates the native Maslov number. -/
theorem mixedStageClosedStripDifference_swap (u v : Strip data input output) :
    mixedStageClosedStripDifference G u v = -mixedStageClosedStripDifference G v u := by
  apply Subtype.ext
  change _ = -(mixedStageClosedStripDifference G v u).val
  rw [mixedStageClosedStripDifference_val_eq_native G u v,
    mixedStageClosedStripDifference_val_eq_native G v u, ← map_neg, neg_sub]

omit [Fintype V] [DecidableEq E] in
/-- At the same two genuine chords, the total difference composes with the
original sign on all three compactified maps. -/
theorem mixedStageClosedStripDifference_trans (u v w : Strip data input output) :
    mixedStageClosedStripDifference G u v + mixedStageClosedStripDifference G v w =
      mixedStageClosedStripDifference G u w := by
  apply Subtype.ext
  change (mixedStageClosedStripDifference G u v).val + (mixedStageClosedStripDifference G v w).val = _
  rw [mixedStageClosedStripDifference_val_eq_native G u v,
    mixedStageClosedStripDifference_val_eq_native G v w,
    mixedStageClosedStripDifference_val_eq_native G u w, ← map_add]
  congr 1
  abel

end JainFirst.Pairwise
