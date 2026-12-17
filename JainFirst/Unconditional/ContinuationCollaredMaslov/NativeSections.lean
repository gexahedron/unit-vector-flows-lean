module

public import JainFirst.Pairwise.CylindricalGraphBraneAttachment
public import JainFirst.Pairwise.MixedStageCobordismRelativeDiscMaslovSum
public import JainFirst.LineSectionPairHomotopy
import JainFirst.Floer.V4.Cards.Generators2Branes
import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import all JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslovCore
import all JainFirst.RelativeLineWinding

/-!
# Intrinsic Maslov sections on the actual full collared pair

Both original analytic branes, including every untouched sphere factor,
determine the full tangent-determinant character.  The character is
independent of the extensions of the determinant sections: the positive
rays give a homotopy on each relative label, and the simply connected
ambient product determines the evaluation on every closed labelled class.

The final construction uses the original height-flow image and the exact
retained outgoing profile.  It selects no continuation datum, weight,
endpoint chart or cap.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCollaredMaslov

open Floer _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.GraphTrace
open _root_.JainFirst.Pairwise.CylindricalGraphBraneAttachment
  _root_.JainFirst.Pairwise.NativeCylindricalGraph
  _root_.JainFirst.Pairwise.NativeCylindricalReindex
  _root_.JainFirst.Pairwise.NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

section Intrinsic

variable {D : Type} [Fintype D]
  {L : Bool → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  (F G : MixedStageCobordismRelativeSections D L)

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Core" => mixedStageCobordismRelativeDeterminantCore D

/-- The winding on each actual label depends only on its full tangent
plane, rather than on the extension of a section away from that label. -/
theorem discMaslov_eq_of_plane_eq
    (hplane : ∀ b (x : L b), F.plane b x = G.plane b x) (b : Bool) :
    F.discMaslov b = G.discMaslov b := by
  let P := TopPair.ofSubset (X := TopCat.of Target) (L b)
  let f : P ⟶ thomPair ℂ (Core).Fiber :=
    determinantSquareSectionPairMap (P := P) (C := Core)
      (F.value b) (F.continuous_value b) (F.ne_zero b)
  let g : P ⟶ thomPair ℂ (Core).Fiber :=
    determinantSquareSectionPairMap (P := P) (C := Core)
      (G.value b) (G.continuous_value b) (G.ne_zero b)
  have hf : ∀ p : Target, (TopPair.Hom.fst f p).proj = p := by
    intro p
    change p = p
    rfl
  have hg : ∀ p : Target, (TopPair.Hom.fst g p).proj = p := by
    intro p
    change p = p
    rfl
  have hfr : ∀ x : L b,
      thomPairFibreCoordinate Core f x.val ∈
        determinantSquareRay (mixedStageCobordismRelativeReference_isRealForm D)
          (F.realForm b x) := by
    intro x
    change F.value b x.val ∈
      determinantSquareRay (mixedStageCobordismRelativeReference_isRealForm D) (F.realForm b x)
    exact F.ray b x
  have hgr : ∀ x : L b,
      thomPairFibreCoordinate Core g x.val ∈
        determinantSquareRay (mixedStageCobordismRelativeReference_isRealForm D)
          (F.realForm b x) := by
    intro x
    change G.value b x.val ∈
      determinantSquareRay (mixedStageCobordismRelativeReference_isRealForm D) (F.realForm b x)
    simpa only [hplane b x] using G.ray b x
  have h := complexLineSectionWinding_pair_eq_of_determinantRays
    (P := P) Core (ContinuousMap.id Target) f g hf hg
    (mixedStageCobordismRelativeReference_isRealForm D)
    (F.plane b) (F.realForm b) hfr hgr
  exact congrArg (fun w ↦ w.hom.toAddMonoidHom) h

/-- On the full ambient product, equal tangent rays give the same
integer on every closed signed class.  Neither boundary label nor any
remaining spherical factor is discarded in this comparison. -/
theorem maslov_eq_of_plane_eq
    (hplane : ∀ b (x : L b), F.plane b x = G.plane b x) :
    F.maslov = G.maslov := by
  let : SimplyConnectedSpace UnitSphere :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  let : SimplyConnectedSpace (D → UnitSphere) :=
    mixedStageCobordismRelativeSphereProduct_simplyConnected D
  let : SimplyConnectedSpace Target := by
    change SimplyConnectedSpace ((ℂ × (UnitSphere × UnitSphere)) × (D → UnitSphere))
    infer_instance
  let p : UnitSphere := Floer.V4.equatorBraneParam 1
  let y : Target := ((0, (p, p)), fun _ ↦ p)
  ext B
  obtain ⟨a, ha⟩ := StripCompactness.exists_disc_sum_of_simplyConnected
    (X := TopCat.of Target) L y false B.val B.property
  let d (b : Bool) : (PolygonClass.boundary (X := TopCat.of Target) L).ker :=
    ⟨PolygonClass.disc (X := TopCat.of Target) L b (a b),
      PolygonClass.boundary_disc (X := TopCat.of Target) L b (a b)⟩
  have hB : B = ∑ b, d b := Subtype.ext (by simpa only [Submodule.coe_sum] using ha)
  rw [hB, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  change F.maslov
      ⟨PolygonClass.disc (X := TopCat.of Target) L b (a b),
        PolygonClass.boundary_disc (X := TopCat.of Target) L b (a b)⟩ =
    G.maslov
      ⟨PolygonClass.disc (X := TopCat.of Target) L b (a b),
        PolygonClass.boundary_disc (X := TopCat.of Target) L b (a b)⟩
  rw [F.maslov_disc, G.maslov_disc, discMaslov_eq_of_plane_eq F G hplane b]

end Intrinsic

section OriginalPair

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ j, (sphereProductForm (Dart E)).Compatible (upper j))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  (W : NativeCylindricalTestWindow hR) (axes : Dart E → Vec3) (s : Finset E)

local notation "RD" => RemainingDart edge
local notation "P₀" => originalHeightData hRef upper hUpper axes (∅, false)
local notation "Low" => cobordismFixedBoundaryLower W.outgoingProfile
  (compactSupport edge (originalMovedLower G hRef upper hUpper axes))
local notation "High" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "hprofile" =>
  (contDiff_cylindricalTestProfile W.H (W.C + 1))

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The actual fixed pair of the retained collar carries its geometric
full-product determinant sections. The two planes are the tangent images
of the original lower height-flow brane and original upper trace product. -/
theorem exists_originalCollaredNativeSections :
    ∃ C : MixedStageCobordismRelativeSections RD (stripLabels Low High),
      (∀ x (hx : lowerEmbedding G φ edge P₀ hprofile x ∈ Low),
        C.plane false ⟨lowerEmbedding G φ edge P₀ hprofile x, hx⟩ =
          mixedStageCobordismRelativeEmbeddedTangent RD
            (lowerEmbedding G φ edge P₀ hprofile) x) ∧
      (∀ x (hx : upperEmbedding edge hR s x ∈ High),
        C.plane true ⟨upperEmbedding edge hR s x, hx⟩ =
          mixedStageCobordismRelativeEmbeddedTangent RD (upperEmbedding edge hR s) x) := by
  have hLow : range (movedLowerEmbedding G φ edge P₀) =
      compactSupport edge (originalMovedLower G hRef upper hUpper axes) := by
    rw [originalMovedLower_eq_finalLower G hRef upper hUpper axes (∅, false)]
    simpa only [movedLowerEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using
      movedLowerParam_range G φ edge P₀
  have hHigh : range (remainingEmbedding edge s) = remainingStage edge s := by
    simpa only [remainingEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using
      remainingParam_range edge s
  have h := exists_nativeSections G φ edge hR P₀ hprofile s
  dsimp only at h
  rw [hLow, hHigh, ← upperBrane_support edge hR s] at h
  exact h

/-- One named choice of the geometric sections of this original fixed
pair. Its native tangent readbacks are retained by the following two
theorems, and `maslov_eq_of_plane_eq` removes extension dependence. -/
def originalCollaredNativeSections :
    MixedStageCobordismRelativeSections RD (stripLabels Low High) :=
  (exists_originalCollaredNativeSections G φ edge hRef upper hUpper hR W axes s).choose

theorem originalCollaredNativeSections_lower
    (x : ℝ × (V → TrineLevel))
    (hx : lowerEmbedding G φ edge P₀ hprofile x ∈ Low) :
    (originalCollaredNativeSections G φ edge hRef upper hUpper hR W axes s).plane false
      ⟨lowerEmbedding G φ edge P₀ hprofile x, hx⟩ =
      mixedStageCobordismRelativeEmbeddedTangent RD
        (lowerEmbedding G φ edge P₀ hprofile) x :=
  (exists_originalCollaredNativeSections G φ edge hRef upper hUpper hR W axes s).choose_spec.1 x hx

theorem originalCollaredNativeSections_upper
    (x : cylindricalTrace hR × NativeStageCarrier (remainingActive edge s))
    (hx : upperEmbedding edge hR s x ∈ High) :
    (originalCollaredNativeSections G φ edge hRef upper hUpper hR W axes s).plane true
      ⟨upperEmbedding edge hR s x, hx⟩ =
      mixedStageCobordismRelativeEmbeddedTangent RD (upperEmbedding edge hR s) x :=
  (exists_originalCollaredNativeSections G φ edge hRef upper hUpper hR W axes s).choose_spec.2 x hx

end OriginalPair

end JainFirst.Unconditional.ContinuationCollaredMaslov
