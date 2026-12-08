module

public import JainFirst.Unconditional.ContinuationCollaredMaslov.NativeSections
public import JainFirst.Unconditional.ContinuationCollaredMaslov.CappedMaslov
public import JainFirst.Unconditional.ContinuationCollaredMaslov.SelectedApplication
public import JainFirst.Unconditional.ContinuationCollaredMaslov.SelectedRelativeApplication

/-!
# Expanded consumer of the original collared geometric Maslov contract

The comparison character is forced by the two actual embedded tangent
carriers, rather than supplied as an arbitrary homomorphism.  The second
consumer constructs the closed class of two literal original collars,
keeps both whole end paths, and reads both ordinary relative summands in
the same full-product determinant.  It assigns no absolute index to one
open strip class and assumes no analytic Fredholm-index formula.
-/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredMaslov.Consumer

open Floer _root_.JainFirst.Pairwise Pairwise.GraphTrace
  Pairwise.CylindricalGraphBraneAttachment Pairwise.NativeCylindricalGraph
  Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalSelectedComparison
  Pairwise.NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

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
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "P₀" => originalHeightData hRef upper hUpper axes (∅, false)
local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef upper hUpper axes)
local notation "Low" => cobordismFixedBoundaryLower W.outgoingProfile LowerFibre
local notation "High" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Labels" => stripLabels Low High
local notation "Native" => originalCollaredNativeSections G φ edge hRef upper hUpper hR W axes s
local notation "hprofile" => contDiff_cylindricalTestProfile W.H (W.C + 1)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- Actual tangent readbacks on the two original embedded carriers
determine the full closed Maslov character.  Agreement of sections or of
characters is not an input. -/
theorem originalMaslov_eq_of_native_tangent_readbacks
    (C : MixedStageCobordismRelativeSections RD Labels)
    (hC₀ : ∀ x (hx : lowerEmbedding G φ edge P₀ hprofile x ∈ Low),
      C.plane false ⟨lowerEmbedding G φ edge P₀ hprofile x, hx⟩ =
        mixedStageCobordismRelativeEmbeddedTangent RD
          (lowerEmbedding G φ edge P₀ hprofile) x)
    (hC₁ : ∀ x (hx : upperEmbedding edge hR s x ∈ High),
      C.plane true ⟨upperEmbedding edge hR s x, hx⟩ =
        mixedStageCobordismRelativeEmbeddedTangent RD (upperEmbedding edge hR s) x) :
    C.maslov = (Native).maslov := by
  have hLow : range (lowerEmbedding G φ edge P₀ hprofile) = Low := by
    rw [lowerEmbedding_range,
      originalMovedLower_eq_finalLower G hRef upper hUpper axes (∅, false)]
    rfl
  have hHigh : range (upperEmbedding edge hR s) = High := by
    rw [upperEmbedding_range, upperBrane_support]
  apply maslov_eq_of_plane_eq C Native
  intro side x
  cases side
  · have hx : x.val ∈ range (lowerEmbedding G φ edge P₀ hprofile) := by
      rw [hLow]
      exact x.property
    obtain ⟨y, hy⟩ := hx
    have hmem : lowerEmbedding G φ edge P₀ hprofile y ∈ Low := hy.symm ▸ x.property
    have hsub : (⟨lowerEmbedding G φ edge P₀ hprofile y, hmem⟩ : Low) = x :=
      Subtype.ext hy
    rw [← hsub, hC₀ y hmem,
      originalCollaredNativeSections_lower G φ edge hRef upper hUpper hR W axes s y hmem]
  · have hx : x.val ∈ range (upperEmbedding edge hR s) := by
      rw [hHigh]
      exact x.property
    obtain ⟨y, hy⟩ := hx
    have hmem : upperEmbedding edge hR s y ∈ High := hy.symm ▸ x.property
    have hsub : (⟨upperEmbedding edge hR s y, hmem⟩ : High) = x := Subtype.ext hy
    rw [← hsub, hC₁ y hmem,
      originalCollaredNativeSections_upper G φ edge hRef upper hUpper hR W axes s y hmem]

section ActualCollars

variable {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel (RemainingDart edge)))
    (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {D D' : ContinuationData form}
  {lower₁ upper₁ lower₂ upper₂ :
    ChordInterval → Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {input output :
    C(ChordInterval, CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {clock₁ clock₂ : ChordInterval → ℝ}
  (hc₁ : Continuous clock₁) (hc₂ : Continuous clock₂)
  (u : ContinuationStrip D lower₁ upper₁ input output)
  (v : ContinuationStrip D' lower₂ upper₂ input output)
  (hL₁ : ∀ c, lower₁ c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock₁ c))
    (compactSupport edge (originalMovedLower G hRef upper hUpper axes)))
  (hU₁ : ∀ c, upper₁ c =
    NativeInterface.V2.BraneData.support (upperBrane edge hR s))
  (hL₂ : ∀ c, lower₂ c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock₂ c))
    (compactSupport edge (originalMovedLower G hRef upper hUpper axes)))
  (hU₂ : ∀ c, upper₂ c =
    NativeInterface.V2.BraneData.support (upperBrane edge hR s))
  (hStart : clock₁ chordStart = clock₂ chordStart)
  (hFinish : clock₁ chordFinish = clock₂ chordFinish)

include hStart hFinish in
/-- Expanded original-object consumer: the whole original collar paths
match, their literal signed difference is closed, and its intrinsic
geometric index is the sum of the two full ordinary-label contributions.
The continuation data and interior clocks are independent. -/
theorem originalCollared_geometric_contract :
    (∀ t, actualCollaredSquare W hc₁ u LowerFibre hL₁ (chordStart, t) =
      actualCollaredSquare W hc₂ v LowerFibre hL₂ (chordStart, t)) ∧
    (∀ t, actualCollaredSquare W hc₁ u LowerFibre hL₁ (chordFinish, t) =
      actualCollaredSquare W hc₂ v LowerFibre hL₂ (chordFinish, t)) ∧
    ∃ B : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker,
      B.val = actualCollaredClass W hc₁ u LowerFibre High hL₁ hU₁ -
        actualCollaredClass W hc₂ v LowerFibre High hL₂ hU₂ ∧
      actualSewnWholeClass W hc₁ u LowerFibre High hL₁ hU₁ -
        actualSewnWholeClass W hc₂ v LowerFibre High hL₂ hU₂ = B.val ∧
      ∃ (a : DiscClass (M := Target) Low) (b : DiscClass (M := Target) High),
        B.val = PolygonClass.disc (X := TopCat.of Target) Labels false a +
          PolygonClass.disc (X := TopCat.of Target) Labels true b ∧
        (Native).maslov B = (Native).discMaslov false a + (Native).discMaslov true b := by
  have hEnds := actualCollaredSquare_end_paths_eq W hc₁ hc₂ u v LowerFibre
    hL₁ hL₂ hStart hFinish
  let B := actualCollaredClosedDifference W hc₁ hc₂ u v LowerFibre High
    hL₁ hU₁ hL₂ hU₂ hStart hFinish
  refine ⟨hEnds.1, hEnds.2, B, rfl, ?_, ?_⟩
  · exact actualSewnWholeClass_sub_eq_closedDifference W hc₁ hc₂ u v LowerFibre High
      hL₁ hU₁ hL₂ hU₂ hStart hFinish
  · exact exists_fullProduct_closed_discMaslovSum Labels Native B
      (u.map (chordStart, chordStart))

end ActualCollars

end JainFirst.Unconditional.ContinuationCollaredMaslov.Consumer
