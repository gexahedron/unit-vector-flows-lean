module

public import JainFirst.Pairwise.CylindricalGraphBraneAttachmentLower
public import JainFirst.Pairwise.CylindricalGraphBraneAttachmentUpper
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Analytic branes for the actual cylindrical graph datum

The named presentations below use the original vertex carrier and the
original completed trace times the untouched stage carrier.  Their supports
are proved equal to the labels of `actualSharedData`; they are proper
Lagrangian embeddings with the native tangent images.  The compactness
clause of `BraneData.Valid` is deliberately not asserted for these
noncompact branes.  Closed compact-factor ranges and their Lagrangian
conditions are derived, as required by the existing fixed-cylinder
analytic consumers.

No regular perturbation, transversality, strip finiteness, operator index
or continuation family is asserted here.  The final chord theorems retain
the existing height parameter and its original full-end finite carriers.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.CylindricalGraphBraneAttachment

open Floer Floer.V4 GraphTrace NativeInterface.V2 NativeCylindricalGraph NativeCylindricalReindex
  NativeCylindricalOriginalEnds GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "RD" => RemainingDart edge
local notation "IV" => nativeVertexModel V
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "IA" =>
  (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "A" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "hA" =>
  (SmoothTwoForm.IsSymplectic.isNondegenerate
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)))

section Lower

variable (P : StripData (sphereProductForm (Dart E)))
  {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)

/-- The native presentation of the actual noncompact lower graph brane. -/
def lowerBrane : BraneData IA A where
  modelSpace := ℝ × (V → Fin 3 → ℝ)
  chartSpace := ModelProd ℝ (ModelPi fun _ : V ↦ Fin 3 → ℝ)
  model := (𝓘(ℝ)).prod IV
  carrier := ℝ × (V → TrineLevel)
  embedding := lowerEmbedding G φ edge P hprofile

theorem lowerBrane_support :
    (lowerBrane G φ edge P hprofile).support =
      cobordismFixedBoundaryLower profile
        (compactSupport edge (chordFinalLower P G.vertexConstraint)) :=
  lowerEmbedding_range G φ edge P hprofile

theorem lowerBrane_isManifold :
    IsManifold (lowerBrane G φ edge P hprofile).model ∞
      (lowerBrane G φ edge P hprofile).carrier := by
  change IsManifold ((𝓘(ℝ)).prod IV) ∞ (ℝ × (V → TrineLevel))
  infer_instance

theorem lowerBrane_isLagrangian :
    (hA).IsLagrangianEmbedding (lowerBrane G φ edge P hprofile).model
      (lowerBrane G φ edge P hprofile).embedding :=
  lowerEmbedding_isLagrangian G φ edge P hprofile

theorem lowerBrane_isProperMap :
    IsProperMap (lowerBrane G φ edge P hprofile).embedding :=
  lowerEmbedding_isProperMap G φ edge P hprofile

end Lower

section Upper

variable {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The native presentation of the completed trace times the actual untouched stage. -/
def upperBrane (s : Finset E) : BraneData IA A where
  modelSpace := ((ℝ × ℝ) × ℝ) × (nativeStageBrane (remainingActive edge s)).modelSpace
  chartSpace := ModelProd ((ℝ × ℝ) × ℝ)
    (nativeStageBrane (remainingActive edge s)).chartSpace
  model := (IT).prod (nativeStageModel (remainingActive edge s))
  carrier := cylindricalTrace hR × NativeStageCarrier (remainingActive edge s)
  charts := by
    change ChartedSpace
      (ModelProd ((ℝ × ℝ) × ℝ)
        (ModelProd
          (ModelPi fun _ : (↑(remainingActive edge s) : Type) ↦ EuclideanSpace ℝ (Fin 2))
          (ModelPi fun _ : StageEquatorDart (remainingActive edge s) ↦
            EuclideanSpace ℝ (Fin 1))))
      (cylindricalTrace hR × NativeStageCarrier (remainingActive edge s))
    infer_instance
  embedding := upperEmbedding edge hR s

theorem upperBrane_support (s : Finset E) :
    (upperBrane edge hR s).support =
      cobordismFixedBoundaryUpper hR (remainingStage edge s) :=
  upperEmbedding_range edge hR s

theorem upperBrane_isManifold (s : Finset E) :
    IsManifold (upperBrane edge hR s).model ∞ (upperBrane edge hR s).carrier := by
  change IsManifold ((IT).prod (nativeStageModel (remainingActive edge s))) ∞
    (cylindricalTrace hR × NativeStageCarrier (remainingActive edge s))
  infer_instance

theorem upperBrane_isLagrangian (s : Finset E) :
    (hA).IsLagrangianEmbedding (upperBrane edge hR s).model
      (upperBrane edge hR s).embedding :=
  upperEmbedding_isLagrangian edge hR s

theorem upperBrane_isProperMap (s : Finset E) :
    IsProperMap (upperBrane edge hR s).embedding :=
  upperEmbedding_isProperMap edge hR s

variable (P : StripData (sphereProductForm (Dart E)))
  {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)

/-- The native determinant sections now have the constructed graph branes'
actual tangent images; no closed-range or Lagrangian premise remains. -/
theorem exists_nativeSections (s : Finset E) :
    let L₀ := cobordismFixedBoundaryLower profile (range (movedLowerEmbedding G φ edge P))
    let L₁ := cobordismFixedBoundaryUpper hR (range (remainingEmbedding edge s))
    ∃ C : MixedStageCobordismRelativeSections RD (stripLabels L₀ L₁),
      (∀ x (hx : lowerEmbedding G φ edge P hprofile x ∈ L₀),
        C.plane false ⟨lowerEmbedding G φ edge P hprofile x, hx⟩ =
          mixedStageCobordismRelativeEmbeddedTangent RD
            (lowerEmbedding G φ edge P hprofile) x) ∧
      (∀ x (hx : upperEmbedding edge hR s x ∈ L₁),
        C.plane true ⟨upperEmbedding edge hR s x, hx⟩ =
          mixedStageCobordismRelativeEmbeddedTangent RD (upperEmbedding edge hR s) x) :=
  exists_mixedStageCobordismRelativeNativeSections RD hR hprofile
    (movedLowerEmbedding G φ edge P) (remainingEmbedding edge s)
    (movedLowerEmbedding_range_isClosed G φ edge P)
    (remainingEmbedding_range_isClosed edge s)
    (movedLowerParam_isLagrangian G φ edge P).isLagrangianMap
    (remainingParam_isLagrangian edge s).isLagrangianMap

end Upper

section SameHeight

variable {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

local notation "P" a => originalHeightData hRef upper hUpper a (∅, false)

/-- Every prescribed upper reference uses the same lower analytic support. -/
theorem sameHeight_lowerBrane_support (a : Dart E → Vec3)
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile) (i : Finset E × Bool) :
    (lowerBrane G φ edge (P a) hprofile).support =
      cobordismFixedBoundaryLower profile
        (compactSupport edge (chordFinalLower
          (originalHeightData hRef upper hUpper a i) G.vertexConstraint)) := by
  rw [lowerBrane_support]
  change cobordismFixedBoundaryLower profile
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)) = _
  rw [originalMovedLower_eq_finalLower G hRef upper hUpper a i]

/-- The complete outgoing chord carrier uses the constructed analytic branes
at the original retained height. Finiteness of strips is a separate statement. -/
theorem outgoingChords_finite (a : Dart E → Vec3)
    (hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (originalHeightData hRef upper hUpper a i)
        G.vertexConstraint (range (nativeTraceEndStageParam hR
          (Fact.out (p := R < 1 / 8)) edge i))))
    (s : Finset E) :
    Finite (HamiltonianChord
      (actualSharedData edge hRef upper hUpper s a (R * horizontalTraceRotation.im))
      (lowerBrane G φ edge (P a)
        (show ContDiff ℝ ∞ W.outgoingProfile from
          contDiff_cylindricalTestProfile W.H (W.C + 1))).support
      (upperBrane edge hR s).support) := by
  rw [lowerBrane_support, upperBrane_support]
  exact selectedHeight_outgoing_finite G hRef upper hUpper edge W
    (Fact.out (p := R < 1 / 8)) a hFinite s

/-- The whole incoming carrier consists of both full original end carriers,
with no fresh choice of height, equations or boundary presentations. -/
theorem incomingChords_finite (a : Dart E → Vec3)
    (hFinite : ∀ i : Finset E × Bool,
      Finite (HamiltonianChord (originalHeightData hRef upper hUpper a i)
        G.vertexConstraint (range (nativeTraceEndStageParam hR
          (Fact.out (p := R < 1 / 8)) edge i))))
    (s : Finset E) (he : edge ∉ s) :
    Finite (HamiltonianChord
      (actualSharedData edge hRef upper hUpper s a (R * horizontalTraceRotation.im))
      (lowerBrane G φ edge (P a)
        (show ContDiff ℝ ∞ W.incomingProfile from
          contDiff_cylindricalTestProfile W.H (-W.C - 2))).support
      (upperBrane edge hR s).support) := by
  rw [lowerBrane_support, upperBrane_support]
  exact selectedHeight_incoming_finite G hRef upper hUpper edge W
    (Fact.out (p := R < 1 / 8)) a hFinite s he

/-- One original selector invocation supplies the full finite chord carriers
of the constructed noncompact analytic branes at every stage.  The same
height and all prescribed original upper-reference end certificates are
returned, so no support identification or fresh height choice is left to
the cylindrical consumer. -/
theorem exists_selectedHeight_constructedBranes_finite :
    ∃ a : Dart E → Vec3,
      (∀ i : Finset E × Bool,
        NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
          (originalHeightData hRef upper hUpper a i) (vertexBraneParam G φ)
          (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)) ∧
      (∀ i : Finset E × Bool,
        Finite (HamiltonianChord (originalHeightData hRef upper hUpper a i)
          G.vertexConstraint (range (nativeTraceEndStageParam hR
            (Fact.out (p := R < 1 / 8)) edge i)))) ∧
      (∀ s : Finset E, Finite (HamiltonianChord
        (actualSharedData edge hRef upper hUpper s a (R * horizontalTraceRotation.im))
        (lowerBrane G φ edge (P a)
          (show ContDiff ℝ ∞ W.outgoingProfile from
            contDiff_cylindricalTestProfile W.H (W.C + 1))).support
        (upperBrane edge hR s).support)) ∧
      (∀ s : Finset E, edge ∉ s → Finite (HamiltonianChord
        (actualSharedData edge hRef upper hUpper s a (R * horizontalTraceRotation.im))
        (lowerBrane G φ edge (P a)
          (show ContDiff ℝ ∞ W.incomingProfile from
            contDiff_cylindricalTestProfile W.H (-W.C - 2))).support
        (upperBrane edge hR s).support)) := by
  obtain ⟨a, hEnd, hFinite, _, _⟩ :=
    exists_selectedHeight_all_finite G hRef upper hUpper edge W φ
      (Fact.out (p := R < 1 / 8))
  exact ⟨a, hEnd, hFinite,
    outgoingChords_finite G φ edge hRef upper hUpper W a hFinite,
    incomingChords_finite G φ edge hRef upper hUpper W a hFinite⟩

end SameHeight

end JainFirst.Pairwise.CylindricalGraphBraneAttachment
