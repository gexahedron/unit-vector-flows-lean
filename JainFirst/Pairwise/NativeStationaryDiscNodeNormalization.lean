module

public import JainFirst.Native.NativeDiscFacePreglueCompactification
public import JainFirst.Unconditional.DiscFaceBuildings.Face
public import JainFirst.Native.StripShiftQuotientTopology
public import JainFirst.Pairwise.NativeCoefficientModuli
import all JainFirst.Floer.Disc
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.TrineLowEnergyWeights
import all JainFirst.NativeInterface.V2.Boundary

/-!
# Normalize the stationary attaching node using the existing native translation

The original compactified preglue at a real node becomes the preglue at zero
after a literal longitudinal translation. The attached disc, its mark,
boundary label and insertion scale stay fixed. For genuine nonstationary
strips, the translation is in the published strip quotient and preserves the
original integral polygon class and native coefficient.

For the already constructed two-component disc-face building, the same
normalized marked representative can be attached at the reference flag of
strip length zero. The generating building reparametrization fixes both
vertices and uses the identity disc automorphism. In particular it fixes the
stationary root; no rerooting of an arbitrary building is used.

These are exact coordinate and quotient statements. They assert no gluing,
weighted Sobolev norm invariance, uniform right inverse, or extraction of an
arbitrary building into this two-component carrier.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeStationaryDiscNodeNormalization

open Floer Floer.V4 NativeDiscFacePreglue NativeInterface.V2
open Unconditional.DiscFaceBuildings
open Floer.UnaryStrip
open JainFirst.Native.BlockG2 (lengthShift lengthShift_start lengthShift_finish
  lengthShift_stripParameter)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

section Preglue

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool}

/-- The coordinate calculation of `DiscClassSurgery.compactifiedMap_lengthShift`,
specialized to node zero, without importing the unrelated ordinary-stage surgery. -/
private theorem compactifiedMap_node_zero (hω : form.IsNondegenerate)
    (d : AttachedDisc x upper) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (σ τ : ChordInterval) :
    compactifiedMap hω d node hε (lengthShift node σ, τ) =
      compactifiedMap hω d 0 hε (σ, τ) := by
  rcases chordInterval_trichotomy σ with hσ | hσ | ⟨s, hσ⟩
  · subst hσ
    rw [lengthShift_start, compactifiedMap_atOutput, compactifiedMap_atOutput]
  · subst hσ
    rw [lengthShift_finish, compactifiedMap_atInput, compactifiedMap_atInput]
  · subst hσ
    rw [lengthShift_stripParameter]
    have hp : ((s, (τ : ℝ)) : ℝ × ℝ) ∈ closedStrip := τ.property
    have hp' : ((s + node, (τ : ℝ)) : ℝ × ℝ) ∈ closedStrip := τ.property
    have hτ : chordParameter (τ : ℝ) = τ := Set.projIcc_val zero_le_one τ
    have h₁ := compactifiedMap_stripMap hω d node hε hp'
    have h₂ := compactifiedMap_stripMap hω d 0 hε hp
    simp only [stripMap, hτ] at h₁ h₂
    rw [h₁, h₂]
    have hsc : sideCoordinate upper node (s + node, (τ : ℝ)) =
        sideCoordinate upper 0 (s, (τ : ℝ)) := by
      cases upper <;> simp [sideCoordinate]
    simp only [physicalMap, markedDiscMap, discCoordinate, hsc]

/-- The same marked disc and scale at node zero, as an equality of the actual
compact-square trial maps. -/
theorem stationaryPreglue_translate_to_node_zero (hω : form.IsNondegenerate)
    (d : AttachedDisc x upper) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    compactStripShift node (compactifiedMap hω d node hε) =
      compactifiedMap hω d 0 hε := by
  ext p
  obtain ⟨σ, τ⟩ := p
  rw [compactStripShift_apply]
  exact compactifiedMap_node_zero hω d node hε σ τ

/-- Pointwise closeness at an arbitrary attaching node transfers to zero
with the same radius and insertion scale. This is not a Sobolev norm claim. -/
theorem stationaryPreglue_closeness_to_node_zero (hω : form.IsNondegenerate)
    (d : AttachedDisc x upper) (node : ℝ) {ε : ℝ} (hε : 0 < ε) {r : ℝ}
    (g : Strip A x x)
    (hg : ∀ p : ChordInterval × ChordInterval,
      dist (g.map p) (compactifiedMap hω d node hε p) < r) :
    ∀ p : ChordInterval × ChordInterval,
      dist ((g.longitudinalShift node).map p) (compactifiedMap hω d 0 hε p) < r := by
  rintro ⟨σ, τ⟩
  rw [Strip.longitudinalShift_map, compactStripShift_apply,
    ← compactifiedMap_node_zero hω d node hε σ τ]
  exact hg _

end Preglue

section ActualStrips

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

/-- The shifted representative is in the very same native strip quotient. -/
theorem translatedStrip_same_point (node : ℝ)
    (g : {g : Strip A input output // g.Nonstationary}) :
    stripPoint A input output (shiftNativeStrip A input output node g) =
      stripPoint A input output g :=
  stripPoint_shiftNativeStrip A input output node g

/-- Translation preserves the original labelled polygon class, including
when the two asymptotic chords have not yet been identified. -/
theorem translatedStrip_same_class (node : ℝ)
    (g : Strip A input output) :
    (g.longitudinalShift node).polygonClass = g.polygonClass :=
  Strip.polygonClass_eq_of_translation (g.longitudinalShift node) g node
    (fun s t ↦ by rw [Strip.longitudinalShift_map, compactStripShift_finite])

end ActualStrips

section NativeCoefficients

open NativeTorusWeights TrineAmbient

variable {K : Type} [Field K] (lambda : Fin 3 → Kˣ)
  {D : StripData trineProductForm}

/-- The coefficient of an actual native strip is unchanged by the
translation that normalizes its attaching node. -/
theorem nativeStrip_node_normalization_weight
    {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}
    (node : ℝ) (g : Strip D input output) :
    nativeStripWeight lambda (g.longitudinalShift node) = nativeStripWeight lambda g :=
  nativeStripWeight_translation lambda (g.longitudinalShift node) g node
    (fun s t ↦ by rw [Strip.longitudinalShift_map, compactStripShift_finite])

/-- The same coefficient identity for the original trine--equator carrier,
with its existing native-label conversion. -/
theorem trineStrip_node_normalization_weight
    {input output : HamiltonianChord D globalTrine globalEquators}
    (node : ℝ) (g : Strip D input output) :
    nativeStripWeight lambda (nativeLabelStrip (g.longitudinalShift node)) =
      nativeStripWeight lambda (nativeLabelStrip g) := by
  apply nativeStripWeight_translation lambda _ _ node
  intro s t
  change (g.longitudinalShift node).map (stripParameter s, t) =
    g.map (stripParameter (s + node), t)
  rw [Strip.longitudinalShift_map, compactStripShift_finite]

end NativeCoefficients

section MarkedBuilding

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}

/-- One generating reparametrization moves the stationary root flag to
strip length zero and retains the very same normalized marked disc.
The invoked producer uses the identity vertex permutation, so root `0`
remains root `0`. -/
theorem stationaryFace_normalizeNode_reparametrizes
    (hI : DiscFaceInputs D J μ) {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z)
    (d : PolygonDomain 1) {q : ℂ} (hq : q ∈ d.side (faceSideIndex f))
    (v : FaceRep f) :
    BuildingReparametrizes D J (faceParametrized hI f d hq v)
      (faceParametrized hI f canonicalDomain (referenceFlag_mem (faceUpper f)) v) := by
  exact discFaceData_reparametrizes D J hI.markedStripData hI.closed z hq
    (referenceFlag_mem (faceUpper f)) v.val.map v.val.map DiscAutomorphism.refl
    (fun _ _ ↦ rfl) rfl rfl
    (faceData_valid hI f d hq v)
    (faceData_valid hI f canonicalDomain (referenceFlag_mem (faceUpper f)) v)

/-- Node normalization takes place in the existing rooted building
quotient and does not choose another representative of the marked disc. -/
theorem stationaryFace_normalizeNode_same_building
    (hI : DiscFaceInputs D J μ) {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z)
    (d : PolygonDomain 1) {q : ℂ} (hq : q ∈ d.side (faceSideIndex f))
    (v : FaceRep f) :
    (Quotient.mk (buildingSetoid D J) (faceParametrized hI f d hq v) : FullBuilding D J) =
      Quotient.mk (buildingSetoid D J)
        (faceParametrized hI f canonicalDomain (referenceFlag_mem (faceUpper f)) v) :=
  Quotient.sound (Relation.EqvGen.rel _ _
    (stationaryFace_normalizeNode_reparametrizes hI f d hq v))

/-- The labelled disc component itself is identical before and after the
root flag is moved to zero; only the stationary root coordinate changes. -/
theorem stationaryFace_normalizeNode_same_disc_component
    (hI : DiscFaceInputs D J μ) {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z)
    (d : PolygonDomain 1) {q : ℂ} (hq : q ∈ d.side (faceSideIndex f))
    (v : FaceRep f) :
    (faceParametrized hI f d hq v).val.component 1 =
      (faceParametrized hI f canonicalDomain (referenceFlag_mem (faceUpper f)) v).val.component 1 :=
  rfl

end MarkedBuilding

end JainFirst.Pairwise.NativeStationaryDiscNodeNormalization
