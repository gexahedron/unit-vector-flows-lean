module

public import JainFirst.Unconditional.SelectedWeight.Interfaces
public import JainFirst.Pairwise.MixedStageCompatibleCoreFredholm

/-!
# Selected-stage physical section: the retained object (no proofs)

Blueprint action `mixed-regularity--selected-physical-section`: "For every actual native strip u of
every height stage of P (every stage s ≠ ∅; the full stage with disjoint final supports has no
strips), construct its completed physical section Cᵤ at the retained weight δ on the full original
moving-trace domain." Retain `Cᵤ` and exactly its frame `Fᵤ`, tube `Tᵤ` and moving trace planes.

`CompletedPhysicalSection G φ axes u δ` packages, for an actual strip `u : Strip A i o` of a datum
`A` on the stage pair `(G.vertexConstraint, edgeStage stage)`:

* the compatible core `MixedStageCompatibleCoreMap.ofStrip G u` (determined by `u`: the map, its
  smoothness and its two boundary conditions; no choice);
* `frame` (`Fᵤ`): the rotation transport of the straightened core (`StripProductTransport`);
* the moving trace planes `mixedStageCompatibleCoreSpatialPlanes G φ axes (core u) frame`: the
  tangent planes of the vertex brane and of the stage brane at the boundary points of `u`, read in
  the frame (`branePlaneInFrame`, MixedStageCompatibleCoreSpatialPlanes.lean:90);
* `tube` (`Tᵤ`): a spatial strip tube at weight `δ` on exactly these planes, with compact tube the
  canonical one of the core and the frame;
* `background`, `domain`: the true first spatial jets as a bounded background, and an open jet
  domain on which the two coefficient maps (the principal part and the zeroth-order residual of
  the original complex structure `A.complexStructure`) are smooth;
* the section chart `tube.spatialSectionChart …` (`chart`) and its derivative at the centre
  (`linearization`).

Fields: canonical compact tube; centre `tube.map 0 = u.map`; every state fixes the two end chords;
`SectionRealized` for the original datum `A`, chords `i o`, the vertex brane `B₀` and the stage brane
`nativeStageBrane stage`; `HasFDerivAt` of the section at `0` with `linearization`.

`StripSectionChart.SectionRealized` (NativeInterface/V2/Strips.lean:77) states: the lower/upper brane
supports are the two Lagrangians of the chords; `p = 4` admissible and `0 < δ`; the coordinate region
is open, contains the smooth core and lies in its closure; the section is `C^∞` on the region; the
tubular realization of the maps by the completed jets (with the complexified jet reader); on the
core the maps are smooth and the section is a.e. `exp(δ|s|) • frame (stripResidual A (map b))` —
the original nonlinear Floer residual `∂ₛ + J_A(t,·)(∂ₜ − X_H)` of the datum `A`, read in the frame;
on the core the frame takes the planes to the tangent spaces of the two branes on the two boundary
lines; bounded traces on both sides; first variations of the maps are the frame-inverse of the
jets; and the frame is uniformly equivalent to the ambient norm on the region.

`FredholmRound` is the Fredholm property of `linearization` with the index of the constant round
model on the same planes. It is the claim of action `mixed-regularity--selected-fredholm`, stated
here only so that its proof can refer to the retained object; it is not a field.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.SelectedSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
-- The proper-space instance of the jet feature space has a long derivation.
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The completed physical section `Cᵤ` of the actual strip `u` at weight `δ`, with its frame
`Fᵤ` (`frame`), its tube `Tᵤ` (`tube`) on the moving trace planes of that frame, the true jet
background, the open jet domain of the two original coefficient maps, and the facts that its map is
the original nonlinear residual of `A` with the original branes and that its centre is `u`. -/
structure CompletedPhysicalSection (axes : D → Vec3) {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) (δ : ℝ) where
  /-- The frame `Fᵤ`: rotation transport of the straightened compatible core of `u`. -/
  frame : StripProductTransport ((core u).straightened axes)
  /-- The bounded background of the first spatial jets. -/
  background : Point →ᵇ Jets
  /-- The background is the true jet of the core in the frame on the whole closed strip. -/
  background_eq : ∀ z ∈ Floer.closedStrip,
    background z = mixedStageCompatibleCoreSpatialJetAt G axes (core u) frame z
  /-- The tube `Tᵤ` at weight `δ` on the moving trace planes of the frame. -/
  tube : SpatialStripTube Iₛ (M := Pt) δ
    (mixedStageCompatibleCoreSpatialPlanes G φ axes (core u) frame)
  /-- The open jet domain of the coefficient maps. -/
  domain : Set Jets
  domain_open : IsOpen domain
  /-- The principal coefficient of the original complex structure is smooth there. -/
  principal_smooth : ContDiffOn ℝ ∞
    (mixedStageCompatibleCoreSpatialPrincipal G φ axes (core u) A.complexStructure)
    (domain ×ˢ ball (0 : Fibre) tube.radius)
  /-- The zeroth-order residual of the original complex structure is smooth there. -/
  residual_smooth : ContDiffOn ℝ ∞
    (mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) A.complexStructure)
    (domain ×ˢ ball (0 : Fibre) tube.radius)
  /-- The background takes values in the domain, with uniform room. -/
  background_mem : background ∈ boundedCompositionDomain domain
  /-- The compact tube is the canonical tube of the core and the frame. -/
  compactTube_eq : tube.compactTube =
    mixedStageCompatibleCoreSpatialCompactTube G φ axes (core u) frame
  /-- The centre is the original strip. -/
  map_zero : tube.map 0 = u.map
  /-- Every state of the chart has the original two end chords. -/
  ends_fixed : ∀ (b : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes (core u) frame) 4)
    (t : ChordInterval),
    tube.map b (chordStart, t) = u.map (chordStart, t) ∧
      tube.map b (chordFinish, t) = u.map (chordFinish, t)
  /-- The chart realizes the original nonlinear residual of `A` with the original branes. -/
  realized : (tube.spatialSectionChart background domain domain_open
      (mixedStageCompatibleCoreSpatialPrincipal G φ axes (core u) A.complexStructure)
      (mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) A.complexStructure)
      principal_smooth residual_smooth A i o).SectionRealized A i o B₀ (nativeStageBrane stage)
  /-- The actual derivative of the section at the centre. -/
  hasFDerivAt : HasFDerivAt
    (tube.spatialSectionChart background domain domain_open
      (mixedStageCompatibleCoreSpatialPrincipal G φ axes (core u) A.complexStructure)
      (mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) A.complexStructure)
      principal_smooth residual_smooth A i o).sectionMap
    (tube.spatialLinearization background domain domain_open
      (mixedStageCompatibleCoreSpatialPrincipal G φ axes (core u) A.complexStructure)
      (mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) A.complexStructure)
      principal_smooth residual_smooth) 0

namespace CompletedPhysicalSection

variable {G φ}

/-- The moving trace planes of the retained frame. -/
def planes {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) : Bool → ℝ → Submodule ℝ Fibre :=
  mixedStageCompatibleCoreSpatialPlanes G φ axes (core u) C.frame

/-- The retained section chart: maps `tube.map`, frame `tube.frame`, region and core of the tube,
section the completed spatial residual. -/
def chart {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) : StripSectionChart (I := Iₛ) (M := Pt) A i o 4 δ :=
  C.tube.spatialSectionChart C.background C.domain C.domain_open
    (mixedStageCompatibleCoreSpatialPrincipal G φ axes (core u) A.complexStructure)
    (mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) A.complexStructure)
    C.principal_smooth C.residual_smooth A i o

/-- The derivative of the retained section at its centre. -/
def linearization {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) : StripW1p δ C.planes 4 →L[ℝ] StripLp (E := Fibre) 4 :=
  C.tube.spatialLinearization C.background C.domain C.domain_open
    (mixedStageCompatibleCoreSpatialPrincipal G φ axes (core u) A.complexStructure)
    (mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) A.complexStructure)
    C.principal_smooth C.residual_smooth

/-- The constant round model on the same planes and weight. -/
def roundModel {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) : StripW1p δ C.planes 4 →L[ℝ] StripLp (E := Fibre) 4 :=
  stripConstantPrincipal
    (mixedStageCompatibleCoreSpatialReferenceComplex G axes (core u)).toLinearMap.toContinuousLinearMap
    δ C.planes 4

/-- **Statement only** (claim of `mixed-regularity--selected-fredholm`): the linearization of the
retained section is Fredholm with the index of the constant round model on its unchanged domain,
and that model is Fredholm. These are the last three conjuncts of
`MixedStageCompatibleCoreFredholmAt`. -/
def FredholmRound {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) : Prop :=
  C.linearization.IsFredholm ∧ C.linearization.index = C.roundModel.index ∧
    C.roundModel.IsFredholm

/-- **Statement** (part C): along both boundary lines of every state of the tube region, the
frame takes the retained planes exactly to the tangent spaces of the original branes (vertex brane
below, stage brane above) at the actual boundary point. This is the shape `hPlanes` of
`exists_mixedStageCompatibleCore_spatialStripTube` (MixedStageCompatibleCoreSpatialStripTube.lean:64). -/
def BoundaryPlanes {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) : Prop :=
  ∀ b ∈ C.tube.region, ∀ (side : Bool) (s : ℝ)
    (v : TangentSpace Iₛ (stripMap (C.tube.map b) (s, if side then 1 else 0))),
    C.tube.frame b (s, if side then 1 else 0) v ∈ C.planes side s ↔
      (mixedStageBoundaryBrane G φ stage side).TangentAt
        (stripMap (C.tube.map b) (s, if side then 1 else 0)) v

end CompletedPhysicalSection

end JainFirst.Unconditional.SelectedSection
