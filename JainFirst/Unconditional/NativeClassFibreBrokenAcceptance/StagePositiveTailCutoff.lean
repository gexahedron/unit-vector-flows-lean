module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveTailCutoff
public import JainFirst.Unconditional.DesignatedIndexTwoFaces.RetainedStage
public import JainFirst.Unconditional.DiscFaceBuildings.Main

/-! The finite positive-end topology consumer on the actual ordinary native
compactification, including the empty stage. The other kind of face only
names the already assigned full building map; no disc limit is used here. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer Floer.V2 Floer.V4 NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.NativeBaseStage
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.DesignatedIndexTwoFaces
open JainFirst.Unconditional.DiscFaceBuildings
open JainFirst.Unconditional.Gluing JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 220000

section OriginalStage

local instance {E : Type} [Fintype E] :
    IsManifold (sphereProductModel (Dart E)) ∞ (Dart E → UnitSphere) := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi
    (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL rate δ : ℝ} {F : TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
  (input output : mixedStageChord G (P.data s) s)
  (B : NativeInterface.RelativeClass (mixedStageLabels G))
  [Nonempty (FullBuilding (NativeRetainedUnaryGeometry.Stage.geometry G φ P s)
    (NativeRetainedUnaryGeometry.Stage.boundaryStructure (E := E)))]

local notation "DG" => NativeRetainedUnaryGeometry.Stage.geometry G φ P s
local notation "JJ" => NativeRetainedUnaryGeometry.Stage.boundaryStructure (E := E)
local notation "Mu" => NativeRetainedUnaryGeometry.Stage.boundaryMaslov G φ
local notation "Lbl" => (![none,some s] : Fin 2 → Option (Finset E))
local notation "xs" => unaryInputs DG none (some s) input
local notation "Pos" => PositiveFacesOfClass DG JJ Mu Lbl xs output B
local notation "Q" => (DG).OneDimensionalPolygons Lbl xs output B
local notation "Assign" => assembledFaceBuildings DG JJ Mu
  (NativeRetainedUnaryGeometry.Stage.componentStable G φ P s) (stageDiscFaceBuilding G φ P s)

/-- The precise remaining uniqueness input: a single sequence in the exact
original class fibre cannot have two different retained positive limits.
It neither asserts nor assumes uniqueness involving stationary discs. -/
def StagePositiveNativeFaceUniqueness : Prop :=
  ∀ (seq : ℕ → Q) (f g : Pos),
    nativeConv Assign Lbl xs output B seq (Sum.inr f.val) →
    nativeConv Assign Lbl xs output B seq (Sum.inr g.val) → f.val = g.val

/-- The actual positive original length charts with one common cutoff,
disjoint images and the unchanged literal native convergence criterion. -/
def StagePositiveClassFibreCommonNecks : Prop :=
  ∃ (N : Pos → ℝ) (glue : Pos → ℝ → Q) (R : ℝ),
    0 < R ∧ (∀ f, 0 < N f ∧ N f < R) ∧
    (∀ f, ContinuousOn (glue f) (Ioi R)) ∧
    Pairwise (fun f g ↦ Disjoint (glue f '' Ioi R) (glue g '' Ioi R)) ∧
    Injective (fun pair : Pos × Ioi R ↦ glue pair.1 pair.2.val) ∧
    ∀ (f : Pos) (seq : ℕ → Q),
      nativeConv Assign Lbl xs output B seq (Sum.inr f.val) ↔
        ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ r, R < r ∧ R₁ < r ∧ glue f r = seq m

/-- The topology consumer for every original ordinary/base fibre. Actual
class-face finiteness is inherited from the original regular stage data.
The remaining prerequisites are the accepted positive gluing at each
original assigned face and exact native uniqueness restricted to the
positive faces of this very class fibre. -/
theorem stage_positive_class_fibre_common_necks_of_existing_gluing
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (d : PolygonDomain 1)
    (hGluing : ∀ f : Pos, GluingAtFace Assign f.val)
    (hUnique : StagePositiveNativeFaceUniqueness G φ P s input output B) :
    StagePositiveClassFibreCommonNecks G φ P s input output B := by
  let : Finite (FacesOfClass DG JJ Mu Lbl xs output B) :=
    finite_stage_designated_faces_of_class G φ P s hw hRegular hPacket d input output B
  exact exists_common_disjoint_positive_class_fibre_gluing_necks Assign hGluing hUnique

end OriginalStage

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_positive_class_fibre_common_necks_of_existing_gluing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_positive_class_fibre_common_necks_of_existing_gluing
