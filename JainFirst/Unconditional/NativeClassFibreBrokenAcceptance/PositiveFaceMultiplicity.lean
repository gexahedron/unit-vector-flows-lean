module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceMultiplicityCore
public import JainFirst.Unconditional.FaceBuildingInjectivity.UnaryFaces
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine

/-! The positive boundary count in the exact retained local-S class and every
ordinary-stage class, including the base. We use the published injection of
the actual isolated orbits into the original full positive-face building. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.NativeRetainedUnaryGeometry
open JainFirst.Unconditional.FaceBuildingInjectivity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section Trine

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
  (d : PolygonDomain 1)
  (input output : (Trine.geometry F aL).Generators false true)
  (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators))

local notation "DGe" => Trine.geometry F aL
local notation "Trip" => {t : UnaryIsolatedOrbitTriples DGe false true input output //
  unaryIsolatedOrbitTripleClass t = B}
local notation "Pos" => PositiveFacesOfClass DGe Trine.boundaryStructure Trine.boundaryMaslov
  ![false,true] (unaryInputs DGe false true input) output B

include d in
/-- Exact local-S positive faces are in bijection with the original signed
isolated-orbit pairs using the full actual intermediate chord. -/
def trine_positiveNativeFaceEquiv : Trip ≃ Pos :=
  isolatedOrbitTriplePositiveFaceEquiv (D := DGe) (J := Trine.boundaryStructure)
    (μ := Trine.boundaryMaslov) (a := false) (b := true) (input := input) (output := output) (B := B)
    (Trine.markedStripData F aL false true) d (Trine.label_closed false) (Trine.label_closed true)
    (Trine.componentStable F aL)
    (isolatedFaceBuilding_injective Trine.boundaryStructure
      (Trine.markedStripData F aL false true) (Trine.componentStable F aL) d
      (Trine.label_closed false) (Trine.label_closed true))

include d in
/-- Positive contribution to the original local-S signed class boundary count. -/
theorem trine_positiveNativeFace_natCard_eq : Nat.card Pos = Nat.card Trip :=
  (Nat.card_congr (trine_positiveNativeFaceEquiv F aL d input output B)).symm

end Trine

section Stage

local instance {E : Type} [Fintype E] :
    IsManifold (sphereProductModel (Dart E)) ∞ (Dart E → UnitSphere) := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi
    (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
  (d : PolygonDomain 1)
  (input output : (Stage.geometry G φ P s).Generators none (some s))
  (B : NativeInterface.RelativeClass (mixedStageLabels G))

local notation "DGe" => Stage.geometry G φ P s
local notation "Trip" => {t : UnaryIsolatedOrbitTriples DGe none (some s) input output //
  unaryIsolatedOrbitTripleClass t = B}
local notation "Pos" => PositiveFacesOfClass DGe (Stage.boundaryStructure (E := E))
  (Stage.boundaryMaslov G φ) ![none,some s] (unaryInputs DGe none (some s) input) output B

include d in
/-- The original positive ordinary-stage pair count, with unchanged terminal
and middle Hamiltonian paths, at all stages including the empty stage. -/
def stage_positiveNativeFaceEquiv : Trip ≃ Pos :=
  isolatedOrbitTriplePositiveFaceEquiv (D := DGe) (J := Stage.boundaryStructure (E := E))
    (μ := Stage.boundaryMaslov G φ) (a := none) (b := some s) (input := input) (output := output) (B := B)
    (Stage.markedStripData G φ P s none (some s)) d
    (Stage.label_closed G φ none) (Stage.label_closed G φ (some s))
    (Stage.componentStable G φ P s)
    (isolatedFaceBuilding_injective (Stage.boundaryStructure (E := E))
      (Stage.markedStripData G φ P s none (some s)) (Stage.componentStable G φ P s) d
      (Stage.label_closed G φ none) (Stage.label_closed G φ (some s)))

include d in
/-- Positive contribution to the original stage signed class boundary count. -/
theorem stage_positiveNativeFace_natCard_eq : Nat.card Pos = Nat.card Trip :=
  (Nat.card_congr (stage_positiveNativeFaceEquiv G φ P s d input output B)).symm

end Stage

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_positiveNativeFaceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_positiveNativeFaceEquiv

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_positiveNativeFaceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_positiveNativeFaceEquiv

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_positiveNativeFace_natCard_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_positiveNativeFace_natCard_eq

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_positiveNativeFace_natCard_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_positiveNativeFace_natCard_eq
