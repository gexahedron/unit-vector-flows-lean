module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightReadback
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceMultiplicity

/-! The original circulation-weighted positive summand in a fixed finite
native class at any actual ordinary stage, including the empty stage. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.GraphCoefficients
open JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.NativeRetainedUnaryGeometry JainFirst.Unconditional.Gluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section Stage

local instance {E : Type} [Fintype E] :
    IsManifold (sphereProductModel (Dart E)) ∞ (Dart E → UnitSphere) := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi
    (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
  (d : PolygonDomain 1)
  (input output : mixedStageChord G (P.data s) s)
  (B : NativeInterface.RelativeClass (mixedStageLabels G))

local notation "DG" => Stage.geometry G φ P s
local notation "JJ" => Stage.boundaryStructure (E := E)
local notation "Mu" => Stage.boundaryMaslov G φ
local notation "Lbl" => (![none,some s] : Fin 2 → Option (Finset E))
local notation "xs" => unaryInputs DG none (some s) input
local notation "Pos" => PositiveFacesOfClass DG JJ Mu Lbl xs output B
local notation "Pairs" => {t : UnaryIsolatedOrbitTriples DG none (some s) input output //
  unaryIsolatedOrbitTripleClass t = B}

/-- All original ordinary stages, the base included: the positive native
summand is the original circulation-weighted ordered-pair contribution. -/
theorem stage_weighted_positive_class_contribution_finite
    (hFin : Finite Pos) :
    ∀ f : E → Kˣ,
      letI : Finite Pos := hFin
      letI : Fintype Pos := Fintype.ofFinite Pos
      letI : Fintype Pairs := Fintype.ofEquiv Pos (stage_positiveNativeFaceEquiv G φ P s d input output B).symm
      positiveNativeWeightedClassContribution (D := DG) (J := JJ) (μ := Mu) (a := none) (b := some s)
        (input := input) (output := output) (B := B) (stageRetainedClassCharacter G φ f) =
          ∑ t : Pairs,
            (stripWeight f (stageExponent G φ s t.val.2.2.val.polygonClass) : K) *
            (stripWeight f (stageExponent G φ s t.val.2.1.val.polygonClass) : K) := by
  intro f
  let : Finite Pos := hFin
  let : Fintype Pos := Fintype.ofFinite Pos
  let e := stage_positiveNativeFaceEquiv G φ P s d input output B
  let : Fintype Pairs := Fintype.ofEquiv Pos e.symm
  change positiveNativeWeightedClassContribution (D := DG) (J := JJ) (μ := Mu) (a := none) (b := some s)
    (input := input) (output := output) (B := B) (stageRetainedClassCharacter G φ f) = _
  rw [positiveNativeWeightedClassContribution_eq_ordered _ e]
  unfold orderedNativeWeightedClassContribution
  refine Finset.sum_congr rfl (fun t _ ↦ ?_)
  exact congrArg₂ (· * ·)
    (stageRetainedClassCharacter_orbit G φ f P s t.val.2.2.val)
    (stageRetainedClassCharacter_orbit G φ f P s t.val.2.1.val)

end Stage


end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_weighted_positive_class_contribution_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_weighted_positive_class_contribution_finite
