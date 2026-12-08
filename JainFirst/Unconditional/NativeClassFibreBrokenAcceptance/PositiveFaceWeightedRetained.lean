module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightedTrineFiniteCore
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightedStageFiniteCore
public import JainFirst.Unconditional.DesignatedIndexTwoFaces.RetainedStage
public import JainFirst.Unconditional.DesignatedIndexTwoFaces.RetainedTrine

/-! Actual weighted positive boundary summands for the original retained local
and ordinary fibres. Finiteness comes from the original packets; the weights on
the two orbits are those of the existing local and stage differential counts. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.GraphCoefficients
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity JainFirst.Unconditional.DesignatedIndexTwoFaces
open JainFirst.Unconditional.NativeRetainedUnaryGeometry JainFirst.Unconditional.Gluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section Trine

variable {K : Type} [Field K]
  {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters) (d : PolygonDomain 1)
  (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
  (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators))

local notation "DG" => Trine.geometry F aL
local notation "JJ" => Trine.boundaryStructure
local notation "Mu" => Trine.boundaryMaslov
local notation "Lbl" => (![false,true] : Fin 2 → Bool)
local notation "xs" => unaryInputs DG false true input
local notation "Faces" => FacesOfClass DG JJ Mu Lbl xs output B
local notation "Pos" => PositiveFacesOfClass DG JJ Mu Lbl xs output B
local notation "Pairs" => {t : UnaryIsolatedOrbitTriples DG false true input output //
  unaryIsolatedOrbitTripleClass t = B}

/-- The finite positive summand in the original local-S native class is exactly
the sum of products of the two original trine strip-orbit weights. -/
theorem trine_weighted_positive_class_contribution
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL) :
    ∃ hFin : Finite Pos, ∀ lam : Fin 3 → Kˣ,
      letI : Finite Pos := hFin
      letI : Fintype Pos := Fintype.ofFinite Pos
      letI : Fintype Pairs := Fintype.ofEquiv Pos (trine_positiveNativeFaceEquiv F aL d input output B).symm
      positiveNativeWeightedClassContribution (D := DG) (J := JJ) (μ := Mu) (a := false) (b := true)
        (input := input) (output := output) (B := B) (trineRetainedClassCharacter lam) =
          ∑ t : Pairs, (trineModuliWeight lam t.val.2.2.val : K) * (trineModuliWeight lam t.val.2.1.val : K) := by
  let : Finite Faces := finite_trine_designated_faces_of_class F aL hPacket d input output B
  let hFin : Finite Pos := Finite.of_injective (fun f : Pos ↦ f.val) Subtype.val_injective
  exact ⟨hFin, trine_weighted_positive_class_contribution_finite F aL d input output B hFin⟩

end Trine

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
  {axes : Dart E → Vec3} {εL rate δ : ℝ} {F : TrineKleinHilbertHeightFamily εL}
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
local notation "Faces" => FacesOfClass DG JJ Mu Lbl xs output B
local notation "Pos" => PositiveFacesOfClass DG JJ Mu Lbl xs output B
local notation "Pairs" => {t : UnaryIsolatedOrbitTriples DG none (some s) input output //
  unaryIsolatedOrbitTripleClass t = B}

/-- All original ordinary stages, the base included: the positive native
summand is the original circulation-weighted ordered-pair contribution. -/
theorem stage_weighted_positive_class_contribution
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL) :
    ∃ hFin : Finite Pos, ∀ f : E → Kˣ,
      letI : Finite Pos := hFin
      letI : Fintype Pos := Fintype.ofFinite Pos
      letI : Fintype Pairs := Fintype.ofEquiv Pos (stage_positiveNativeFaceEquiv G φ P s d input output B).symm
      positiveNativeWeightedClassContribution (D := DG) (J := JJ) (μ := Mu) (a := none) (b := some s)
        (input := input) (output := output) (B := B) (stageRetainedClassCharacter G φ f) =
          ∑ t : Pairs,
            (stripWeight f (stageExponent G φ s t.val.2.2.val.polygonClass) : K) *
            (stripWeight f (stageExponent G φ s t.val.2.1.val.polygonClass) : K) := by
  let : Finite Faces := finite_stage_designated_faces_of_class G φ P s hw hRegular hPacket d input output B
  let hFin : Finite Pos := Finite.of_injective (fun f : Pos ↦ f.val) Subtype.val_injective
  exact ⟨hFin,
    stage_weighted_positive_class_contribution_finite G φ P s d input output B hFin⟩

end Stage

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_weighted_positive_class_contribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_weighted_positive_class_contribution

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_weighted_positive_class_contribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_weighted_positive_class_contribution
