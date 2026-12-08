module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightedContribution
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine
public import JainFirst.Pairwise.NativeGraphStrips
public import JainFirst.Pairwise.TrineHeightGluingClassNative
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Unconditional.NativeStripChainConvergence.RelativeClass

/-! Read the same positive orbit weights using the already constructed local-S
character and the original circulation character of the ordinary stages. -/

@[expose] public noncomputable section

open CategoryTheory Set TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.NativeTorusWeights JainFirst.Pairwise.GraphCoefficients
open JainFirst.Unconditional.NativeRetainedUnaryGeometry JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section Trine

variable {K : Type} [Field K] (lam : Fin 3 → Kˣ)

/-- The published local-S character composed with the original signed label
readback, not a new choice of relative lift or of weights. -/
def trineRetainedClassCharacter :
    NativeInterface.RelativeClass (stripLabels globalTrine globalEquators) →+ Additive Kˣ :=
  (nativePolygonEvaluation lam).toAddMonoidHom.comp trineGluingNativeClassMap.hom.toAddMonoidHom

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
  {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}

/-- This character reads exactly the previously constructed weight of every
actual original local-S translation orbit. -/
theorem trineRetainedClassCharacter_orbit (q : StripModuli input output) :
    nativeClassCoefficient (trineRetainedClassCharacter lam)
      (nativeUnaryStripOrbitClass (D := Trine.geometry F aL) (a := false) (b := true) q) =
        (trineModuliWeight lam q : K) := by
  induction q using Quotient.inductionOn with
  | h u =>
    rw [trineModuliWeight_mk]
    change nativeClassCoefficient (trineRetainedClassCharacter lam)
      (nativeUnaryStripOrbitClass (D := Trine.geometry F aL) (a := false) (b := true)
        (stripPoint (F.data aL) input output u)) = _
    have hRead := nativeUnaryStripOrbitClass_stripPoint (D := Trine.geometry F aL)
      (a := false) (b := true) (input := input) (output := output) u
    have hClass := hRead.trans (Trine.class_transport F aL u.val).symm
    calc
      _ = nativeClassCoefficient (trineRetainedClassCharacter lam) u.val.polygonClass :=
        congrArg (nativeClassCoefficient (trineRetainedClassCharacter lam)) hClass
      _ = _ := by
        change (nativePolygonWeight lam (trineGluingNativeClassMap u.val.polygonClass) : K) =
          (nativePolygonWeight lam (nativeLabelStrip u.val).polygonClass : K)
        exact congrArg (fun c ↦ (nativePolygonWeight lam c : K))
          (trineGluingNativeClassMap_polygonClass u.val)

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
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (f : E → Kˣ)

/-- The existing graph coefficient evaluated with the same circulation in each
original full graph stage class. -/
def stageRetainedClassCharacter :
    NativeInterface.RelativeClass (mixedStageLabels G) →+ Additive Kˣ where
  toFun c := Additive.ofMul (polygonWeight G φ f c)
  map_zero' := congrArg Additive.ofMul (polygonWeight_zero G φ f)
  map_add' a b := congrArg Additive.ofMul (polygonWeight_add G φ f a b)

variable {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
  {input output : mixedStageChord G (P.data s) s}

/-- Reading the supported graph character on a class from the native positive
carrier yields the exact original orbit monomial that enters the stage matrix. -/
theorem stageRetainedClassCharacter_orbit (q : StripModuli input output) :
    nativeClassCoefficient (stageRetainedClassCharacter G φ f)
      (nativeUnaryStripOrbitClass (D := Stage.geometry G φ P s) (a := none) (b := some s) q) =
        (stripWeight f (stageExponent G φ s q.polygonClass) : K) := by
  change (polygonWeight G φ f
    (NativeStripChainConvergence.stripClassIntoLabels (mixedStageLabels G) none (some s)
      q.polygonClass) : K) = _
  rfl

end Stage

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trineRetainedClassCharacter_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trineRetainedClassCharacter_orbit

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stageRetainedClassCharacter_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stageRetainedClassCharacter_orbit
