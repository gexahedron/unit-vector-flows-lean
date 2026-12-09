module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightReadback
public import JainFirst.Pairwise.GraphStageRoundPotential
public import JainFirst.Pairwise.NativeHeightTrineBoundaryPotentials
public import JainFirst.Pairwise.TrineHeightCriticalWeight
import all JainFirst.Pairwise.GraphVertexRoundDiscPotential
import all JainFirst.Pairwise.CanonicalDoubleWeights

/-!
# Original characters on the same inserted disc

The existing retained strip characters read the original graph and local-S
boundary branes on a literal inserted relative disc class. All original graph
labels are allowed, including the vertex label and the empty edge stage; the
finite product retains its ordinary empty-product convention. The graph
character is the original inverse-circulation specialization.

The local-S identity only changes the equal descriptions of each original
boundary subset. It makes no identification of geometric disc representatives
or of differently rooted principal components.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Unconditional.NativeGivenDiscBoundaryWeights

open Floer NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients
open JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeTorusWeights
open JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section Stage

variable {K V E : Type} [Field K] [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (f : E → Kˣ)

omit [Fintype V] [DecidableEq E] in
/-- The existing retained character reads the original coefficient-image
brane on every literal graph disc class. No graph stage is excluded. -/
theorem stage_retainedCharacter_disc (k : Option (Finset E))
    (B : DiscClass (mixedStageLabels G k)) :
    stageRetainedClassCharacter G φ f
        (PolygonClass.disc (X := TopCat.of (Ambient E)) (mixedStageLabels G) k B) =
      (unitBranes G φ f k).evaluate B := by
  apply Additive.toMul.injective
  change polygonWeight G φ f
      (PolygonClass.disc (X := TopCat.of (Ambient E)) (GraphCoefficients.labels G) k B) =
    ((unitBranes G φ f k).evaluate B).toMul
  rw [polygonWeight_disc, unitBranes_evaluate]
  rfl

omit [Fintype V] [DecidableEq E] in
/-- The scalar readout uses the same original graph brane and the same full
relative disc class, including the empty-stage and empty-product cases. -/
theorem stage_nativeClassCoefficient_disc (k : Option (Finset E))
    (B : DiscClass (mixedStageLabels G k)) :
    nativeClassCoefficient (stageRetainedClassCharacter G φ f)
        (PolygonClass.disc (X := TopCat.of (Ambient E)) (mixedStageLabels G) k B) =
      (((unitBranes G φ f k).evaluate B).toMul : Kˣ).val := by
  exact congrArg (fun z : Additive Kˣ ↦ (z.toMul : Kˣ).val)
    (stage_retainedCharacter_disc G φ f k B)

end Stage

section Trine

variable {K : Type} [Field K] (lam : Fin 3 → Kˣ)

/-- The two existing local-S label adapters are the same ambient identity
and the same retained boundary names on the full integral polygon class. -/
theorem trine_classMaps_agree :
    trineGluingNativeClassMap = trineGlobalClassToNative := rfl

/-- The two original descriptions of the physical boundary carry the
same literal relative class. At each side this adapter is the identity. -/
def trinePhysicalDiscClass (side : Bool) :
    DiscClass (stripLabels globalTrine globalEquators side) →
      DiscClass (if side then globalEquators else globalTrine) := by
  cases side <;> exact id

/-- The original physical-boundary class is evaluated by its already fixed
brane. Both native class maps retain the ambient identity and boundary names. -/
theorem trine_retainedCharacter_originalDisc (side : Bool)
    (B : DiscClass (if side then globalEquators else globalTrine)) :
    trineRetainedClassCharacter lam (trineNativeBoundaryClosedClass side B).val =
      (NativeHeightTrine.boundaryBranes lam side).evaluate B := by
  apply Additive.toMul.injective
  change nativePolygonWeight lam
      (trineGluingNativeClassMap (trineNativeBoundaryClosedClass side B).val) =
    ((NativeHeightTrine.boundaryBranes lam side).evaluate B).toMul
  rw [trine_classMaps_agree]
  exact (NativeHeightTrine.boundaryBranes_evaluate lam side B).symm

/-- The existing local-S character reads the original boundary brane on
its literal inserted disc class, with no change of geometric representative. -/
theorem trine_retainedCharacter_disc (side : Bool)
    (B : DiscClass (stripLabels globalTrine globalEquators side)) :
    trineRetainedClassCharacter lam
        (PolygonClass.disc (X := TopCat.of TrineProduct)
          (stripLabels globalTrine globalEquators) side B) =
      (NativeHeightTrine.boundaryBranes lam side).evaluate (trinePhysicalDiscClass side B) := by
  cases side
  · exact trine_retainedCharacter_originalDisc lam false B
  · exact trine_retainedCharacter_originalDisc lam true B

/-- Scalar readout of the existing local-S character on the same literal
relative disc, evaluated by the same original boundary brane. -/
theorem trine_nativeClassCoefficient_disc (side : Bool)
    (B : DiscClass (stripLabels globalTrine globalEquators side)) :
    nativeClassCoefficient (trineRetainedClassCharacter lam)
        (PolygonClass.disc (X := TopCat.of TrineProduct)
          (stripLabels globalTrine globalEquators) side B) =
      (((NativeHeightTrine.boundaryBranes lam side).evaluate
        (trinePhysicalDiscClass side B)).toMul : Kˣ).val := by
  exact congrArg (fun z : Additive Kˣ ↦ (z.toMul : Kˣ).val)
    (trine_retainedCharacter_disc lam side B)

/-- The physical-boundary scalar readout is exactly the original native
boundary weight of the same full relative class. -/
theorem trine_nativeClassCoefficient_originalDisc (side : Bool)
    (B : DiscClass (if side then globalEquators else globalTrine)) :
    nativeClassCoefficient (trineRetainedClassCharacter lam)
        (trineNativeBoundaryClosedClass side B).val =
      (trineNativeBoundaryWeight lam side B : K) := by
  change ((trineRetainedClassCharacter lam
    (trineNativeBoundaryClosedClass side B).val).toMul : K) = _
  rw [trine_retainedCharacter_originalDisc]
  exact congrArg (fun z : Kˣ ↦ (z : K))
    (NativeHeightTrine.boundaryBranes_evaluate lam side B)


end Trine

end JainFirst.Unconditional.NativeGivenDiscBoundaryWeights
