module

public import JainFirst.Pairwise.OrdinaryStageBaseBoundaryTangents
public import JainFirst.Pairwise.OrdinaryStageBaseNormalizedResidual

/-! The normalized product frame realizes both of the original curved
boundary conditions, wherever the local frames do. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ENNReal Manifold

namespace JainFirst.Pairwise.OrdinaryStageBase

open Floer GraphCoefficients JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis JainFirst.Unconditional.PSS
open TrineAmbient TrineReindex NativeTorusWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (Dart E → U₂)
local notation "Z" => (U₂ × (U₂ × U₂))
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Square" => ChordInterval × ChordInterval
local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ

variable (r : V → ℝ) (hr : ∀ v, 0 < r v)
  (δ : ℝ) (P : V → Bool → ℝ → Submodule ℝ Z) (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "A" => baseStripNormalizedFibre G φ r hr
local notation "READ" => vertexEndReadEquiv G φ
local notation "X" => StripW1p δ (baseStripPlanes G φ P) p
local notation "X₀" v:max => StripW1p δ (P v) p
local notation "SRC" => baseStripNormalizedSource G φ r hr δ P p
local notation "B" => trineArcBrane

/-- All local trace conditions are exactly the trace condition on the
physical graph, with the original brane on each side. The support itself
follows by testing the local trace conditions on the zero tangent. -/
theorem baseStripNormalizedFrame_boundary
    (f : ∀ v, X₀ v → C(Square,TrineProduct))
    (F : ∀ v (x : X₀ v) (z : ℝ × ℝ), TangentSpace I₃ (stripMap (f v x) z) ≃L[ℝ] Z)
    (x : X) (side : Bool) (s : ℝ)
    (h : let z := (s, if side then (1 : ℝ) else 0)
      ∀ v u, F v ((SRC) x v) z u ∈ P v side s ↔
        (B side).TangentAt (stripMap (f v ((SRC) x v)) z) u) :
    let z := (s, if side then (1 : ℝ) else 0)
    let y := stripMap (baseStripNormalizedMap G φ r hr δ P p f x) z
    ∀ w : TangentSpace Iₛ y,
      baseStripNormalizedFrame G φ r hr δ P p f F x z w ∈ baseStripPlanes G φ P side s ↔
        (mixedStageBoundaryBrane G φ (∅ : Finset E) side).TangentAt y w := by
  dsimp only at h ⊢
  let z := (s, if side then (1 : ℝ) else 0)
  let g := baseStripNormalizedMap G φ r hr δ P p f x
  let y := stripMap g z
  have hrw (v : V) : toTuple (blockRestrict e v y) = stripMap (f v ((SRC) x v)) z := by
    change stripMap (tupleMap (blockMapC e v g)) z = _
    unfold g baseStripNormalizedMap
    rw [blockMapC_assemble,tupleMap_piMap]
  have hsup (v : V) : toTuple (blockRestrict e v y) ∈ (B side).support := by
    have hu := (h v 0).mp (by rw [map_zero]; exact Submodule.zero_mem _)
    obtain ⟨a,ha,_⟩ := hu
    exact ⟨a,ha.trans (hrw v).symm⟩
  have hy := baseStage_support_of_local G φ side y hsup
  intro w
  let ww : W := w
  let K : (V → Z) ≃L[ℝ] (V → Z) :=
    ContinuousLinearEquiv.piCongrRight (fun v ↦ F v ((SRC) x v) z)
  have hfr : baseStripNormalizedFrame G φ r hr δ P p f F x z w = (A).symm (K ((READ) ww)) := rfl
  change baseStripNormalizedFrame G φ r hr δ P p f F x z w ∈ _ ↔
    (mixedStageBoundaryBrane G φ (∅ : Finset E) side).TangentAt y w
  rw [hfr, ← baseStripNormalizedFibre_mem G φ r hr, ContinuousLinearEquiv.apply_symm_apply]
  refine Iff.trans ?_ (baseStage_tangentAt_iff G φ side y hy ww).symm
  -- Extract each physical tangent in the same graph numbering.
  rw [stripPiPlanes, Submodule.mem_pi]
  simp only [Set.mem_univ, true_implies]
  refine forall_congr' fun v ↦ ?_
  have hK : K ((READ) ww) v = F v ((SRC) x v) z ((READ) ww v) := rfl
  rw [hK, vertexEndReadEquiv_apply]
  exact (h v _).trans (congrArg (fun q : TrineProduct ↦
    (B side).TangentAt q (vertexEndRead G φ v ww)) (hrw v)).symm.to_iff

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFrame_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFrame_boundary
