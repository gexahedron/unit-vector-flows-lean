module

public import JainFirst.Pairwise.NativeSelectedStageZeroRecovery
public import JainFirst.Pairwise.NativeSelectedStageZeroEnergy
import all JainFirst.Floer.StripCore
import all JainFirst.NativeInterface.V2.Strips

/-!
# Native strips from every retained selected-stage zero

The accepted recovery and original finite-energy conclusions assemble a
native strip whose map is literally the supplied regional zero's map.
The same datum, positive weight, selected section and full ordered chord
paths are retained, including at stationary centres and stationary zeros.
-/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageSmooth

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Pairwise.SelectedStageZero

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => D → UnitSphere

local instance nativeSelectedStageSmoothNativeZeroExponent : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

local instance nativeSelectedStageSmoothNativeZeroManifold :
    IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- Every zero in the full original selected region is the literal map
of a same-ended native finite-energy strip. No smoothness, energy,
nonstationarity or smaller-region premise is added for the zero. -/
theorem exists_nativeStrip_of_selectedZero
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {stage : Finset E} (hs : stage ≠ ∅) {i o : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) i o)
    (b : StripW1p δ (selectedSection G φ P hw hs u).planes 4)
    (hb : b ∈ (selectedSection G φ P hw hs u).chart.region)
    (hz : (selectedSection G φ P hw hs u).chart.sectionMap b = 0) :
    ∃ v : Strip (P.data stage) i o,
      v.map = (selectedSection G φ P hw hs u).chart.map b := by
  obtain ⟨hSmooth, hEquation, hLower, hUpper, hEnds⟩ :=
    selectedSection_zero_recovery G φ P hw hs u b hb hz
  have hEnergy := selectedSection_zero_finiteEnergy G φ P hw hs u b hb hz
  exact ⟨{
    map := (selectedSection G φ P hw hs u).chart.map b
    atOutput := fun t ↦ (hEnds t).1
    atInput := fun t ↦ (hEnds t).2
    atLower := hLower
    atUpper := hUpper
    smooth := hSmooth
    equation := hEquation
    finiteEnergy := hEnergy }, rfl⟩

end JainFirst.Pairwise.NativeSelectedStageSmooth
