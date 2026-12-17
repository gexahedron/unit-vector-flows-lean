module

public import JainFirst.Unconditional.FixedContinuationEnergy.Brane
public import JainFirst.Pairwise.MixedStageFinalFrameEndCharts
public import JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
import all JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.Floer.V4.PairExistence.GraphBraneDeterminantSections

/-! Keep the original brane presentation at every time of a Hamiltonian
flow. The image of its derivative in the complex chart is totally real. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

open Bundle JainFirst.Pairwise
open scoped TauCeti.ComplexManifold

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)

variable (P : StripData (sphereProductForm D))
  (B : BraneData (sphereProductModel D) (D → UnitSphere))
  (hB : B.Valid (sphereProductForm_isSymplectic D).isNondegenerate)

def moving (t : ℝ) : BraneData Iₛ Target :=
  {B with embedding := chordFlow P 0 t ∘ B.embedding}

theorem moving_zero : moving P B 0 = B := by
  have he : chordFlow P 0 0 ∘ B.embedding = B.embedding :=
    funext fun _ ↦ chordFlow_self P 0 _
  unfold moving
  rw [he]

theorem moving_one : moving P B 1 = ContinuationWeight.chordFinalLowerBrane P B := rfl

include hB in
theorem moving_valid (t : ℝ) : (moving P B t).Valid (hωD).isNondegenerate := by
  refine ⟨hB.1,Floer.V4.chordFlowForward_lagrangianEmbedding P hωD hB.2.1 t,?_⟩
  have hc : Continuous (chordFlow P 0 t) :=
    (chordFlow_contMDiff P (hωD).isNondegenerate).continuous.comp
      ((continuous_const (y := ((0:ℝ),t))).prodMk continuous_id)
  change IsCompact (range (chordFlow P 0 t ∘ B.embedding))
  rw [range_comp]
  exact hB.2.2.image hc

def track (x : ℝ × Target) : Target := chordFlow P 0 x.1 x.2

theorem track_smooth : ContMDiff (𝓘(ℝ).prod Iₛ) Iₛ ∞ (track P) :=
  (chordFlow_contMDiff P (hωD).isNondegenerate).comp
    ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)

def plane (x : ℝ × B.carrier) : Submodule ℝ (D → ℂ) :=
  (mfderiv B.model 𝓘(ℝ,D → ℂ)
    (fun y : B.carrier ↦ potentialSphereCoordinates D (track P (x.1,B.embedding y))) x.2
      ).toLinearMap.range

include hB in
theorem plane_real (x : ℝ × B.carrier) : IsComplexRealForm (plane P B x) := by
  let C := moving P B x.1
  let p : C.support := ⟨C.embedding x.2,⟨x.2,rfl⟩⟩
  have hc := moving_valid P B hB x.1
  have he : p.property.choose = x.2 := hc.2.1.isEmbedding.injective p.property.choose_spec
  have h := sphereProductBraneComplexTangentPlane_isComplexRealForm C hc p
  change IsComplexRealForm (show Submodule ℝ (D → ℂ) from
    (mfderiv C.model 𝓘(ℝ, D → ℂ)
      (fun q : C.carrier ↦ potentialSphereCoordinates D (C.embedding q)) p.property.choose).range) at h
  rw [he] at h
  exact h

end JainFirst.Unconditional.FixedContinuationEnergy
