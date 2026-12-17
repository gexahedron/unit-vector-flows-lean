module

public import JainFirst.Pairwise.NativeSelectedStageChainMaslov
public import JainFirst.Pairwise.NativeRestoredStageEnergyAdd
import all JainFirst.Pairwise.HamiltonianImageStripWeights
import all JainFirst.Pairwise.MixedStageSelectedEnergyDegree

/-!
# Physical energy of an original source minus a matched stage chain

The original Hamiltonian flow puts every member in the same final frame.
Actual cap integration evaluates its energy and complete endpoint terms.
The latter telescope along the chain, as does the single actual endpoint
gauge of the transported background branes.  Closed-class monotonicity
therefore gives the energy difference as pi times the genuine determinant
Maslov integer of the original source-minus-chain class.

Matching full chords is the only conservation premise.  In particular,
the source class is not assumed to be the sum of the chain classes, and
no energy equality, regularity or Fredholm-index additivity is assumed.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedStageChain

open Floer Floer.V4 NativeInterface.V2 GraphCoefficients
open GraphCoefficients.SelectedEnergyDegree NativeRestoredStage
open GraphCoefficients.NativeStageArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Pt" => Dart E → UnitSphere
local notation "Xₛ" => TopCat.of Pt
local notation "σ" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

variable {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {input output : mixedStageChord G A stage} (source : Strip A input output) {N : ℕ}
  (inputs outputs : Fin (N + 1) → mixedStageChord G A stage)
  (u : ∀ i, Strip A (inputs i) (outputs i))
  (hOut : output = outputs 0)
  (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
  (hIn : inputs (Fin.last N) = input)

include hOut hMatch hIn

omit [Fintype V] [DecidableEq E] in
/-- One actual Hamiltonian endpoint gauge cancels on the source minus
the matched chain.  The original branes and all full chords are retained. -/
theorem finalFrame_character_difference :
    PolygonClass.evaluate (X := Xₛ)
      (stripLabels (chordFinalLower A G.vertexConstraint) (edgeStage stage))
      (chordFinalFrameBranes A hσ (branes G φ none) (branes G φ (some stage)))
      ((chordFinalFrameStrip hσ source).polygonClass -
        ∑ i, (chordFinalFrameStrip hσ (u i)).polygonClass) =
    PolygonClass.evaluate (X := Xₛ)
      (stripLabels G.vertexConstraint (edgeStage stage))
      (stripBoundaryBranes (branes G φ none) (branes G φ (some stage)))
      (source.polygonClass - ∑ i, (u i).polygonClass) := by
  let := compactStageAmbient_simplyConnected (E := E)
  obtain ⟨gauge, hg⟩ := exists_chordFinalFrameStrip_endpoint_gauge A hσ
    (branes G φ none) (branes G φ (some stage))
  have hs := hg source
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset (Fin (N + 1)))) ↦
    hg (u i)
  rw [sum_endpoint_differences (fun i ↦ gauge (inputs i)) (fun i ↦ gauge (outputs i))
    (fun i ↦ congrArg gauge (hMatch i)), hIn, ← hOut] at hsum
  rw [Finset.sum_sub_distrib] at hsum
  rw [map_sub, map_sum, map_sub, map_sum]
  exact sub_eq_sub_iff_sub_eq_sub.mpr (hs.trans hsum.symm)

/-- The same actual final-frame class has precisely the source energy
minus the sum of the chain energies.  Its full endpoint terms telescope. -/
theorem finalFrame_area_difference
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      A (hσ).isNondegenerate (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow A 0)) :
    selectedNativeArea G φ A stage
      (nativeClassUnrelabel (chordFinalLower A G.vertexConstraint) (edgeStage stage)
        ((chordFinalFrameStrip hσ source).polygonClass -
          ∑ i, (chordFinalFrameStrip hσ (u i)).polygonClass)) =
      source.energy - ∑ i, (u i).energy := by
  rw [map_sub, map_sub, map_sum, map_sum, finalFrame_nativeClass_area G φ hnd source]
  simp_rw [finalFrame_nativeClass_area G φ hnd]
  rw [Finset.sum_sub_distrib,
    sum_endpoint_differences _ _ (fun i ↦ congrArg
      (fun c : mixedStageChord G A stage ↦ (chordFinalFrameChord A hσ c).hamiltonianIntegral)
      (hMatch i)), hIn, ← hOut]
  ring

/-- The exact original graph-degree formula for a source minus a matched
chain.  The full final-frame character is transported back by the actual
Hamiltonian endpoint gauge, rather than replaced by an area-defined one. -/
theorem energy_sub_eq_two_pi_mul_graphDegree
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      A (hσ).isNondegenerate (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow A 0)) :
    source.energy - ∑ i, (u i).energy =
      (2 * Real.pi) * ((∑ e : E, polygonDegrees G φ
        (mixedStagePairClassMap G stage (source.polygonClass - ∑ i, (u i).polygonClass)) e : ℤ) : ℝ) := by
  let := compactStageAmbient_simplyConnected (E := E)
  let L₀ := chordFinalLower A G.vertexConstraint
  let L₁ := edgeStage stage
  let a := nativeClassUnrelabel L₀ L₁
    ((chordFinalFrameStrip hσ source).polygonClass -
      ∑ i, (chordFinalFrameStrip hσ (u i)).polygonClass)
  have hc : PolygonClass.boundary (X := Xₛ) (stripLabels L₀ L₁)
      ((chordFinalFrameStrip hσ source).polygonClass -
        ∑ i, (chordFinalFrameStrip hσ (u i)).polygonClass) = 0 :=
    difference_boundary_zero (chordFinalFrameStrip hσ source)
      (fun i ↦ chordFinalFrameChord A hσ (inputs i))
      (fun i ↦ chordFinalFrameChord A hσ (outputs i))
      (fun i ↦ chordFinalFrameStrip hσ (u i))
      (congrArg (chordFinalFrameChord A hσ) hOut)
      (fun i ↦ congrArg (chordFinalFrameChord A hσ) (hMatch i))
      (congrArg (chordFinalFrameChord A hσ) hIn)
  have ha : PolygonClass.boundary (X := Xₛ) (selectedNativeLabels G A stage) a = 0 :=
    nativeClassUnrelabel_boundary_zero _ hc
  have hchar := evaluate_restriction_closed (ι := Fin 2) (κ := Bool) (X := Xₛ)
    (M := ModuleCat.of ℤ (E → ℤ)) (χ := background (E := E)) (stripLabels L₀ L₁)
    (chordFinalFrameBranes A hσ (branes G φ none) (branes G φ (some stage))) finTwoEquiv
    (fun _ ↦ NativeTorusWeights.nativePole false) 0 a ha
  have hback : characterRestrictionClassMap (ι := Fin 2) (κ := Bool) (X := Xₛ)
      (stripLabels L₀ L₁) finTwoEquiv a =
      (chordFinalFrameStrip hσ source).polygonClass -
        ∑ i, (chordFinalFrameStrip hσ (u i)).polygonClass := by
    dsimp only [a]
    rw [map_sub, map_sub, map_sum, map_sum,
      (chordFinalFrameStrip hσ source).nativeClassUnrelabel_back_polygonClass]
    apply congrArg (fun b ↦ (chordFinalFrameStrip hσ source).polygonClass - b)
    exact Finset.sum_congr rfl fun i _ ↦
      (chordFinalFrameStrip hσ (u i)).nativeClassUnrelabel_back_polygonClass
  rw [hback] at hchar
  change _ = selectedNativeDegrees G φ A stage a at hchar
  have hgauge := finalFrame_character_difference G φ source inputs outputs u hOut hMatch hIn
  have hOriginal := original_character_eq_graph_of_closed G φ
    (source.polygonClass - ∑ i, (u i).polygonClass)
    (difference_boundary_zero source inputs outputs u hOut hMatch hIn)
  calc
    source.energy - ∑ i, (u i).energy = selectedNativeArea G φ A stage a :=
      (finalFrame_area_difference G φ source inputs outputs u hOut hMatch hIn hnd).symm
    _ = (2 * Real.pi) * ((∑ e : E, selectedNativeDegrees G φ A stage a e : ℤ) : ℝ) :=
      selectedNativeArea_closed G φ A stage a ha
    _ = _ := congrArg (fun z : E → ℤ ↦ (2 * Real.pi) * ((∑ e : E, z e : ℤ) : ℝ))
      (hchar.symm.trans (hgauge.trans hOriginal))

/-- Original physical source-minus-chain energy equals pi times the
genuine geometric determinant-Maslov integer of that same closed class.
This does not assume or assert Fredholm-index additivity. -/
theorem energy_sub_eq_pi_mul_closedMaslov
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      A (hσ).isNondegenerate (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow A 0)) :
    source.energy - ∑ i, (u i).energy = Real.pi *
      (mixedStageClosedDeterminantMaslov G φ
        (stageClosedDifference G source inputs outputs u hOut hMatch hIn) : ℝ) := by
  rw [difference_maslov_eq_two_sum_graphDegree G φ source inputs outputs u hOut hMatch hIn,
    energy_sub_eq_two_pi_mul_graphDegree G φ source inputs outputs u hOut hMatch hIn hnd,
    Int.cast_mul, Int.cast_ofNat]
  ring

/-- A physical mass budget for the original source and chain controls
their actual closed Maslov integer.  No analytic index comparison enters
this deduction. -/
theorem mass_deficit_le_pi_mul_closedMaslov
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      A (hσ).isNondegenerate (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow A 0))
    (mass : ℝ) (hMass : (∑ i, (u i).energy) + mass ≤ source.energy) :
    mass ≤ Real.pi *
      (mixedStageClosedDeterminantMaslov G φ
        (stageClosedDifference G source inputs outputs u hOut hMatch hIn) : ℝ) := by
  rw [← energy_sub_eq_pi_mul_closedMaslov G φ source inputs outputs u hOut hMatch hIn hnd]
  linarith

end JainFirst.Pairwise.NativeSelectedStageChain
