module

public import JainFirst.Pairwise.MixedStageEndC1
public import JainFirst.Floer.V4.PairExistence.ChordAutonomousEndJets
public import JainFirst.Floer.V4.PairExistence.ChordNativeDecayTransport
import all JainFirst.Floer.V4.PairExistence.ChordEndWindowRates
public import JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.NativeInterface.V2.Application

import all JainFirst.Pairwise.StageBraneGeometry

/-!
# Actual all-orders end asymptotics for all intermediate-stage strips

The native all-jet estimates apply to the original moving chords on every
proper stage, with one rate interval across all actual ends of one selected
height Hamiltonian. No stripwise decay or end-gap premise is supplied.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Iₛ" => sphereProductModel Dt
local notation "Mₛ" => (Dt → UnitSphere)
local notation "J₀" => potentialProductStructure Dt
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "hσ" => sphereProductForm_isSymplectic Dt
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "n" => Module.finrank ℝ (V → Fin 3 → ℝ)
local notation "Wv" => BoundaryCoordinates n
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

local notation "P" a:max => (mixedStageRoundData a)
local notation "C" a:max stage:max => mixedStageChord G (P a) stage
local notation "F" out:max => ite (out = true) (atBot : Filter ℝ) atTop

/-- Every actual finite-energy strip of the selected height family satisfies
the original native all-orders chord asymptotics at both ends, throughout one
common rate interval. -/
theorem exists_mixedStage_uniformChordAsymptotics (a : Dt → Vec3)
    (hnd : ∀ stage : Finset E, NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      (P a) (hσ).isNondegenerate (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow (P a) 0))
    (hfinite : ∀ stage : Finset E, Finite (C a stage)) :
    ∃ γ > (0 : ℝ), ∀ (stage : Finset E) (input output : C a stage)
      (u : Strip (P a) input output) (rate : ℝ),
      0 < rate → rate < γ → NativeInterface.ExponentialChordAsymptotics (P a) u rate := by
  obtain ⟨γ, hγ, hC1⟩ := exists_mixedStage_uniform_C1 G φ a hnd hfinite
  refine ⟨γ, hγ, fun stage input output u rate hr hrg ↦ ?_⟩
  let j₁' := chordFlow (P a) 1 0 ∘ nativeStageParam stage
  have hj₀ := (hnd stage).1
  have hj₁ := chordFlowReverse_lagrangianEmbedding (P a) hσ (hnd stage).2.1 1
  have h₀ : range (vertexBraneParam G φ) = G.vertexConstraint := graphBranes_support G φ Floer.V2.Label.vertex
  have h₁ : range (nativeStageParam stage) = edgeStage stage := nativeStageBrane_support stage
  have hj₁' : range j₁' = chordFlow (P a) 0 1 ⁻¹' edgeStage stage := by
    rw [chordFlowReverse_range (P a) hσ, h₁]
  let u' := chordFlowStraightenedStrip hσ u
  have hlow (s : ℝ) : (v u) (s, 0) ∈ range (vertexBraneParam G φ) := by
    rw [h₀]
    simpa [stripMap, chordParameter] using u'.atLower (stripParameter s)
  have hupp (s : ℝ) : (v u) (s, 1) ∈ range j₁' := by
    rw [hj₁']
    simpa [stripMap, chordParameter] using u'.atUpper (stripParameter s)
  have hus : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iₛ ∞ (v u) S := by
    rw [← closedStrip_eq_stripProduct]
    exact u'.smooth
  have hcr := chordFlowStraightened_cr_closed hσ u
    (mixedStageRoundData_pulledStructure a)
  apply exponentialChordAsymptotics_of_chordFlow_coordinates (W := Wv) hσ u rate hr
  intro out
  let g : C a stage := if out then output else input
  obtain ⟨ψ, hx, hz, hdec⟩ := hC1 stage g out
  have hnear : ∃ B > 0, ∀ᶠ s : ℝ in F out, ∀ t ∈ T,
      (v u) (s, t) ∈ ψ.source ∧ ‖ψ ((v u) (s, t))‖ +
        ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
    cases out
    · exact hdec output u rate hr hrg
    · exact hdec input u rate hr hrg
  obtain ⟨B, hB, hnear⟩ := hnear
  obtain ⟨p₀, ha⟩ : g.val chordStart ∈ range (vertexBraneParam G φ) := h₀.symm ▸ g.property.1
  obtain ⟨b, hb⟩ : g.val chordFinish ∈ range (nativeStageParam stage) := h₁.symm ▸ g.property.2.1
  have hjb : j₁' b = g.val chordStart := by
    change chordFlow (P a) 1 0 (nativeStageParam stage b) = _
    rw [hb, ← chord_eq_flow (P a) (hσ).isNondegenerate g chordFinish,
      show (chordFinish : ℝ) = 1 from rfl, chordFlow_trans (P a) (hσ).isNondegenerate, chordFlow_self]
  have hlim := chordFlowStraightened_tendsto_end hσ u out
  refine ⟨ψ, hx, hz, fun k ↦ ?_⟩
  obtain ⟨Mₖ, hMₖ, hjet⟩ := exists_autonomous_end_allOrders_exp (hσ).isNondegenerate
    (Native.Slice.Block.productStructure_compatible Dt).tames hj₀ hj₁ ha hjb hx hz hus out hlim hcr
    hlow hupp hr hB.le (hnear.mono fun _ hs t ht ↦ (hs t ht).2) k
  obtain ⟨R, hR, hjet'⟩ := tail_eventually_exists out hjet
  exact ⟨Mₖ, R, hMₖ, hR, fun s t ht hs ↦ hjet' s (by cases out <;> exact hs) t ht⟩


include φ in
/-- There is one actual height Hamiltonian whose native strips on every
intermediate stage obey all-orders exponential chord asymptotics in a
single open positive interval of rates. -/
theorem exists_mixedStage_allOrders_endDecay :
    ∃ a : Dt → Vec3, let Q := mixedStageRoundData a
      ∃ γ > (0 : ℝ), ∀ (stage : Finset E)
        (input output : mixedStageChord G Q stage) (u : Strip Q input output) (rate : ℝ),
        0 < rate → rate < γ → NativeInterface.ExponentialChordAsymptotics Q u rate := by
  obtain ⟨axes, hnd, hfinite⟩ :=
    exists_mixedStage_nondegenerate_finite_chords G φ (roundReferenceStripData Dt)
  exact ⟨axes, exists_mixedStage_uniformChordAsymptotics G φ axes hnd hfinite⟩

end JainFirst.Pairwise
