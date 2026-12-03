module

public import JainFirst.Pairwise.MixedStageRoundData
public import JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.NativeInterface.V2.Application

import all JainFirst.Pairwise.StageBraneGeometry

/-!
# Uniform C¹ end decay on the actual intermediate stages

The common interval is computed from all actual transverse chord ends for
one selected height Hamiltonian. Each end chart controls every native
finite-energy strip incident to that end, including nonstationary strips.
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
local notation "W" => BoundaryCoordinates n
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))

local notation "P" a:max => (mixedStageRoundData a)
local notation "C" a:max stage:max => mixedStageChord G (P a) stage

/-- At each actual chord, the end chart and the open interval of C¹ rates work
for every strip incident at that end. -/
theorem exists_mixedStage_commonEndC1 (a : Dt → Vec3) {stage : Finset E}
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      (P a) (hσ).isNondegenerate (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow (P a) 0))
    (g : C a stage) (out : Bool) :
    ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) Mₛ (W) ∞,
      g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
      ∃ γ > 0, ∀ (other : C a stage)
          (u : Strip (P a) (if out then other else g) (if out then g else other))
          (rate : ℝ), 0 < rate → rate < γ →
        ∃ B > 0, ∀ᶠ s : ℝ in (if out then atBot else atTop), ∀ t ∈ T,
          (v u) (s, t) ∈ ψ.source ∧ ‖ψ ((v u) (s, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  have hA := range_vertexBraneParam G φ
  have hB := range_nativeStageParam stage
  have hdim : n = Module.finrank ℝ ((stage → EuclideanSpace ℝ (Fin 2)) × (StageEquatorDart stage → EuclideanSpace ℝ (Fin 1))) := by
    have hx := decoratedBraneParam_half_dimension G φ Floer.V2.Label.vertex
    have hy := nativeStage_half_dimension stage
    change 2 * n = _ at hx
    change 2 * Module.finrank ℝ ((stage → EuclideanSpace ℝ (Fin 2)) × (StageEquatorDart stage → EuclideanSpace ℝ (Fin 1))) = _ at hy
    omega
  let hJ := mixedStageRoundData_pulledStructure a
  let hcomp := Native.Slice.Block.productStructure_compatible Dt
  cases out
  · have hc := exists_chordFlow_commonInputC1 (P a) hσ hcomp hJ hnd
    rw [hA, hB] at hc
    obtain ⟨ψ, hx, hzero, γ, hγ, hbound⟩ := hc g
    refine ⟨ψ, hx, hzero, γ, hγ, fun other u rate hr hrg ↦ ?_⟩
    obtain ⟨B, hB, hb⟩ := hbound other u rate hr hrg
    refine ⟨B, hB, ?_⟩
    filter_upwards [hb, eventually_ge_atTop (0 : ℝ)] with s hs hnon s' ht
    simpa only [abs_of_nonneg hnon] using hs s' ht
  · have hc := exists_chordFlow_commonOutputC1 (P a) hσ hcomp hJ hnd
    rw [← hdim, hA, hB] at hc
    obtain ⟨ψ, hx, hzero, γ, hγ, hbound⟩ := hc g
    refine ⟨ψ, hx, hzero, γ, hγ, fun other u rate hr hrg ↦ ?_⟩
    obtain ⟨B, hB, hb⟩ := hbound other u rate hr hrg
    refine ⟨B, hB, ?_⟩
    filter_upwards [hb, eventually_le_atBot (0 : ℝ)] with s hs hnon s' ht
    simpa only [abs_of_nonpos hnon, neg_mul_neg] using hs s' ht

/-- One common open C¹ rate interval applies to every end on the selected finite
actual chord bases. -/
theorem exists_mixedStage_uniform_C1 (a : Dt → Vec3)
    (hnd : ∀ stage : Finset E, NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      (P a) (hσ).isNondegenerate (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow (P a) 0))
    (hfinite : ∀ stage : Finset E, Finite (C a stage)) :
    ∃ γ > (0 : ℝ), ∀ (stage : Finset E) (g : C a stage) (out : Bool),
      ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) Mₛ (W) ∞,
        g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
        ∀ (other : C a stage)
          (u : Strip (P a) (if out then other else g) (if out then g else other))
          (rate : ℝ), 0 < rate → rate < γ →
        ∃ B > 0, ∀ᶠ s : ℝ in (if out then atBot else atTop), ∀ t ∈ T,
          (v u) (s, t) ∈ ψ.source ∧ ‖ψ ((v u) (s, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  classical
  choose ψ hsource hzero γ hγ hc1 using fun (stage : Finset E) (g : C a stage) (out : Bool) ↦
    exists_mixedStage_commonEndC1 G φ a (hnd stage) g out
  let : ∀ stage : Finset E, Finite (C a stage) := hfinite
  let : ∀ stage : Finset E, Fintype (C a stage) := fun _ ↦ Fintype.ofFinite _
  let Q := Σ stage : Finset E, (C a stage) × Bool
  let : Fintype Q := inferInstance
  let α : Q → ℝ := fun q ↦ γ q.1 q.2.1 q.2.2
  by_cases h : (Finset.univ : Finset Q).Nonempty
  · refine ⟨Finset.univ.inf' h α, (Finset.lt_inf'_iff h).2
      (fun q _ ↦ hγ q.1 q.2.1 q.2.2), ?_⟩
    intro stage g out
    refine ⟨ψ stage g out, hsource stage g out, hzero stage g out, fun other u rate hr hrate ↦ ?_⟩
    exact hc1 stage g out other u rate hr (hrate.trans_le
      (Finset.inf'_le α (Finset.mem_univ (⟨stage, g, out⟩ : Q))))
  · refine ⟨1, one_pos, fun stage g out ↦ (h ⟨⟨stage, g, out⟩, Finset.mem_univ _⟩).elim⟩


end JainFirst.Pairwise
