module

public import JainFirst.Pairwise.MixedStageCompatibleCoreEnds
public import JainFirst.Floer.V4.PairExistence.ChordFlowTailC1
public import JainFirst.StripGluingChartBounds
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Pairwise.StageBraneGeometry

/-!
# Actual local-round tails of mixed proper-stage strips

The native strip need not solve the round equation on the core. On each end
the Hamiltonian straightening gives the exact round equation on the closed
strip, so the common transverse-chart estimates control that actual tail.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 160000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "W" => BoundaryCoordinates (Module.finrank ℝ (V → Fin 3 → ℝ))
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "J₀" => potentialProductStructure D
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) Width
local notation "Point" => (ℝ × ℝ)
local notation "tail" b => (ite (b = true) (atBot : Filter ℝ) atTop)
local notation "side" b => (ite (b = true) chordStart chordFinish)
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))
local notation "ND" A:max stage:max => NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
  A hω (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow A 0)
local notation "C" A:max stage:max => mixedStageChord G A stage

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

omit [Fintype V] [DecidableEq E] in
/-- After straightening, an actual strip has the exact round equation on
each chosen tail, up to both time boundaries. -/
theorem mixedStageCompatibleCore_round_tail_cr (axes : D → Vec3)
    {A : StripData σ} (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    {stage : Finset E} (hRound : MixedStageCompatibleCoreRoundEnds G A stage)
    {input output : C A stage} (u : Strip A input output) (out : Bool) :
    ∀ᶠ s in tail out, ∀ t ∈ Width,
      mfderivWithin 𝓘(ℝ, Point) Iₛ (v u) S (s, t) (0, 1) =
        J₀ ((v u) (s, t)) (mfderivWithin 𝓘(ℝ, Point) Iₛ (v u) S (s, t) (1, 0)) := by
  obtain ⟨U, hU, hGraph, hJ⟩ := hRound (if out then output else input)
  exact chordFlowStraightened_round_tail_cr A axes (mixedStageCompatibleCore_chordVectorField axes hH)
    u out hU hGraph hJ

/-- One chart and rate interval at a prescribed chord work for every actual
strip incident at that end, including when its interior is not round. -/
theorem exists_mixedStageCompatibleCore_commonEndC1 (axes : D → Vec3)
    {A : StripData σ} (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    {stage : Finset E} (hnd : ND A stage) (hRound : MixedStageCompatibleCoreRoundEnds G A stage)
    (g : C A stage) (out : Bool) :
    ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) P W ∞,
      g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
      ∃ γ > 0, ∀ (other : C A stage)
          (u : Strip A (if out then other else g) (if out then g else other))
          (rate : ℝ), 0 < rate → rate < γ →
        ∃ B > 0, ∀ᶠ s in tail out, ∀ t ∈ Width,
          (v u) (s, t) ∈ ψ.source ∧ ‖ψ ((v u) (s, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  have hA := range_vertexBraneParam G φ
  have hB := range_nativeStageParam stage
  have hdim : Module.finrank ℝ (V → Fin 3 → ℝ) =
      Module.finrank ℝ ((stage → EuclideanSpace ℝ (Fin 2)) ×
        (StageEquatorDart stage → EuclideanSpace ℝ (Fin 1))) := by
    have hx := decoratedBraneParam_half_dimension G φ Floer.V2.Label.vertex
    have hy := nativeStage_half_dimension stage
    change 2 * Module.finrank ℝ (V → Fin 3 → ℝ) = _ at hx
    change 2 * Module.finrank ℝ ((stage → EuclideanSpace ℝ (Fin 2)) ×
      (StageEquatorDart stage → EuclideanSpace ℝ (Fin 1))) = _ at hy
    omega
  let hcomp := Native.Slice.Block.productStructure_compatible D
  cases out
  · have hc := exists_chordFlow_commonInputTailC1 A hσ hcomp hnd
    rw [hA, hB] at hc
    obtain ⟨ψ, hx, hzero, γ, hγ, hbound⟩ := hc g (fun other u ↦
      mixedStageCompatibleCore_round_tail_cr G axes hH hRound u false)
    refine ⟨ψ, hx, hzero, γ, hγ, fun other u rate hr hrg ↦ ?_⟩
    obtain ⟨B, hB, hb⟩ := hbound other u rate hr hrg
    refine ⟨B, hB, ?_⟩
    filter_upwards [hb, eventually_ge_atTop (0 : ℝ)] with s hs hnon t ht
    simpa only [abs_of_nonneg hnon] using hs t ht
  · have hc := exists_chordFlow_commonOutputTailC1 A hσ hcomp hnd
    rw [← hdim, hA, hB] at hc
    obtain ⟨ψ, hx, hzero, γ, hγ, hbound⟩ := hc g (fun other u ↦
      mixedStageCompatibleCore_round_tail_cr G axes hH hRound u true)
    refine ⟨ψ, hx, hzero, γ, hγ, fun other u rate hr hrg ↦ ?_⟩
    obtain ⟨B, hB, hb⟩ := hbound other u rate hr hrg
    refine ⟨B, hB, ?_⟩
    filter_upwards [hb, eventually_le_atBot (0 : ℝ)] with s hs hnon t ht
    simpa only [abs_of_nonpos hnon, neg_mul_neg] using hs t ht

/-- The finite native chord carrier gives one common C¹ rate interval across
every stage and both ends of all actual strips. -/
theorem exists_mixedStageCompatibleCore_uniform_C1 (axes : D → Vec3)
    {A : StripData σ} (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hnd : ∀ stage : Finset E, ND (mixedStageRoundData axes) stage)
    (hfinite : ∀ stage : Finset E, Finite (C (mixedStageRoundData axes) stage))
    (hRound : ∀ stage, MixedStageCompatibleCoreRoundEnds G A stage) :
    ∃ γ > (0 : ℝ), ∀ (stage : Finset E) (g : C A stage) (out : Bool),
      ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) P W ∞,
        g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
        ∀ (other : C A stage)
          (u : Strip A (if out then other else g) (if out then g else other))
          (rate : ℝ), 0 < rate → rate < γ →
          ∃ B > 0, ∀ᶠ s in tail out, ∀ t ∈ Width,
            (v u) (s, t) ∈ ψ.source ∧ ‖ψ ((v u) (s, t))‖ +
              ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  classical
  choose ψ hsource hzero γ hγ hc1 using fun (stage : Finset E) (g : C A stage) (out : Bool) ↦
    exists_mixedStageCompatibleCore_commonEndC1 G φ axes hH
      (mixedStageCompatibleCore_nondegenerate G φ axes hH stage (hnd stage)) (hRound stage) g out
  let : ∀ stage : Finset E, Finite (C A stage) := fun stage ↦ by
    rw [mixedStageCompatibleCore_chord_eq G axes hH]
    exact hfinite stage
  let : ∀ stage : Finset E, Fintype (C A stage) := fun _ ↦ Fintype.ofFinite _
  let Q := Σ stage : Finset E, (C A stage) × Bool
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

/-- The actual closed-strip C¹ profile in the normalized reference chart.
The weight interval is chosen from the finite reference set before
introducing the possibly nonround compatible structures on the core. -/
theorem exists_mixedStageCompatibleCore_uniform_normalizedEndC1 (axes : D → Vec3)
    (hnd : ∀ stage : Finset E, ND (mixedStageRoundData axes) stage)
    (hfinite : ∀ stage : Finset E, Finite (C (mixedStageRoundData axes) stage)) :
    ∃ ε > (0 : ℝ), ∀ (A : StripData σ),
      A.hamiltonian = (mixedStageRoundData axes).hamiltonian →
      (∀ stage, MixedStageCompatibleCoreRoundEnds G A stage) →
      ∃ γ > (0 : ℝ), ∀ (stage : Finset E) (g : C A stage),
        ∃ (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞)
          (_ : g.val chordStart ∈ ψ.source) (c : StripTransverseModel Fibre),
          ψ (g.val chordStart) = 0 ∧
          ψ.toOpenPartialHomeomorph.IsImage G.vertexConstraint c.lowerPlane ∧
          ψ.toOpenPartialHomeomorph.IsImage (chordFlow A 0 1 ⁻¹' edgeStage stage) c.upperPlane ∧
          (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0 ∧
          (∀ δ : ℝ, |δ| < ε → (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible) ∧
          ∀ (out : Bool) (other : C A stage)
            (u : Strip A (if out then other else g) (if out then g else other)),
            (∀ t, chordFlowStraightenedMap (hσ).isNondegenerate u (side out, t) = g.val chordStart) ∧
            ∀ κ : ℝ, 0 < κ → κ < γ → ∃ B > (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Width,
              (v u) (s, t) ∈ ψ.source ∧ ‖ψ ((v u) (s, t))‖ +
                ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤ B * Real.exp (-κ * |s|) := by
  obtain ⟨ε, hε, hModels⟩ := exists_mixedStageCompatibleCore_uniform_endModels G φ axes hnd hfinite
  refine ⟨ε, hε, fun A hH hRound ↦ ?_⟩
  obtain ⟨γ, hγ, hC1⟩ := exists_mixedStageCompatibleCore_uniform_C1 G φ axes hH hnd hfinite hRound
  refine ⟨γ, hγ, fun stage g ↦ ?_⟩
  obtain ⟨ψ, hx, c, hzero, hl, hu, hJ, hInv⟩ := hModels A hH stage g
  refine ⟨ψ, hx, c, hzero, hl, hu, hJ, hInv, fun out other u ↦ ?_⟩
  refine ⟨?_, fun κ hκ hκγ ↦ ?_⟩
  · cases out
    · exact chordFlowStraightenedMap_atInput (hσ).isNondegenerate u
    · exact chordFlowStraightenedMap_atOutput (hσ).isNondegenerate u
  obtain ⟨χ, hχ, hχ₀, hP⟩ := hC1 stage g out
  obtain ⟨B, hB, hDecay⟩ := hP other u κ hκ hκγ
  have hus : ContMDiffOn 𝓘(ℝ, Point) Iₛ 1 (v u) S := by
    rw [← closedStrip_eq_stripProduct]
    exact (chordFlowStraightenedStrip hσ u).smooth.of_le (by simp)
  have hlim : Tendsto (v u) ((tail out) ×ˢ 𝓟 Width) (𝓝 (g.val chordStart)) := by
    cases out
    · exact chordFlowStraightened_tendsto_end hσ u false
    · exact chordFlowStraightened_tendsto_end hσ u true
  exact JainFirst.StripGluing.exists_exp_end_bound_changeChart χ ψ hχ hx hχ₀ hzero
    hus hlim hB (fun s ↦ -κ * |s|) (hDecay.mono fun _ hs t ht ↦ (hs t ht).2)

end JainFirst.Pairwise
