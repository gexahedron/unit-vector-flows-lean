module

public import JainFirst.Unconditional.SelectedWeight.Interfaces
public import JainFirst.Unconditional.OrdinaryStage.Selection
public import JainFirst.Floer.V4.PairExistence.ChordFlowTailC1
public import JainFirst.Pairwise.MixedStageCompatibleCoreEndProfiles
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousC1
import all JainFirst.Pairwise.StageBraneGeometry

/-!
# A C¹ end-decay rate common to all data with the same chord flow

`exists_chordFlow_commonInputTailC1` and `…OutputTailC1` (ChordFlowTailC1.lean) choose their chart
and rate interval after the datum. Their proofs only use the chord flow (through the moved upper
brane), the Lagrangian embeddings and the time-independent structure on the tail. Here the chart and
the rate are chosen from a reference datum `R`, and the estimate is proved for the actual strips of
every datum `A` with the same chord flow whose tails satisfy the same autonomous equation.

For the mixed stages this gives one rate bound for all compatible cores of the height Hamiltonian
with round chord neighbourhoods, hence for all height stages of all members of the class, chosen
before the member (`exists_mixedStageCompatibleCore_memberUniform_C1`). The existing
`exists_mixedStageCompatibleCore_uniform_C1` chooses its rate after the datum.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.SelectedWeight

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

section SameFlow

variable {E H M F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} (R : StripData form) (hform : form.IsSymplectic)
  {i₀ : N₀ → M} {i₁ : N₁ → M} {J : SmoothAlmostComplexStructure I M}

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "Hₛ" => 𝓘(ℝ, ℝ × ℝ)
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hform u))

/-- A positive-end chart and rate interval chosen at a chord of the reference datum `R` serve every
actual strip, with that input point, of every datum with the same chord flow and an autonomous
positive tail. -/
theorem exists_sameFlow_commonInputTailC1 (hcomp : form.Compatible J)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      R hform.isNondegenerate i₀ i₁ (chordFlow R 0))
    (g : HamiltonianChord R (range i₀) (range i₁)) :
    ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates (Module.finrank ℝ F₀)) M
        (BoundaryCoordinates (Module.finrank ℝ F₀)) ∞,
      g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
      ∃ γ > (0 : ℝ), ∀ (A : StripData form), chordFlow A = chordFlow R →
        ∀ (input output : HamiltonianChord A (range i₀) (range i₁)),
          input.val chordStart = g.val chordStart →
          ∀ u : Strip A input output,
            (∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
              mfderivWithin Hₛ I (v u) S (s, t) (0, 1) =
                J ((v u) (s, t)) (mfderivWithin Hₛ I (v u) S (s, t) (1, 0))) →
            ∀ rate : ℝ, 0 < rate → rate < γ →
              ∃ C > (0 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ t ∈ T, (v u) (s, t) ∈ ψ.source ∧
                ‖ψ ((v u) (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤
                  C * Real.exp (-rate * s) := by
  obtain ⟨a, ha⟩ := g.property.1
  obtain ⟨b, hb⟩ := g.property.2.1
  have hab : chordFlow R 0 1 (i₀ a) = i₁ b := by
    rw [ha, hb]
    exact chord_eq_flow R hform.isNondegenerate g chordFinish
  have hcorner : i₀ a = (chordFlow R 1 0 ∘ i₁) b := by
    change i₀ a = chordFlow R 1 0 (i₁ b)
    rw [← hab, chordFlow_trans R hform.isNondegenerate, chordFlow_self]
  obtain ⟨ψ, Q, hx, hzero, _, _, _, _, _, γ, hγ, _, hdec⟩ :=
    Native.Slice.Block.exists_common_tailC1_chart_atTop hform hcomp hnd.1
      (chordFlowReverse_lagrangianEmbedding R hform hnd.2.1 1) hcorner
      (chordFlowReverse_tangent_isCompl R hform hnd a b hab)
  refine ⟨ψ, ha ▸ hx, ha ▸ hzero, γ, hγ, fun A hflow input output hin u hcr rate hr hrg ↦ ?_⟩
  have hs : ContMDiffOn Hₛ I 3 (v u) S := by
    rw [← closedStrip_eq_stripProduct]
    exact ((chordFlowStraightenedStrip hform u).smooth).of_le (by simp)
  obtain ⟨hl, hu⟩ := chordFlowStraightened_both_boundary A hform u
  have hrange : range (chordFlow A 1 0 ∘ i₁) = range (chordFlow R 1 0 ∘ i₁) := by rw [hflow]
  rw [hrange] at hu
  have hlim := chordFlowStraightened_tendsto_end hform u false
  exact hdec (v u) hs hcr hl hu
    (by simpa only [Bool.false_eq_true, ite_false, hin, ← ha] using hlim)
    (chordFlowStraightened_area_integrable hform u) rate hr hrg

/-- The negative-end version: chart and rate interval chosen at a chord of `R`, estimate for every
actual strip with that output point of every datum with the same chord flow. -/
theorem exists_sameFlow_commonOutputTailC1 (hcomp : form.Compatible J)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      R hform.isNondegenerate i₀ i₁ (chordFlow R 0))
    (g : HamiltonianChord R (range i₀) (range i₁)) :
    ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates (Module.finrank ℝ F₁)) M
        (BoundaryCoordinates (Module.finrank ℝ F₁)) ∞,
      g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
      ∃ γ > (0 : ℝ), ∀ (A : StripData form), chordFlow A = chordFlow R →
        ∀ (input output : HamiltonianChord A (range i₀) (range i₁)),
          output.val chordStart = g.val chordStart →
          ∀ u : Strip A input output,
            (∀ᶠ s : ℝ in atBot, ∀ t ∈ T,
              mfderivWithin Hₛ I (v u) S (s, t) (0, 1) =
                J ((v u) (s, t)) (mfderivWithin Hₛ I (v u) S (s, t) (1, 0))) →
            ∀ rate : ℝ, 0 < rate → rate < γ →
              ∃ C > (0 : ℝ), ∀ᶠ s : ℝ in atBot, ∀ t ∈ T, (v u) (s, t) ∈ ψ.source ∧
                ‖ψ ((v u) (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ (v u)) S (s, t)‖ ≤
                  C * Real.exp (rate * s) := by
  obtain ⟨a, ha⟩ := g.property.1
  obtain ⟨b, hb⟩ := g.property.2.1
  have hab : chordFlow R 0 1 (i₀ a) = i₁ b := by
    rw [ha, hb]
    exact chord_eq_flow R hform.isNondegenerate g chordFinish
  have hcorner : i₀ a = (chordFlow R 1 0 ∘ i₁) b := by
    change i₀ a = chordFlow R 1 0 (i₁ b)
    rw [← hab, chordFlow_trans R hform.isNondegenerate, chordFlow_self]
  obtain ⟨ψ, Q, hx, hzero, _, _, _, _, _, γ, hγ, _, hdec⟩ :=
    Native.Slice.Block.exists_common_tailC1_chart_atBot hform hcomp hnd.1
      (chordFlowReverse_lagrangianEmbedding R hform hnd.2.1 1) hcorner
      (chordFlowReverse_tangent_isCompl R hform hnd a b hab)
  refine ⟨ψ, (hcorner.symm.trans ha) ▸ hx, (hcorner.symm.trans ha) ▸ hzero, γ, hγ,
    fun A hflow input output hout u hcr rate hr hrg ↦ ?_⟩
  have hs : ContMDiffOn Hₛ I 3 (v u) S := by
    rw [← closedStrip_eq_stripProduct]
    exact ((chordFlowStraightenedStrip hform u).smooth).of_le (by simp)
  obtain ⟨hl, hu⟩ := chordFlowStraightened_both_boundary A hform u
  have hrange : range (chordFlow A 1 0 ∘ i₁) = range (chordFlow R 1 0 ∘ i₁) := by rw [hflow]
  rw [hrange] at hu
  have hlim := chordFlowStraightened_tendsto_end hform u true
  exact hdec (v u) hs hcr hl hu
    (by simpa only [ite_true, hout, ← hcorner, ← ha] using hlim)
    (chordFlowStraightened_area_integrable hform u) rate hr hrg

end SameFlow

section MixedStage

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "W" => BoundaryCoordinates (Module.finrank ℝ (V → Fin 3 → ℝ))
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Sq" => Set.prod (univ : Set ℝ) Width
local notation "tail" b => (ite (b = true) (atBot : Filter ℝ) atTop)
local notation "v" u => stripMap (Strip.map (chordFlowStraightenedStrip hσ u))
local notation "ND" A:max stage:max => NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
  A hω (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow A 0)

include G φ in
private theorem vertex_stage_finrank_eq (stage : Finset E) :
    Module.finrank ℝ (V → Fin 3 → ℝ) =
      Module.finrank ℝ ((stage → EuclideanSpace ℝ (Fin 2)) ×
        (StageEquatorDart stage → EuclideanSpace ℝ (Fin 1))) := by
  have h₁ := vertexStage_complementary_dimensions G φ stage
  have h₂ := nativeStage_half_dimension stage
  omega

/-- One C¹ rate bound for the whole compatible core. The bound is chosen from the reference height
datum alone, before any datum `A`; every `A` with the same Hamiltonian and round neighbourhoods of
its chord graphs gets, at every chord and end, a chart centred at the chord in which every actual
strip with that end has C¹ decay at every rate below the bound. -/
theorem exists_mixedStageCompatibleCore_memberUniform_C1 (axes : D → Vec3)
    (hnd : ∀ stage : Finset E, ND (mixedStageRoundData axes) stage)
    (hfinite : ∀ stage : Finset E, Finite (mixedStageChord G (mixedStageRoundData axes) stage)) :
    ∃ γ > (0 : ℝ), ∀ (A : StripData σ), A.hamiltonian = (mixedStageRoundData axes).hamiltonian →
      (∀ stage, MixedStageCompatibleCoreRoundEnds G A stage) →
      ∀ (stage : Finset E) (g : mixedStageChord G A stage) (out : Bool),
        ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) Pt W ∞,
          g.val chordStart ∈ ψ.source ∧ ψ (g.val chordStart) = 0 ∧
          ∀ (other : mixedStageChord G A stage)
            (u : Strip A (if out then other else g) (if out then g else other))
            (rate : ℝ), 0 < rate → rate < γ →
            ∃ C > (0 : ℝ), ∀ᶠ x in tail out, ∀ t ∈ Width,
              (v u) (x, t) ∈ ψ.source ∧ ‖ψ ((v u) (x, t))‖ +
                ‖fderivWithin ℝ (ψ ∘ (v u)) Sq (x, t)‖ ≤ C * Real.exp (-rate * |x|) := by
  classical
  have hcomp := Native.Slice.Block.productStructure_compatible D
  have hRef (stage : Finset E) (g₀ : mixedStageChord G (mixedStageRoundData axes) stage)
      (out : Bool) :
      ∃ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) Pt W ∞,
        g₀.val chordStart ∈ ψ.source ∧ ψ (g₀.val chordStart) = 0 ∧
        ∃ γ > (0 : ℝ), ∀ (A : StripData σ),
          A.hamiltonian = (mixedStageRoundData axes).hamiltonian →
          MixedStageCompatibleCoreRoundEnds G A stage →
          ∀ (g other : mixedStageChord G A stage), g.val = g₀.val →
          ∀ (u : Strip A (if out then other else g) (if out then g else other))
            (rate : ℝ), 0 < rate → rate < γ →
            ∃ C > (0 : ℝ), ∀ᶠ x in tail out, ∀ t ∈ Width,
              (v u) (x, t) ∈ ψ.source ∧ ‖ψ ((v u) (x, t))‖ +
                ‖fderivWithin ℝ (ψ ∘ (v u)) Sq (x, t)‖ ≤ C * Real.exp (-rate * |x|) := by
    have hA := range_vertexBraneParam G φ
    have hB := range_nativeStageParam stage
    have hdim := vertex_stage_finrank_eq G φ stage
    cases out
    · have hc := exists_sameFlow_commonInputTailC1 (mixedStageRoundData axes) hσ hcomp (hnd stage)
      rw [hA, hB] at hc
      obtain ⟨ψ, hx, hzero, γ, hγ, hbound⟩ := hc g₀
      refine ⟨ψ, hx, hzero, γ, hγ, fun A hH hRound g other hg u rate hr hrg ↦ ?_⟩
      obtain ⟨C, hC, hb⟩ := hbound A (mixedStageCompatibleCore_chordFlow_eq axes hH) g other
        (congrArg (fun x ↦ x chordStart) hg) u
        (mixedStageCompatibleCore_round_tail_cr G axes hH hRound u false) rate hr hrg
      refine ⟨C, hC, ?_⟩
      filter_upwards [hb, eventually_ge_atTop (0 : ℝ)] with s hs hnon t ht
      simpa only [abs_of_nonneg hnon] using hs t ht
    · have hc := exists_sameFlow_commonOutputTailC1 (mixedStageRoundData axes) hσ hcomp (hnd stage)
      rw [← hdim, hA, hB] at hc
      obtain ⟨ψ, hx, hzero, γ, hγ, hbound⟩ := hc g₀
      refine ⟨ψ, hx, hzero, γ, hγ, fun A hH hRound g other hg u rate hr hrg ↦ ?_⟩
      obtain ⟨C, hC, hb⟩ := hbound A (mixedStageCompatibleCore_chordFlow_eq axes hH) other g
        (congrArg (fun x ↦ x chordStart) hg) u
        (mixedStageCompatibleCore_round_tail_cr G axes hH hRound u true) rate hr hrg
      refine ⟨C, hC, ?_⟩
      filter_upwards [hb, eventually_le_atBot (0 : ℝ)] with s hs hnon t ht
      simpa only [abs_of_nonpos hnon, neg_mul_neg] using hs t ht
  choose ψ hx hzero γ hγ hP using hRef
  let toRef (A : StripData σ) (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
      (stage : Finset E) (g : mixedStageChord G A stage) :
      mixedStageChord G (mixedStageRoundData axes) stage :=
    ⟨g.val, by
      obtain ⟨h₀, h₁, hs, hv⟩ := g.property
      refine ⟨h₀, h₁, hs, fun t ht ↦ ?_⟩
      simpa only [hH] using hv t ht⟩
  let : ∀ stage : Finset E, Finite (mixedStageChord G (mixedStageRoundData axes) stage) := hfinite
  let : ∀ stage : Finset E, Fintype (mixedStageChord G (mixedStageRoundData axes) stage) :=
    fun _ ↦ Fintype.ofFinite _
  let Q := Σ stage : Finset E, mixedStageChord G (mixedStageRoundData axes) stage × Bool
  let : Fintype Q := inferInstance
  let α : Q → ℝ := fun q ↦ γ q.1 q.2.1 q.2.2
  by_cases h : (Finset.univ : Finset Q).Nonempty
  · refine ⟨Finset.univ.inf' h α, (Finset.lt_inf'_iff h).2 fun q _ ↦ hγ q.1 q.2.1 q.2.2, ?_⟩
    intro A hH hRound stage g out
    let g₀ := toRef A hH stage g
    refine ⟨ψ stage g₀ out, hx stage g₀ out, hzero stage g₀ out, fun other u rate hr hrg ↦ ?_⟩
    exact hP stage g₀ out A hH (hRound stage) g other rfl u rate hr
      (hrg.trans_le (Finset.inf'_le α (Finset.mem_univ (⟨stage, g₀, out⟩ : Q))))
  · refine ⟨1, one_pos, fun A hH _ stage g out ↦ ?_⟩
    exact (h ⟨⟨stage, toRef A hH stage g, out⟩, Finset.mem_univ _⟩).elim

end MixedStage

end JainFirst.Unconditional.SelectedWeight
