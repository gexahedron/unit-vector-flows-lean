module

public import JainFirst.Pairwise.OrdinaryStageBaseEndDifferential
public import JainFirst.Pairwise.GraphVertexProductFlow
public import JainFirst.Pairwise.OrdinaryStageBaseEndTraces
public import JainFirst.Pairwise.TrineHeightStationaryPlanes
public import JainFirst.Floer.V4.PairExistence.PairExistence
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.V4.Cards.GeneratorsNondegenerate
import all JainFirst.Floer.V4.Cards.Generators2Tangents
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.Pairwise.TrineLabelManifolds
import all JainFirst.Pairwise.TrineArcLabels
import all TauCeti.Geometry.Manifold.RegularValue.Level
import all JainFirst.NativeInterface.V2.Application

/-! Local height-chord transversality forces transversality of the actual
empty-stage endpoints. The graph remains in its physical dart indexing
and both literal embeddings and the existing time-one flow are retained. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.OrdinaryStageBase

open Floer Floer.V4 TrineAmbient TrineReindex NativeTrineWeights NativeInterface.V2
open JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (P : StripData (sphereProductForm (Dart E))) (D : StripData trineProductForm) (ε : ℝ)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ Iₜ)
local notation "IU" => nativeStageModel (∅ : Finset E)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ
local notation "B" => trineArcBrane
set_option quotPrecheck false in
local notation "hσ" => (sphereProductForm_isSymplectic (Dart E)).isNondegenerate

/-- All the literal original empty-stage chords are nondegenerate. -/
theorem baseStage_nondegeneratePair_of_split_flow
    (hH : ∀ t x, D.hamiltonian (t,x) = firstSphereHeightHamiltonian ε x)
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hFlow : ∀ x (v : V), toTuple (blockRestrict e v (chordFlow P 0 1 x)) =
      chordFlow D 0 1 (toTuple (blockRestrict e v x))) :
    NondegeneratePair (I₀ := Iᵥ) (I₁ := IU) P hσ
      (vertexBraneParam G φ) (nativeStageParam ∅) (chordFlow P 0) := by
  let j₀ := vertexBraneParam G φ
  let j₁ := nativeStageParam (∅ : Finset E)
  have hL₀ : (hσ).IsLagrangianEmbedding Iᵥ j₀ :=
    graphLagrangianObligation G φ Floer.V2.Label.vertex
  have hL₁ := nativeStageParam_isLagrangianEmbedding (∅ : Finset E)
  have hDim₀ := decoratedBraneParam_half_dimension G φ Floer.V2.Label.vertex
  have hDim₁ := nativeStage_half_dimension (∅ : Finset E)
  change 2 * Module.finrank ℝ (V → Fin 3 → ℝ) =
    Module.finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) at hDim₀
  refine nondegeneratePair_chordFlow P hσ j₀ j₁ hL₀ hL₁ (by omega) ?_
  apply (nondegenerateChordEndpoints_iff_disjoint P hσ j₀ j₁
    (hL₀.isImmersion.contMDiff.mdifferentiable (by simp))
    (hL₁.isImmersion.contMDiff.mdifferentiable (by simp))
    (hL₀.isImmersion.mfderiv_injective (by simp))
    (hL₁.isImmersion.mfderiv_injective (by simp))).2
  rintro ⟨a,b⟩ hab
  change chordFlow P 0 1 (j₀ a) = j₁ b at hab
  apply Submodule.disjoint_def.2
  rintro z ⟨x,hx⟩ ⟨y,hy⟩
  let w := mfderiv Iᵥ Iₛ j₀ a x
  change mfderiv Iₛ Iₛ (chordFlow P 0 1) (j₀ a) w = z at hx
  change mfderiv IU Iₛ j₁ b y = z at hy
  have hBlock (v : V) :
      (z (e ⟨v,0⟩),(z (e ⟨v,1⟩),z (e ⟨v,2⟩))) = 0 := by
    let a' : (B false).carrier := a v
    let b' := baseStageTrineUpper G φ b v
    have hread :
        toTuple (blockRestrict e v (j₀ a)) = (B false).embedding a' := by
      change toTuple (fun i ↦ vertexBraneParam G φ a (e ⟨v,i⟩)) = (a v).val
      exact (congrArg toTuple (funext fun i ↦ vertexBraneParam_apply G φ a v i)).trans (toTuple_toPi _)
    have hEnd : chordFlow D 0 1 ((B false).embedding a') =
        (B true).embedding b' := by
      rw [← hread, ← hFlow (j₀ a) v, hab]
      rfl
    let d := D
    let c : HamiltonianChord d globalTrine globalEquators :=
      chordOfInitialPoint d ambientForm_nondegenerate
        ⟨(B false).embedding a', a'.property, by
          change chordFlow d 0 1 ((B false).embedding a') ∈ globalEquators
          rw [hEnd]
          exact b'.property⟩
    have hc₀ : c.val chordStart = (B false).embedding a' := by simp [c, chordOfInitialPoint]
    have hc₁ : c.val chordFinish = (B true).embedding b' := hEnd
    let u : TangentSpace I₃ (c.val chordStart) :=
      (w (e ⟨v,0⟩),(w (e ⟨v,1⟩),w (e ⟨v,2⟩)))
    have hu : (B false).TangentAt (c.val chordStart) u := by
      rw [hc₀, tangentAt_iff_mem_tangent (B false)
        (trineArcBrane_isSmoothEmbedding false).isEmbedding.injective a' rfl]
      exact ⟨x v, base_vertex_trace_mfderiv_tuple G φ a v x⟩
    have hf := base_chordFlow_mfderiv_tuple G φ P D 0 1 (j₀ a) v (fun x ↦ hFlow x v) w
    change mfderiv I₃ I₃ (chordFlow d 0 1) (toTuple (blockRestrict e v (j₀ a))) u =
      ((mfderiv Iₛ Iₛ (chordFlow P 0 1) (j₀ a) w) (e ⟨v,0⟩),
        (mfderiv Iₛ Iₛ (chordFlow P 0 1) (j₀ a) w) (e ⟨v,1⟩),
        (mfderiv Iₛ Iₛ (chordFlow P 0 1) (j₀ a) w) (e ⟨v,2⟩)) at hf
    rw [hread, hx] at hf
    have hu₁ : (B true).TangentAt (c.val chordFinish)
        (mfderiv I₃ I₃ (chordFlow d 0 1) (c.val chordStart) u) := by
      rw [hc₀, hc₁, hf, tangentAt_iff_mem_tangent (B true)
        (trineArcBrane_isSmoothEmbedding true).isEmbedding.injective b' rfl]
      have h := base_stage_trace_mfderiv_tuple G φ b v y
      change _ = ((mfderiv IU Iₛ j₁ b y) (e ⟨v,0⟩),
        (mfderiv IU Iₛ j₁ b y) (e ⟨v,1⟩), (mfderiv IU Iₛ j₁ b y) (e ⟨v,2⟩)) at h
      rw [hy] at h
      exact ⟨_,h⟩
    have hzero := prescribedHeightChord_nondegenerate d ε hH hε hπ
      c u hu hu₁
    exact hf.symm.trans (by rw [hzero, map_zero])
  funext k
  obtain ⟨⟨v,i⟩,rfl⟩ := (e).surjective k
  fin_cases i
  · exact congrArg Prod.fst (hBlock v)
  · exact congrArg (fun q ↦ q.2.1) (hBlock v)
  · exact congrArg (fun q ↦ q.2.2) (hBlock v)

/-- For the literal graph product of the selected local height datum,
the split-flow premise is automatic. This is the exact datum used at
the ordinary empty stage. -/
theorem vertexProduct_baseStage_nondegeneratePair
    (hH : ∀ t x, D.hamiltonian (t,x) = firstSphereHeightHamiltonian ε x)
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    let A := GraphCoefficients.vertexProductStripData G φ (fun _ ↦ D)
    NondegeneratePair (I₀ := Iᵥ) (I₁ := IU) A hσ
      (vertexBraneParam G φ) (nativeStageParam ∅) (chordFlow A 0) := by
  intro A
  exact baseStage_nondegeneratePair_of_split_flow G φ A D ε hH hε hπ
    (fun x v ↦ GraphCoefficients.vertexProduct_chordFlow_tuple G φ (fun _ ↦ D) 0 1 x v)

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStage_nondegeneratePair_of_split_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStage_nondegeneratePair_of_split_flow

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.vertexProduct_baseStage_nondegeneratePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.vertexProduct_baseStage_nondegeneratePair
