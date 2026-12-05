module

public import JainFirst.Pairwise.OrdinaryStageBaseEndFrame
public import JainFirst.Floer.V4.PairExistence.ChordEndInitialFrameChoice
import Mathlib.Algebra.Order.Field.Pi
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all TauCeti.Geometry.Manifold.RegularValue.Level
import all JainFirst.Pairwise.TrineLabelManifolds
import all JainFirst.Pairwise.TrineArcLabels

/-! On original empty-stage endpoints, sum the squared norms in the
accepted local end frames. This preserves a gap above the already
accepted weight, without asserting an inequality in the dart sup norm. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.OrdinaryStageBase

open Floer Floer.V4 TrineAmbient TrineReindex NativeTrineWeights NativeInterface.V2
open JainFirst.Unconditional.PSS GraphCoefficients JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (D : V → StripData trineProductForm)

local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ
local notation "W" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((EuclideanSpace ℝ (Fin 2)) ×
  ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))))
local notation "B" => trineArcBrane
set_option quotPrecheck false in
local notation "hσ" => (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
local notation "A" => vertexProductStripData G φ D

/-- At each original base endpoint pair, the actual straightened end
operator has a coercive gap strictly above the retained local weight in
the summed squared norms of the accepted local frames. The original
trace spaces and Hamiltonian flow are not replaced. -/
theorem exists_baseStage_summed_block_end_gap
    (a : V → TrineLevel) (b : NativeStageCarrier (∅ : Finset E))
    (hmatch : chordFlow A 0 1 (vertexBraneParam G φ a) = nativeStageParam ∅ b)
    {δ : ℝ} (hδ : 0 < δ)
    (hLocal : ∀ v (c : HamiltonianChord (D v) globalTrine globalEquators),
      ∃ g > δ, EndSpectralRealization (D v) (B false) (B true) (chordFlow (D v) 0) c g) :
    let x := vertexBraneParam G φ a
    let J := chordFlowPulledStructure A hσ x
    ∃ (R : V → Z ≃L[ℝ] Z) (gap : ℝ), δ < gap ∧
      (∀ w : W, (∀ v, R v (vertexEndRead G φ v w) = 0) → w = 0) ∧
      ∀ w : ℝ → W, ContDiffOn ℝ 1 w (Icc 0 1) →
        w 0 ∈ baseLowerFlowPlane G φ a → w 1 ∈ baseUpperFlowPlane G φ D x b →
        gap ^ 2 * (∑ v, ∫ t in Icc (0 : ℝ) 1, ‖R v (vertexEndRead G φ v (w t))‖ ^ 2) ≤
          ∑ v, ∫ t in Icc (0 : ℝ) 1,
            ‖R v (vertexEndRead G φ v (asymptoticOperator J (fun _ ↦ 0) w t))‖ ^ 2 := by
  classical
  intro x J
  let a' (v : V) : (B false).carrier := a v
  let b' (v : V) : (B true).carrier := baseStageTrineUpper G φ b v
  have ha (v : V) : toTuple (blockRestrict e v x) = (B false).embedding (a' v) := by
    change toTuple (fun i ↦ vertexBraneParam G φ a (e ⟨v,i⟩)) = (a v).val
    exact (congrArg toTuple (funext fun i ↦ vertexBraneParam_apply G φ a v i)).trans (toTuple_toPi _)
  have he (v : V) : chordFlow (D v) 0 1 ((B false).embedding (a' v)) =
      (B true).embedding (b' v) := by
    rw [← ha v, ← vertexProduct_chordFlow_tuple G φ D 0 1 x v, hmatch]
    rfl
  let c (v : V) : HamiltonianChord (D v) globalTrine globalEquators :=
    chordOfInitialPoint (D v) ambientForm_nondegenerate
      ⟨(B false).embedding (a' v), (a' v).property, by
        change chordFlow (D v) 0 1 ((B false).embedding (a' v)) ∈ globalEquators
        rw [he v]
        exact (b' v).property⟩
  have hStart (v : V) : (B false).embedding (a' v) = (c v).val chordStart := by
    simp [c, chordOfInitialPoint]
  have hFinish (v : V) : (B true).embedding (b' v) = (c v).val chordFinish := (he v).symm
  choose g hg hcert using fun v ↦ hLocal v (c v)
  choose R K L U hJ hL hU hGap using fun v ↦
    exists_initialFrameChoice_of_endSpectralRealization (D v) ambientForm_nondegenerate
      (B false) (B true) (c v) (trineArcBrane_isSmoothEmbedding false).isEmbedding.injective
      (trineArcBrane_isSmoothEmbedding true).isEmbedding.injective
      (a' v) (b' v) (hStart v) (hFinish v) (hcert v)
  obtain ⟨η,hη,hηg⟩ := Pi.exists_forall_pos_add_lt (x := fun _ : V ↦ δ) hg
  let P (v : V) := (R v).toContinuousLinearMap.comp (vertexEndRead G φ v)
  let A₀ v := asymptoticOperator (K v) (fun _ ↦ 0)
  refine ⟨R,δ + η, lt_add_of_pos_right δ hη, ?_, ?_⟩
  · intro w hw
    funext d
    obtain ⟨⟨v,i⟩,rfl⟩ := (e).surjective d
    have hh := (R v).injective ((hw v).trans (map_zero (R v)).symm)
    change (w (e ⟨v,0⟩),(w (e ⟨v,1⟩),w (e ⟨v,2⟩))) = 0 at hh
    fin_cases i
    · exact congrArg Prod.fst hh
    · exact congrArg (fun z ↦ z.2.1) hh
    · exact congrArg (fun z ↦ z.2.2) hh
  · intro w hw h₀ h₁
    have hPL (v : V) : MapsTo (P v) (baseLowerFlowPlane G φ a) (L v) := by
      intro z hz
      exact hL v (vertexEndRead_mapsTo_baseLowerFlowPlane G φ a v hz)
    have hPU (v : V) : MapsTo (P v) (baseUpperFlowPlane G φ D x b) (U v) := by
      intro z hz
      have hh := vertexEndRead_mapsTo_baseUpperFlowPlane G φ D x b v hz
      have hs : toTuple (blockRestrict e v x) = (c v).val chordStart := (ha v).trans (hStart v)
      change vertexEndRead G φ v z ∈
        (mfderiv (B true).model _ (B true).embedding (b' v)).range.map
          (chordFlowTangentTransport (D v) ambientForm_nondegenerate
            (toTuple (blockRestrict e v x)) 1).symm.toLinearMap at hh
      rw [hs] at hh
      exact hU v hh
    have hSplit (v : V) (q : ℝ → W) (hq : ContDiffOn ℝ 1 q (Icc 0 1))
        (_ : q 0 ∈ baseLowerFlowPlane G φ a) (_ : q 1 ∈ baseUpperFlowPlane G φ D x b)
        (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        P v (asymptoticOperator J (fun _ ↦ 0) q t) = A₀ v (P v ∘ q) t := by
      have hh (z : W) : P v (J t z) = K v t (P v z) := by
        change R v (vertexEndRead G φ v (chordFlowPulledStructure A hσ x t z)) = _
        rw [vertexEndRead_chordFlowPulledStructure]
        rw [ha v, hStart v]
        exact hJ v t (Ioo_subset_Icc_self ht) _
      exact asymptoticOperator_block_apply (P v) J (K v) (fun _ ↦ 0) (fun _ ↦ 0) q t
        ((hq.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds ht.1 ht.2)) hh
        (by intro z; simp)
    exact sum_block_end_norm_sq_le_of_Ioo P A₀ L U g hGap hPL hPU hSplit
      (add_nonneg hδ.le hη.le) (fun v ↦ (hηg v).le) w hw h₀ h₁

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.exists_baseStage_summed_block_end_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.exists_baseStage_summed_block_end_gap
