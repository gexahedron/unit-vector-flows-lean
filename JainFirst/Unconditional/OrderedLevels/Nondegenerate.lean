module

public import JainFirst.Unconditional.OrdinaryStage.Selection
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
public import JainFirst.Pairwise.OrdinaryStageBaseEndNondegenerate
public import JainFirst.Floer.V4.PairExistence.PairEndpointAdapter
import all JainFirst.NativeInterface.V2.Application

/-!
# Ordered principal levels, package P1: native nondegeneracy of every stage

`OrdinaryStage.StageNondegenerate G φ a F aL`: for every member `P` of the class of ordinary-stage families and
every stage `s`, the datum `P.data s` is natively nondegenerate on the literal pair (vertex brane, stage brane).
The three branches of the class are treated separately, from the fields of the same member (the case split of
`OrdinaryStage.chordFiniteness`):

* the empty stage is the literal vertex product of the selected local datum `F.data aL` (field `P.base`); its
  nondegeneracy is the base-stage product lemma `vertexProduct_baseStage_nondegeneratePair`;
* a height stage has literally the Hamiltonian of `mixedStageRoundData a` (field `P.height`), so its endpoint
  flow is the reference flow, which is nondegenerate by the generic-axes certificate `P.axes_generic`
  (`genericHeightAxes_nondegenerate`, transferred by `mixedStageCompatibleCore_nondegenerate`);
* the full stage with disjoint final supports has zero Hamiltonian (field `P.final_zero`): its actual flow is the
  identity on `[0, 1]` (`HamiltonianFlow.eq_id_of_zero`), so the time-one endpoint equation has no solution and
  transversality holds vacuously; the two branes are Lagrangian embeddings and the flow is the actual chord flow.

No hypothesis beyond the binders of the Prop is used.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.OrderedLevels

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
  {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}

local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))
local notation "ND" A:max stage:max => NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
  A hω (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow A 0)

/-- The protected empty stage of every member: the literal vertex product of the selected local datum is
natively nondegenerate (base-stage product lemma). -/
theorem stageNondegenerate_base (P : OrdinaryStageFamily G φ a F aL) :
    ND (P.data ∅) (∅ : Finset E) := by
  rw [P.base]
  exact OrdinaryStageBase.vertexProduct_baseStage_nondegeneratePair G φ (F.data aL) ε (F.height aL)
    P.local_pos P.local_lt_pi

/-- A height stage of every member: the same Hamiltonian as `mixedStageRoundData a`, whose endpoint flow is
nondegenerate by the generic-axes certificate of the member. -/
theorem stageNondegenerate_height (P : OrdinaryStageFamily G φ a F aL) {s : Finset E}
    (hs : HeightStage G s) : ND (P.data s) s :=
  mixedStageCompatibleCore_nondegenerate G φ a (P.height s hs) s
    (genericHeightAxes_nondegenerate G φ P.axes_generic s)

/-- The full stage with disjoint final supports: zero Hamiltonian, so the actual flow is the identity on
`[0, 1]`, the endpoint equation has no solution and transversality is vacuous. -/
theorem stageNondegenerate_final (P : OrdinaryStageFamily G φ a F aL) (hd : FinalDisjoint G) :
    ND (P.data Finset.univ) (Finset.univ : Finset E) := by
  have hFlow := hamiltonianFlow_chordFlow (P.data Finset.univ) hω
  refine ⟨graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex,
    nativeStageParam_isLagrangianEmbedding (Finset.univ : Finset E), hFlow, ?_⟩
  intro p q hpq
  exfalso
  have hid := hFlow.eq_id_of_zero _ (P.final_zero hd) (t := 1) ⟨zero_le_one, le_rfl⟩
    (vertexBraneParam G φ p)
  rw [hid] at hpq
  apply hd
  refine ⟨vertexBraneParam G φ p, ?_, ?_⟩
  · rw [← range_vertexBraneParam G φ]
    exact mem_range_self p
  · rw [← edgeStage_univ, ← range_nativeStageParam, hpq]
    exact mem_range_self q

variable (G φ a F aL)

/-- **Package P1.** Native nondegeneracy of every stage of every member of the class. -/
theorem stageNondegenerate : StageNondegenerate G φ a F aL := by
  intro P s
  by_cases h0 : s = ∅
  · subst h0
    exact stageNondegenerate_base P
  · by_cases hf : s = Finset.univ ∧ FinalDisjoint G
    · obtain ⟨rfl, hd⟩ := hf
      exact stageNondegenerate_final P hd
    · exact stageNondegenerate_height P ⟨h0, hf⟩

end JainFirst.Unconditional.OrderedLevels

/-- info: 'JainFirst.Unconditional.OrderedLevels.stageNondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrderedLevels.stageNondegenerate
