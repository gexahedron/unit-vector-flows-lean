module

public import JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
public import JainFirst.Pairwise.StageBraneGeometry
public import JainFirst.Pairwise.TrineProductReindex
public import JainFirst.Pairwise.TrineArcLabels
public import JainFirst.Pairwise.TrineGlobalCoefficients
public import JainFirst.Unconditional.PSS.NarySplitVertex
public import JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians

/-! The two literal physical trace maps of the empty stage, read in the
original vertex numbering. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.OrdinaryStageBase

open Floer Floer.V4 TrineReindex NativeTrineWeights TrineAmbient
open JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V E : Type} [Fintype V] [Fintype E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ Iₜ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ

/-- At the actual lower boundary inclusion, reading a block on tangent
vectors is exactly the derivative of the native local trine inclusion. -/
theorem base_vertex_trace_mfderiv_tuple (p : V → TrineLevel) (v : V)
    (w : TangentSpace Iᵥ p) :
    let a := fun i : Fin 3 ↦ mfderiv Iᵥ Iₛ (vertexBraneParam G φ) p w (e ⟨v,i⟩)
    mfderiv Iₜ I₃ (Subtype.val : TrineLevel → TrineProduct) (p v) (w v) =
      (a 0,(a 1,a 2)) := by
  let j := vertexBraneParam G φ
  let read := toTuple ∘ blockRestrict e v
  let ρ (b : V → TrineLevel) := b v
  let i₀ : TrineLevel → TrineProduct := Subtype.val
  have he : read ∘ j = i₀ ∘ ρ := by
    funext b
    change toTuple (fun i ↦ vertexBraneParam G φ b (e ⟨v,i⟩)) = (b v).val
    have hex (i : Fin 3) : vertexBraneParam G φ b (e ⟨v,i⟩) =
        trineLevelCoordinate (b v) i := vertexBraneParam_apply G φ b v i
    calc
      _ = toTuple (toPi (b v).val) := congrArg toTuple (funext hex)
      _ = _ := toTuple_toPi _
  have hblock := contMDiff_blockRestrict e v
  have hread := contMDiff_toTuple.comp hblock
  have hρ : ContMDiff Iᵥ Iₜ ∞ ρ := contMDiff_apply
  have hi := isLagrangianEmbedding_trineLevel.isImmersion.contMDiff
  have hleft := mfderiv_comp_apply p (hread.mdifferentiableAt (by simp))
    ((contMDiff_vertexBraneParam G φ).mdifferentiableAt (by simp)) w
  have hright := mfderiv_comp_apply p (hi.mdifferentiableAt (by simp))
    (hρ.mdifferentiableAt (by simp)) w
  change mfderiv Iᵥ I₃ (read ∘ j) p w = _ at hleft
  change mfderiv Iᵥ I₃ (i₀ ∘ ρ) p w = _ at hright
  rw [he, hright] at hleft
  change mfderiv Iₜ I₃ i₀ (p v) (mfderiv Iᵥ Iₜ ρ p w) =
    mfderiv Iₛ I₃ read (j p) (mfderiv Iᵥ Iₛ j p w) at hleft
  rw [show mfderiv Iᵥ Iₜ ρ p w = w v by exact DFunLike.congr_fun (TauCeti.mfderiv_apply (I := fun _ : V ↦ Iₜ) v p) w] at hleft
  change _ = mfderiv Iₛ I₃ (toTuple ∘ blockRestrict e v) (j p) (mfderiv Iᵥ Iₛ j p w) at hleft
  rw [mfderiv_comp_apply _ (contMDiff_toTuple.mdifferentiableAt (by simp))
    (hblock.mdifferentiableAt (by simp))] at hleft
  have hb := mfderiv_blockRestrict_apply e v (j p) (mfderiv Iᵥ Iₛ j p w)
  rw [hb, toTuple_derivative] at hleft
  exact hleft

variable [DecidableEq E]

/-- At the actual empty-stage upper boundary, each original tangent
coordinate is the tangent of its embedded round circle. -/
theorem base_stage_trace_mfderiv_dart (p : NativeStageCarrier (∅ : Finset E))
    (w : TangentSpace (nativeStageModel (∅ : Finset E)) p) (d : Dart E) :
    mfderiv (nativeStageModel (∅ : Finset E)) Iₛ (nativeStageParam ∅) p w d =
      mfderiv (𝓡 1) (𝓡 2) equatorBraneParam (p.2 ⟨d, by simp⟩) (w.2 ⟨d, by simp⟩) := by
  let s : Finset E := ∅
  let d' : StageEquatorDart s := ⟨d, by simp [s]⟩
  let ev : NativeStageCarrier s → Circle := fun q ↦ q.2 d'
  have he : (fun x : Dart E → UnitSphere ↦ x d) ∘ nativeStageParam s = equatorBraneParam ∘ ev := by
    funext q
    simp [nativeStageParam, Function.comp_apply, s, ev, d']
  have hf := (contMDiff_nativeStageParam s).mdifferentiableAt (by simp) (x := p)
  change mfderiv (nativeStageModel s) Iₛ (nativeStageParam s) p w d =
    mfderiv (𝓡 1) (𝓡 2) equatorBraneParam (p.2 d') (w.2 d')
  rw [← mfderiv_sphereComponent hf d w, he]
  have hd : HasMFDerivAt (nativeStageModel s) (𝓡 1) ev p
      ((ContinuousLinearMap.proj d').comp (ContinuousLinearMap.snd ℝ _ _)) :=
    (TauCeti.hasMFDerivAt_apply (I := fun _ : StageEquatorDart s ↦ 𝓡 1) d' p.2).comp
      p (hasMFDerivAt_snd (I := sphereProductModel (↑s : Type))
        (I' := ModelWithCorners.pi fun _ : StageEquatorDart s ↦ 𝓡 1) p)
  have h := mfderiv_comp_apply p (contMDiff_equatorBraneParam.mdifferentiableAt (by simp)
    (x := ev p)) hd.mdifferentiableAt w
  rw [hd.mfderiv] at h
  exact h

local notation "B" => trineArcBrane

/-- The actual upper base-stage point read in the literal local upper brane. -/
def baseStageTrineUpper (p : NativeStageCarrier (∅ : Finset E)) (v : V) : (B true).carrier :=
  ⟨toTuple (blockRestrict e v (nativeStageParam ∅ p)), by
    change toTuple (blockRestrict e v (nativeStageParam ∅ p)) ∈ globalEquators
    rw [globalEquators_eq_nativeLabels, toTuple_mem_nativeLabels]
    have hh : nativeStageParam (∅ : Finset E) p ∈ edgeStage (∅ : Finset E) := by
      rw [← range_nativeStageParam]
      exact mem_range_self p
    intro i
    let d := e ⟨v,i⟩
    have hi : ∀ b : Bool, (nativeStageParam (∅ : Finset E) p (d.1,b) : Vec3) 2 = 0 := by
      simpa [edgeStage] using hh d.1
    exact hi d.2⟩

/-- Reading the upper brane into the exact local circle atlas is smooth. -/
theorem contMDiff_baseStageTrineUpper (v : V) :
    ContMDiff (nativeStageModel (∅ : Finset E)) (B true).model ∞
      (fun p ↦ baseStageTrineUpper G φ p v) :=
  (trineArcBrane_isSmoothEmbedding true).contMDiff_iff_comp.2
    ((contMDiff_toTuple.comp (contMDiff_blockRestrict e v)).comp (contMDiff_nativeStageParam ∅))

/-- The derivative of the native upper inclusion, on each original block,
is in the actual local upper trace plane, expressed by its original map. -/
theorem base_stage_trace_mfderiv_tuple (p : NativeStageCarrier (∅ : Finset E)) (v : V)
    (w : TangentSpace (nativeStageModel (∅ : Finset E)) p) :
    let a := fun i : Fin 3 ↦ mfderiv (nativeStageModel (∅ : Finset E)) Iₛ
      (nativeStageParam ∅) p w (e ⟨v,i⟩)
    mfderiv (B true).model I₃ (B true).embedding (baseStageTrineUpper G φ p v)
      (mfderiv (nativeStageModel (∅ : Finset E)) (B true).model
        (fun q ↦ baseStageTrineUpper G φ q v) p w) = (a 0,(a 1,a 2)) := by
  let j := nativeStageParam (∅ : Finset E)
  let r := toTuple ∘ blockRestrict e v
  let p' := fun q ↦ baseStageTrineUpper G φ q v
  let I₁ := nativeStageModel (∅ : Finset E)
  have he : (B true).embedding ∘ p' = r ∘ j := rfl
  have hr := contMDiff_toTuple.comp (contMDiff_blockRestrict e v)
  have hleft := mfderiv_comp_apply p
    ((trineArcBrane_isSmoothEmbedding true).contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_baseStageTrineUpper G φ v).mdifferentiableAt (by simp)) w
  have hright := mfderiv_comp_apply p (hr.mdifferentiableAt (by simp))
    ((contMDiff_nativeStageParam (∅ : Finset E)).mdifferentiableAt (by simp)) w
  change mfderiv I₁ I₃ ((B true).embedding ∘ p') p w = _ at hleft
  change mfderiv I₁ I₃ (r ∘ j) p w = _ at hright
  rw [he, hright] at hleft
  change mfderiv Iₛ I₃ (toTuple ∘ blockRestrict e v) (j p) (mfderiv I₁ Iₛ j p w) = _ at hleft
  rw [mfderiv_comp_apply _ (contMDiff_toTuple.mdifferentiableAt (by simp))
    ((contMDiff_blockRestrict e v).mdifferentiableAt (by simp))] at hleft
  have hb := mfderiv_blockRestrict_apply e v (j p) (mfderiv I₁ Iₛ j p w)
  rw [hb, toTuple_derivative] at hleft
  exact hleft.symm

/-- If the two original trace spaces are read exactly by independent
blocks, complementary local traces yield complementary original traces.
This does not use or change any norm on the tangent spaces. -/
theorem isCompl_of_exact_trace_blocks {ι W : Type} [AddCommGroup W] [Module ℝ W]
    {T : ι → Type} [∀ i, AddCommGroup (T i)] [∀ i, Module ℝ (T i)]
    (r : W ≃ₗ[ℝ] (∀ i, T i)) {L U : Submodule ℝ W}
    (l u : ∀ i, Submodule ℝ (T i))
    (hL : ∀ w, w ∈ L ↔ ∀ i, r w i ∈ l i)
    (hU : ∀ w, w ∈ U ↔ ∀ i, r w i ∈ u i)
    (h : ∀ i, IsCompl (l i) (u i)) : IsCompl L U := by
  classical
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 ?_⟩
  · intro w hwL hwU
    apply r.injective
    rw [map_zero]
    funext i
    exact Submodule.disjoint_def.1 (h i).disjoint _ ((hL w).1 hwL i) ((hU w).1 hwU i)
  · apply eq_top_iff.2
    intro w _
    have hb (i : ι) : ∃ a : l i, ∃ b : u i, (a : T i) + b = r w i := by
      obtain ⟨a,b,hab,_⟩ := Submodule.existsUnique_add_of_isCompl (h i) (r w i)
      exact ⟨a,b,hab⟩
    choose a b hab using hb
    let x := r.symm (fun i ↦ (a i : T i))
    let y := r.symm (fun i ↦ (b i : T i))
    have hx : x ∈ L := (hL x).2 fun i ↦ by
      simpa only [x, r.apply_symm_apply] using (a i).property
    have hy : y ∈ U := (hU y).2 fun i ↦ by
      simpa only [y, r.apply_symm_apply] using (b i).property
    have he : x + y = w := by
      apply r.injective
      rw [map_add]
      funext i
      simpa only [Pi.add_apply, x, y, r.apply_symm_apply] using hab i
    exact he ▸ Submodule.add_mem_sup hx hy

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.base_vertex_trace_mfderiv_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.base_vertex_trace_mfderiv_tuple

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.base_stage_trace_mfderiv_dart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.base_stage_trace_mfderiv_dart

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.contMDiff_baseStageTrineUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.contMDiff_baseStageTrineUpper

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.base_stage_trace_mfderiv_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.base_stage_trace_mfderiv_tuple

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.isCompl_of_exact_trace_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.isCompl_of_exact_trace_blocks
