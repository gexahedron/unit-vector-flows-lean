module

public import JainFirst.Pairwise.TrineHeightStationaryPlanes
public import JainFirst.Pairwise.TrineReindexedData
public import JainFirst.Unconditional.PSS.NarySplitVertex

/-! The derivative of the original empty-stage Hamiltonian flow is
blockwise the derivative of the original local trine flow. No replacement
of the base datum, boundary labels, or chord weight is made. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.OrdinaryStageBase

open Floer Floer.V4 TrineAmbient TrineReindex NativeTrineWeights
open JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {V E : Type} [Fintype V] [Fintype E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (P : StripData (sphereProductForm (Dart E))) (D : StripData trineProductForm)

local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ
set_option quotPrecheck false in
local notation "hσ" => (sphereProductForm_isSymplectic (Dart E)).isNondegenerate

/-- Differentiate the literal empty-stage flow in the physical dart coordinates. -/
theorem base_chordFlow_mfderiv_block (r t : ℝ) (x : Dart E → UnitSphere) (v : V)
    (hFlow : ∀ x, blockRestrict e v (chordFlow P r t x) =
      chordFlow (piData D) r t (blockRestrict e v x))
    (w : TangentSpace Iₛ x) (i : Fin 3) :
    mfderiv Iₛ Iₛ (chordFlow P r t) x w (e ⟨v,i⟩) =
      mfderiv Iπ Iπ (chordFlow (piData D) r t) (blockRestrict e v x)
        (fun j ↦ w (e ⟨v,j⟩)) i := by
  let f := chordFlow P r t
  let g := chordFlow (piData D) r t
  let p := blockRestrict e v
  have he : p ∘ f = g ∘ p := funext hFlow
  have hf : MDifferentiableAt Iₛ Iₛ f x :=
    ((chordFlow_contMDiff P hσ).comp
      ((contMDiff_const (c := (r,t))).prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt Iπ Iπ g (p x) :=
    ((chordFlow_contMDiff (piData D) (sphereProductForm_isSymplectic (Fin 3)).isNondegenerate).comp
      ((contMDiff_const (c := (r,t))).prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have hp := contMDiff_blockRestrict e v
  have hl := mfderiv_comp_apply x (hp.mdifferentiableAt (by simp)) hf w
  have hr := mfderiv_comp_apply x hg (hp.mdifferentiableAt (by simp)) w
  rw [he, hr] at hl
  change _ = mfderiv Iₛ Iπ (blockRestrict e v) (f x) (mfderiv Iₛ Iₛ f x w) at hl
  change mfderiv Iπ Iπ g (p x) (mfderiv Iₛ Iπ (blockRestrict e v) x w) = _ at hl
  have h₀ := mfderiv_blockRestrict_apply e v x w
  have h₁ := mfderiv_blockRestrict_apply e v (f x) (mfderiv Iₛ Iₛ f x w)
  rw [h₀, h₁] at hl
  exact (congrFun hl i).symm

/-- The same derivative in the exact ordered local triple, without
changing the global or local Hamiltonian. -/
theorem base_chordFlow_mfderiv_tuple (r t : ℝ) (x : Dart E → UnitSphere) (v : V)
    (hFlow : ∀ x, toTuple (blockRestrict e v (chordFlow P r t x)) =
      chordFlow D r t (toTuple (blockRestrict e v x)))
    (w : TangentSpace Iₛ x) :
    let a := fun i : Fin 3 ↦ mfderiv Iₛ Iₛ (chordFlow P r t) x w (e ⟨v,i⟩)
    mfderiv I₃ I₃ (chordFlow D r t)
      (toTuple (blockRestrict e v x)) (w (e ⟨v,0⟩),(w (e ⟨v,1⟩),w (e ⟨v,2⟩))) =
      (a 0,(a 1,a 2)) := by
  let f := chordFlow P r t
  let g := chordFlow D r t
  let p := toTuple ∘ blockRestrict e v
  have he : p ∘ f = g ∘ p := funext hFlow
  have hf : MDifferentiableAt Iₛ Iₛ f x :=
    ((chordFlow_contMDiff P hσ).comp
      ((contMDiff_const (c := (r,t))).prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I₃ I₃ g (p x) :=
    ((chordFlow_contMDiff D ambientForm_nondegenerate).comp
      ((contMDiff_const (c := (r,t))).prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have hp₀ := contMDiff_blockRestrict e v
  have hp := contMDiff_toTuple.comp hp₀
  have hpD (y : Dart E → UnitSphere) (u : TangentSpace Iₛ y) :
      mfderiv Iₛ I₃ p y u = (u (e ⟨v,0⟩),(u (e ⟨v,1⟩),u (e ⟨v,2⟩))) := by
    change mfderiv Iₛ I₃ (toTuple ∘ blockRestrict e v) y u = _
    rw [mfderiv_comp_apply y (contMDiff_toTuple.mdifferentiableAt (by simp))
      (hp₀.mdifferentiableAt (by simp))]
    have h := mfderiv_blockRestrict_apply e v y u
    rw [h, toTuple_derivative]
  have hl := mfderiv_comp_apply x (hp.mdifferentiableAt (by simp)) hf w
  have hr := mfderiv_comp_apply x hg (hp.mdifferentiableAt (by simp)) w
  change mfderiv Iₛ I₃ (p ∘ f) x w = _ at hl
  change mfderiv Iₛ I₃ (g ∘ p) x w = _ at hr
  rw [he, hr] at hl
  change mfderiv I₃ I₃ g (p x) (mfderiv Iₛ I₃ p x w) =
    mfderiv Iₛ I₃ p (f x) (mfderiv Iₛ Iₛ f x w) at hl
  rw [hpD, hpD] at hl
  exact hl

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.base_chordFlow_mfderiv_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.base_chordFlow_mfderiv_block

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.base_chordFlow_mfderiv_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.base_chordFlow_mfderiv_tuple
