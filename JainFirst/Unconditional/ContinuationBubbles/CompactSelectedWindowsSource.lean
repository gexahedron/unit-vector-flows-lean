module

public import JainFirst.Unconditional.ContinuationData.Interfaces
public import JainFirst.Unconditional.ContinuationBubbles.RescalingConcentration

/-! The original embedded Hamiltonian forcing of a fixed selected
compact member is bounded over the entire physical strip, including at
arbitrarily far selected escaping centres. Both constants are literal
consequences of the original exact autonomous collars. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "I" => sphereProductModel (Dart E)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "R2" => (ℝ × ℝ)

/-- The unreparametrized Hamiltonian as a function of the target agrees
with its value on the compact central source slab after clamping length.
In particular this equality applies to the original Hamiltonian vector
field without needing to differentiate the clamp. -/
theorem compact_selected_hamiltonian_eq_at_clamped_length
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters) (q : R2) :
    (fun x : X ↦ (F.family.data b).hamiltonian (q,x)) =
      fun x : X ↦ (F.family.data b).hamiltonian ((min 1 (max 0 q.1),q.2),x) := by
  funext x
  by_cases hneg : q.1 ≤ 0
  · rw [max_eq_left hneg,min_eq_right zero_le_one]
    exact ((F.family.exact_negative b).hamiltonian q.1 hneg q.2 x).trans
      ((F.family.exact_negative b).hamiltonian 0 le_rfl q.2 x).symm
  by_cases hpos : 1 ≤ q.1
  · rw [max_eq_right (zero_le_one.trans hpos),min_eq_left hpos]
    exact ((F.family.exact_positive b).hamiltonian q.1 hpos q.2 x).trans
      ((F.family.exact_positive b).hamiltonian 1 le_rfl q.2 x).symm
  rw [max_eq_right (le_of_not_ge hneg),min_eq_right (le_of_not_ge hpos)]

/-- Uniform original embedded forcing for the true compact comparison,
on its zero shift and on every translated physical window. There is no
changed datum or autonomous strip assumed for the prelimit maps. -/
theorem compact_selected_embedded_hamiltonian_uniform_bound
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters) :
    ∃ B ≥ (0 : ℝ), ∀ q ∈ closedStrip, ∀ x : X,
      ‖mvfderiv I ι x ((Ω).hamiltonianVectorField (fun y ↦ (F.family.data b).hamiltonian (q,y)) x)‖ ≤ B := by
  let D := F.family.data b
  let H := fun (q : R2) (x : X) ↦ (Ω).hamiltonianVectorField (fun y ↦ D.hamiltonian (q,y)) x
  have hHam : ContMDiff (𝓘(ℝ,R2).prod I) 𝓘(ℝ) ((0 : WithTop ℕ∞) + 1)
      (uncurry (fun q x ↦ D.hamiltonian (q,x))) := D.hamiltonian.contMDiff.of_le (by simp)
  have hH : Continuous (fun p : R2 × X ↦ (⟨p.2,H p.1 p.2⟩ : TangentBundle I X)) :=
    ((sphereProductForm_isSymplectic (Dart E)).isNondegenerate.contMDiff_hamiltonianVectorField_uncurry
      (J := 𝓘(ℝ,R2)) (n := 0) (by simp) hHam).continuous
  let f := fun p : R2 × X ↦ mvfderiv I ι p.2 (H p.1 p.2)
  have hf : Continuous f :=
    ((sphereProductInclusion_contMDiff (Dart E)).contMDiff_mvfderiv_apply (m := 0) (by simp)).continuous.comp hH
  let A : Set R2 := Icc 0 1 ×ˢ Icc 0 1
  obtain ⟨B,hB⟩ := ((isCompact_Icc.prod isCompact_Icc : IsCompact A).prod
      (isCompact_univ : IsCompact (univ : Set X))).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro q hq x
  let q' : R2 := (min 1 (max 0 q.1),q.2)
  have hq' : q' ∈ A := ⟨⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩,hq⟩
  have hEq : (fun y : X ↦ D.hamiltonian (q,y)) = fun y : X ↦ D.hamiltonian (q',y) :=
    compact_selected_hamiltonian_eq_at_clamped_length F b q
  change ‖mvfderiv I ι x ((Ω).hamiltonianVectorField (fun y : X ↦ D.hamiltonian (q,y)) x)‖ ≤ _
  rw [hEq]
  exact (hB (q',x) ⟨hq',mem_univ _⟩).trans (le_max_left _ _)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_hamiltonian_eq_at_clamped_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_hamiltonian_eq_at_clamped_length

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_embedded_hamiltonian_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_embedded_hamiltonian_uniform_bound
