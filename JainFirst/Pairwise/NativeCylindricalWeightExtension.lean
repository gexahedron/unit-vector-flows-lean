module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! Discrete labels on a compactification with an open interior and a
finite boundary. To extend the label it suffices to check actual interior
sequences approaching the prescribed face. -/

@[expose] public noncomputable section

open Filter Function Set Topology

namespace JainFirst.Pairwise.NativeCylindricalWeightedBoundary

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- Continuity of the original label on the interior, and its eventual
value on original interior sequences approaching each specified face,
give continuity on the entire first-countable compactification. -/
theorem continuous_of_interior_and_boundary_sequences {Y B R : Type*}
    [TopologicalSpace Y] [Finite B] [TopologicalSpace (Y ⊕ B)]
    [FirstCountableTopology (Y ⊕ B)] [T2Space (Y ⊕ B)]
    [TopologicalSpace R] [DiscreteTopology R]
    (hOpen : IsOpenEmbedding (Sum.inl : Y → Y ⊕ B))
    (w : Y ⊕ B → R) (hInterior : Continuous (w ∘ Sum.inl))
    (hFace : ∀ b : B, ∀ q : ℕ → Y,
      Tendsto (Sum.inl ∘ q) atTop (𝓝 (Sum.inr b)) →
        ∀ᶠ n in atTop, w (Sum.inl (q n)) = w (Sum.inr b)) :
    Continuous w := by
  classical
  apply continuous_iff_seqContinuous.mpr
  intro u x hu
  rw [nhds_discrete, tendsto_pure]
  cases x with
  | inl y =>
    have hInside : ∀ᶠ n in atTop, u n ∈ range (Sum.inl : Y → Y ⊕ B) :=
      hu.eventually (hOpen.isOpen_range.mem_nhds ⟨y, rfl⟩)
    let q (n : ℕ) : Y := (u n).elim id (fun _ ↦ y)
    have hEq : (Sum.inl ∘ q : ℕ → Y ⊕ B) =ᶠ[atTop] u := by
      filter_upwards [hInside] with n hn
      obtain ⟨a, ha⟩ := hn
      change Sum.inl ((u n).elim id (fun _ ↦ y)) = u n
      simp only [← ha, Sum.elim_inl, id_eq]
    have hq : Tendsto q atTop (𝓝 y) :=
      hOpen.tendsto_nhds_iff.mpr (hu.congr' hEq.symm)
    have hW := (hInterior.tendsto y).comp hq
    rw [nhds_discrete, tendsto_pure] at hW
    filter_upwards [hEq, hW] with n hn hw
    change w (u n) = w (Sum.inl y)
    rw [← hn]
    exact hw
  | inr b =>
    let bad : Set (Y ⊕ B) := Sum.inr '' {b' : B | b' ≠ b}
    have hbadClosed : IsClosed bad := ((Set.toFinite {b' : B | b' ≠ b}).image Sum.inr).isClosed
    have hOut : Sum.inr b ∈ badᶜ := by
      rintro ⟨b',hb',he⟩
      exact hb' (Sum.inr.inj he)
    have hAvoid : ∀ᶠ n in atTop, u n ∈ badᶜ :=
      hu.eventually (hbadClosed.isOpen_compl.mem_nhds hOut)
    by_contra hb
    have hbad : ∃ᶠ n in atTop, w (u n) ≠ w (Sum.inr b) := not_eventually.1 hb
    have hint : ∃ᶠ n in atTop, w (u n) ≠ w (Sum.inr b) ∧ u n ∈ range (Sum.inl : Y → Y ⊕ B) := by
      refine (hbad.and_eventually hAvoid).mono ?_
      rintro n ⟨hn, hA⟩
      refine ⟨hn, ?_⟩
      cases hN : u n with
      | inl y => exact ⟨y, rfl⟩
      | inr b' =>
        by_cases h : b' = b
        · exact (hn (congrArg w (hN.trans (congrArg Sum.inr h)))).elim
        · exact (hA ⟨b',h,hN.symm⟩).elim
    obtain ⟨σ,hσ,hBoth⟩ := extraction_of_frequently_atTop hint
    choose q hq using fun n ↦ (hBoth n).2
    have ht : Tendsto (Sum.inl ∘ q) atTop (𝓝 (Sum.inr b)) :=
      (hu.comp hσ.tendsto_atTop).congr' (Eventually.of_forall fun n ↦ (hq n).symm)
    obtain ⟨n,hn⟩ := (hFace b q ht).exists
    exact (hBoth n).1 ((congrArg w (hq n)).symm.trans hn)

end JainFirst.Pairwise.NativeCylindricalWeightedBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalWeightedBoundary.continuous_of_interior_and_boundary_sequences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalWeightedBoundary.continuous_of_interior_and_boundary_sequences
