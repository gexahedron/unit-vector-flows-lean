module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedCentres
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ResidualWindowVanishing

/-! Order the actual selected centres on a common refinement of their
original subsequence, keeping the central zero and all realized levels. -/

@[expose] public noncomputable section

open Filter Function Set Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false

variable {P : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ}

structure OrderedCentreRefinement (F : ContinuationCentreFamily P N) where
  refineIndex : ℕ → ℕ
  strict : StrictMono refineIndex
  order : Fin (N + 1) ≃ Fin (N + 1)
  increasing : ∀ n i j, i < j → F.centre (order i) (refineIndex n) <
    F.centre (order j) (refineIndex n)
  divergence : ∀ i j, i < j →
    Tendsto (fun n ↦ F.centre (order j) (refineIndex n) - F.centre (order i) (refineIndex n))
      atTop atTop

def OrderedCentreRefinement.centre {F : ContinuationCentreFamily P N}
    (S : OrderedCentreRefinement F) (i : Fin (N + 1)) : ℕ → ℝ :=
  F.centre (S.order i) ∘ S.refineIndex

def OrderedCentreRefinement.zeroIndex {F : ContinuationCentreFamily P N}
    (S : OrderedCentreRefinement F) : Fin (N + 1) := S.order.symm 0

def OrderedCentreRefinement.subsequence {F : ContinuationCentreFamily P N}
    (S : OrderedCentreRefinement F) : ℕ → ℕ := F.subsequence ∘ S.refineIndex

theorem OrderedCentreRefinement.strict_subsequence {F : ContinuationCentreFamily P N}
    (S : OrderedCentreRefinement F) : StrictMono S.subsequence := F.strictMono.comp S.strict

theorem OrderedCentreRefinement.literal_zero {F : ContinuationCentreFamily P N}
    (S : OrderedCentreRefinement F) (n : ℕ) : S.centre S.zeroIndex n = 0 := by
  simp only [centre,zeroIndex,Equiv.apply_symm_apply,Function.comp_apply,F.central]

theorem OrderedCentreRefinement.movable_realization {F : ContinuationCentreFamily P N}
    (S : OrderedCentreRefinement F)
    (hKeep : ∀ σ τ : ℕ → ℕ, StrictMono σ → StrictMono τ → ∀ a,
      P σ a → P (σ ∘ τ) (a ∘ τ))
    {i : Fin (N + 1)} (hi : i ≠ S.zeroIndex) : P S.subsequence (S.centre i) := by
  have hn : S.order i ≠ 0 := by
    intro h
    apply hi
    have hh := congrArg (fun x ↦ S.order.symm x) h
    simpa only [zeroIndex,Equiv.symm_apply_apply] using hh
  exact hKeep F.subsequence S.refineIndex F.strictMono S.strict (F.centre (S.order i)) (F.realizes _ hn)

theorem OrderedCentreRefinement.negative_collar {F : ContinuationCentreFamily P N}
    (S : OrderedCentreRefinement F) {i : Fin (N + 1)} (hi : i < S.zeroIndex) :
    Tendsto (S.centre i) atTop atBot := by
  have h := S.divergence i S.zeroIndex hi
  change Tendsto (fun n ↦ S.centre S.zeroIndex n - S.centre i n) atTop atTop at h
  simp only [S.literal_zero,zero_sub] at h
  simpa only [Function.comp_def,neg_neg] using tendsto_neg_atTop_atBot.comp h

theorem OrderedCentreRefinement.positive_collar {F : ContinuationCentreFamily P N}
    (S : OrderedCentreRefinement F) {i : Fin (N + 1)} (hi : S.zeroIndex < i) :
    Tendsto (S.centre i) atTop atTop := by
  have h := S.divergence S.zeroIndex i hi
  change Tendsto (fun n ↦ S.centre i n - S.centre S.zeroIndex n) atTop atTop at h
  simpa only [S.literal_zero,sub_zero] using h

/-- Sorting does not discard or alter a selected centre. -/
theorem exists_ordered_centre_refinement (F : ContinuationCentreFamily P N) :
    Nonempty (OrderedCentreRefinement F) := by
  have hsep (i j : Fin (N + 1)) (h : i ≠ j) :
      Tendsto (fun n ↦ |F.centre j n - F.centre i n|) atTop atTop :=
    F.separated j i h.symm
  have h := separated_centres_ordered_subsequence F.centre hsep
  obtain ⟨τ,e,hτ,hinc,hdiv⟩ := h
  let t := Fin.castOrderIso (Fintype.card_fin (n := N + 1)).symm
  exact ⟨⟨τ,hτ,t.toEquiv.trans e,
    fun n i j hij ↦ hinc n (t i) (t j) (t.strictMono hij),
    fun i j hij ↦ hdiv (t i) (t j) (t.strictMono hij)⟩⟩

/-- A further strict subsequence for the central limit or any exact native
level preserves the ordering, the designated zero and every signed gap. -/
def OrderedCentreRefinement.further {F : ContinuationCentreFamily P N}
    (S : OrderedCentreRefinement F) (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    OrderedCentreRefinement F where
  refineIndex := S.refineIndex ∘ τ
  strict := S.strict.comp hτ
  order := S.order
  increasing := fun n i j h ↦ S.increasing (τ n) i j h
  divergence := fun i j h ↦ (S.divergence i j h).comp hτ.tendsto_atTop

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_ordered_centre_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_ordered_centre_refinement

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedCentreRefinement.negative_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedCentreRefinement.negative_collar

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedCentreRefinement.positive_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedCentreRefinement.positive_collar
