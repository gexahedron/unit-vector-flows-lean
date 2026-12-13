module
public import JainFirst.Unconditional.MovingTotalHomotopy.Cut
public import JainFirst.Unconditional.MovingTotalHomotopy.Coincide
public import JainFirst.Topology.CutWeightedEnds
public import JainFirst.Analysis.CompactEscape

/-! Use separation of physical ends to evaluate a weighted sum once the tails cover the four limiting configurations. -/

@[expose] public noncomputable section

open Filter Function Set Topology TopologicalSpace

namespace JainFirst.Unconditional.MovingTotalHomotopy

open JainFirst.Topology.ProperRay

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {Z B R : Type} [TopologicalSpace Z] {A : Set Z}


open JainFirst.Floer

local notation "Square" => ChordInterval × ChordInterval

variable {M : Type} [MetricSpace M]

def Realizes (A : Set Z) (τ : Z → ℝ) (p : Z → C(Square,M)) (w : Z → R)
    (v : R) (k : Shape M) (visits : (ℕ → A) → Prop) : Prop :=
  ∃ g : ℝ → Z, GoodTail A w v g ∧ Matches τ p g k ∧
    ∀ y : ℕ → A, visits y → Hit g (fun n ↦ (y n).val)

theorem cut_by_shape [T2Space Z] [SecondCountableTopology Z]
    [Fintype B] [CommRing R] [CharP R 2]
    (loc : LocallyReal A) {τ : Z → ℝ} (ht : Continuous τ) (hpos : ∀ z ∈ A, 0 < τ z)
    {p : Z → C(Square,M)} (hp : Continuous p)
    (w : Z → R) (hw : IsLocallyConstant w) (v : B → R)
    (k : B → Shape M) (hk : ∀ i j, SameEnd (k i) (k j) → i = j)
    (visits : (ℕ → A) → B → Prop)
    (ex : ∀ y : ℕ → A, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ z : A, Tendsto (y ∘ σ) atTop (𝓝 z)) ∨ ∃ i, visits (y ∘ σ) i))
    (h : ∀ i, Realizes A τ p w (v i) (k i) (fun y ↦ visits y i)) :
    ∑ i, v i = 0 := by
  choose g hg hm hhit using h
  refine cut_in_carrier loc w hw v g hg (fun i ↦ (hm i).escapes ht hp hpos) ?_ ?_
  · intro i j hne s t hs ht' he
    exact hne (hk i j ((hm i).compare (hm j) hs ht' he))
  intro y
  obtain ⟨σ,hσ,hz|⟨j,hj⟩⟩ := ex y
  · exact ⟨σ,hσ,.inl hz⟩
  exact ⟨σ,hσ,.inr ⟨j,hhit j _ hj⟩⟩

end JainFirst.Unconditional.MovingTotalHomotopy
