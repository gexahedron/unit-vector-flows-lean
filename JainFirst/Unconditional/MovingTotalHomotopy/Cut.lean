module
public import JainFirst.Unconditional.MovingTotalHomotopy.Rays
public import JainFirst.Topology.CutWeightedEnds
public import JainFirst.Analysis.CompactEscape

/-! Pass from the four alternatives for sequences to the original weighted cut theorem. -/

@[expose] public noncomputable section

open Filter Function Set Topology TopologicalSpace

namespace JainFirst.Unconditional.MovingTotalHomotopy

open JainFirst.Topology.ProperRay

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {Z B R : Type} [TopologicalSpace Z] {A : Set Z}


theorem cut_in_carrier [T2Space Z] [SecondCountableTopology Z]
    [Fintype B] [CommRing R] [CharP R 2]
    (loc : LocallyReal A) (w : Z → R) (hw : IsLocallyConstant w) (v : B → R)
    (c : B → ℝ → Z) (hc : ∀ i, GoodTail A w (v i) (c i))
    (hn : ∀ i, NoLimit A (c i)) (hs : ∀ i j, i ≠ j → Separated (c i) (c j))
    (ex : ∀ u : ℕ → A, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ z : A, Tendsto (u ∘ σ) atTop (𝓝 z)) ∨
       ∃ i, Hit (c i) (fun n ↦ (u (σ n)).val))) :
    ∑ i, v i = 0 := by
  choose a ha using fun i ↦ eventually_atTop.1 (hc i)
  have he (i) : ∀ t ≥ a i, c i t ∈ A := fun t ht ↦ (ha i t ht).1
  refine JainFirst.Topology.cut_weighted_ends loc (w ∘ Subtype.val)
    (hw.comp_continuous continuous_subtype_val) v (fun i ↦ ray (he i)) ?_
    (fun i ↦ ray_escapes (he i) (hn i)) ?_
    (fun i j h ↦ disjoint_tails (he i) (he j) (hs i j h)) ?_
  · intro i
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun t ↦ ?_) _
    have hl : Continuous (later (a i)) := continuous_const.add continuous_subtype_val
    exact (ha i (later (a i) t) (le_add_of_nonneg_right t.property)).2.1.comp hl.continuousAt
  · intro i
    exact Eventually.of_forall fun t ↦ (ha i _ (le_add_of_nonneg_right t.property)).2.2
  · intro u
    obtain ⟨σ,hσ,hint|⟨i,hi⟩⟩ := ex u
    · exact ⟨σ,hσ,.inl hint⟩
    refine ⟨σ,hσ,.inr ⟨i,fun t ↦ ?_⟩⟩
    filter_upwards [hi (a i + t.val + 1)] with k hk
    obtain ⟨r,hr,heq⟩ := hk
    have hrt : t.val < r - a i := by linarith
    refine ⟨⟨r-a i,t.property.trans hrt.le⟩,hrt,Subtype.ext ?_⟩
    change c i (a i + (r-a i)) = _
    rwa [show a i + (r-a i) = r by ring]

end JainFirst.Unconditional.MovingTotalHomotopy
