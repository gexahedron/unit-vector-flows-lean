module
import Mathlib.Order.Filter.AtTopBot.Archimedean
public import JainFirst.Topology.CutWeightedEnds
public import JainFirst.Analysis.CompactEscape

/-! Cut late tails in the native carrier using its subspace topology. -/

@[expose] public noncomputable section

open Filter Function Set Topology TopologicalSpace

namespace JainFirst.Unconditional.MovingTotalHomotopy

open JainFirst.Topology.ProperRay

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {Z B R : Type} [TopologicalSpace Z] {A : Set Z}


def Hit (c : ℝ → Z) (u : ℕ → Z) : Prop :=
  ∀ M : ℝ, ∀ᶠ n in atTop, ∃ t ≥ M, c t = u n

def NoLimit (A : Set Z) (c : ℝ → Z) : Prop :=
  ∀ t : ℕ → ℝ, Tendsto t atTop atTop → ∀ z ∈ A, ¬ Tendsto (c ∘ t) atTop (𝓝 z)

def Separated (g h : ℝ → Z) : Prop :=
  ∀ s t : ℕ → ℝ, Tendsto s atTop atTop → Tendsto t atTop atTop → g ∘ s ≠ h ∘ t

def GoodTail (A : Set Z) (w : Z → R) (v : R) (c : ℝ → Z) : Prop :=
  ∀ᶠ t in atTop, c t ∈ A ∧ ContinuousAt c t ∧ w (c t) = v

def later (a : ℝ) (s : HalfRay) : ℝ := a + s.val

def ray {c : ℝ → Z} {a : ℝ} (h : ∀ t ≥ a, c t ∈ A) (s : HalfRay) : A :=
  ⟨c (later a s),h _ (le_add_of_nonneg_right s.property)⟩

theorem later_limit (a : ℝ) (s : ℕ → HalfRay)
    (hs : Tendsto (fun n ↦ (s n).val) atTop atTop) :
    Tendsto (later a ∘ s) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hs.eventually (eventually_ge_atTop (b-a))] with n hn
  exact sub_le_iff_le_add'.mp hn

theorem ray_escapes [SecondCountableTopology Z] {c : ℝ → Z} {a : ℝ}
    (h : ∀ t ≥ a, c t ∈ A) (hn : NoLimit A c) : EscapesCompacts (ray h) := by
  intro K hK
  obtain ⟨t,ht⟩ := JainFirst.Analysis.CompactEscape.exists_ray_bound_of_no_divergent_subsequence
    (ray h) (fun s hs σ hσ x hlim ↦ hn _ (later_limit a (s ∘ σ) (hs.comp hσ.tendsto_atTop))
      x.val x.property (continuous_subtype_val.continuousAt.tendsto.comp hlim)) K hK
  exact ⟨t.val,fun u hu ↦ ht u hu⟩

omit [TopologicalSpace Z] in
theorem disjoint_tails {g h : ℝ → Z} {a b : ℝ}
    (hg : ∀ t ≥ a, g t ∈ A) (hh : ∀ t ≥ b, h t ∈ A) (hne : Separated g h) :
    ∃ s t, Disjoint (oldTail (ray hg) s) (oldTail (ray hh) t) := by
  by_contra hn
  have meet (n : ℕ) : ∃ s t : HalfRay,
      (n : ℝ) < s.val ∧ (n : ℝ) < t.val ∧ ray hg s = ray hh t := by
    let x : HalfRay := ⟨n,Nat.cast_nonneg n⟩
    by_contra hem
    apply hn
    refine ⟨x,x,Set.disjoint_left.mpr ?_⟩
    rintro z ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    exact hem ⟨s,t,hs,ht,he.symm⟩
  choose s t hs ht he using meet
  have tends (w : ℕ → HalfRay) (hw : ∀ n : ℕ, (n : ℝ) < (w n).val) :
      Tendsto (fun n ↦ (w n).val) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hw n).le) tendsto_natCast_atTop_atTop
  exact hne _ _ (later_limit a s (tends s hs)) (later_limit b t (tends t ht))
    (funext fun n ↦ congrArg Subtype.val (he n))

end JainFirst.Unconditional.MovingTotalHomotopy
