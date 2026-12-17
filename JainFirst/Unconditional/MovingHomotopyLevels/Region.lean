module

public import JainFirst.Unconditional.MovingHomotopyLevels.Centres
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ChargedEndpointExtraction

/-! On a further subsequence a centre escaping the prescribed windows lies deep in an exterior collar or deep between the two transitions. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal BigOperators Manifold ContDiff Topology

namespace JainFirst.Unconditional.MovingHomotopyLevels

open ContinuationCentralEquationPassage Floer Extraction.SmallEnergy

set_option autoImplicit false
set_option maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)

/-- False denotes the first comparison and true the returning one. -/
def transition (T : ℕ → ℝ) (i : Bool) (n : ℕ) : ℝ := if i then T n else -T n

theorem transitions_separated {T : ℕ → ℝ} (h : Tendsto T atTop atTop) :
    ∀ i j, i ≠ j → Tendsto (fun n ↦ |transition T i n - transition T j n|) atTop atTop := by
  intro i j hij
  refine tendsto_atTop_mono (fun n ↦ ?_) (h.atTop_add_atTop h)
  cases i <;> cases j <;> try exact (hij rfl).elim
  · simp only [transition, Bool.false_eq_true,↓reduceIte]
    exact (by linarith [neg_le_abs (-T n - T n)])
  · simp only [transition, Bool.false_eq_true,↓reduceIte,sub_neg_eq_add]
    exact le_abs_self _

/-- Sign selection is done before any profile is extracted. -/
def Region (T s : ℕ → ℝ) (middle : Bool) : Prop :=
  if middle then Tendsto (fun n ↦ s n + T n) atTop atTop ∧
    Tendsto (fun n ↦ s n - T n) atTop atBot
  else Tendsto (fun n ↦ s n + T n) atTop atBot ∨ Tendsto (fun n ↦ s n - T n) atTop atTop

def Selects {J : Type} (T : ℕ → ℝ) (a : J → ℕ → ℝ) : Prop :=
  ∀ σ : ℕ → ℕ, StrictMono σ → ∀ s, Far a σ s →
    ∃ (τ : ℕ → ℕ) (b : Bool), StrictMono τ ∧ Region (T ∘ σ ∘ τ) (s ∘ τ) b

theorem selects_finite {T : ℕ → ℝ} {t : ℝ} (h : Tendsto T atTop (𝓝 t)) :
    Selects T (fun (_ : Unit) _ ↦ 0) := by
  intro σ hσ s hs
  have he : Tendsto (fun n ↦ |s n|) atTop atTop := by simpa only [sub_zero] using hs ()
  obtain ⟨τ,b,hτ,hb⟩ := signed_escape_subsequence s he
  have ht := (h.comp (hσ.comp hτ).tendsto_atTop).eventually (gt_mem_nhds (lt_add_one t))
  refine ⟨τ,false,hτ,?_⟩
  cases b
  · left
    refine tendsto_atBot.2 fun r ↦ ?_
    filter_upwards [ht,hb.eventually (eventually_le_atBot (r-(t+1)))] with n hn hm
    change T (σ (τ n)) < t + 1 at hn
    simp only [comp_apply] at hm ⊢
    linarith
  · right
    refine tendsto_atTop.2 fun r ↦ ?_
    filter_upwards [ht,hb.eventually (eventually_ge_atTop (r+(t+1)))] with n hn hm
    change T (σ (τ n)) < t + 1 at hn
    simp only [comp_apply] at hm ⊢
    linarith

theorem selects_transitions (T : ℕ → ℝ) : Selects T (transition T) := by
  intro σ _ s hs
  have hl : Tendsto (fun n ↦ |s n + T (σ n)|) atTop atTop := by
    simpa [transition,sub_neg_eq_add] using hs false
  obtain ⟨τ,b,hτ,hb⟩ := signed_escape_subsequence (fun n ↦ s n + T (σ n)) hl
  cases b
  · exact ⟨τ,false,hτ,Or.inl hb⟩
  have hr : Tendsto (fun n ↦ |s (τ n) - T (σ (τ n))|) atTop atTop :=
    (hs true).comp hτ.tendsto_atTop
  obtain ⟨ρ,c,hρ,hc⟩ := signed_escape_subsequence (fun n ↦ s (τ n) - T (σ (τ n))) hr
  cases c
  · exact ⟨τ ∘ ρ,true,hτ.comp hρ,hb.comp hρ.tendsto_atTop,hc⟩
  exact ⟨τ ∘ ρ,false,hτ.comp hρ,Or.inr hc⟩

end JainFirst.Unconditional.MovingHomotopyLevels
