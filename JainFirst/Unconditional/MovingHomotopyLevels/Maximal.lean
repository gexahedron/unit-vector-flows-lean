module

public import JainFirst.Unconditional.MovingHomotopyLevels.Centres

/-! Maximality excludes a residual radius-two charge at every positive threshold, including those smaller than the energy cost of a new level. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal BigOperators Manifold ContDiff Topology

namespace JainFirst.Unconditional.MovingHomotopyLevels

open ContinuationCentralEquationPassage Floer Extraction.SmallEnergy

set_option autoImplicit false
set_option maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)

variable {ι : Type} {a : ι → ℕ → ℝ} {P : (ℕ → ℕ) → (ℕ → ℝ) → Prop}

/-- The window radius needed to exclude mass may depend on the requested
threshold. The sequence and all of the centres are fixed first. -/
def Exhausts {N : ℕ} (mass : ℕ → ℝ → ℝ) (F : Extra a P N) : Prop :=
  ∀ d > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
    (∀ i, R ≤ |s - F.all i n|) → mass (F.seq n) s < d

theorem maximal (mass : ℕ → ℝ → ℝ) {χ B : ℝ} (hχ : 0 < χ)
    (hCost : ∀ {N}, Extra a P N → (N : ℝ) * χ ≤ B)
    (hKeep : ∀ σ τ : ℕ → ℕ, StrictMono σ → StrictMono τ → ∀ s,
      P σ s → P (σ ∘ τ) (s ∘ τ))
    (hRealize : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ s : ℕ → ℝ,
      Far a σ s → ∀ d > (0 : ℝ), (∀ᶠ n in atTop, d ≤ mass (σ n) (s n)) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P (σ ∘ ρ) (s ∘ ρ)) :
    ∃ (N : ℕ) (F : Extra a P N), (N : ℝ) * χ ≤ B ∧ Exhausts mass F := by
  classical
  let Good (N : ℕ) := Nonempty (Extra a P N)
  have empty : Good 0 := ⟨⟨id,strictMono_id,Fin.elim0,fun i ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩⟩
  obtain ⟨cap,hcap⟩ := exists_nat_gt (B / χ)
  have hbound (N : ℕ) (hN : Good N) : N ≤ cap :=
    Nat.cast_le (α := ℝ) |>.mp (((le_div_iff₀ hχ).2 (hCost hN.some)).trans hcap.le)
  let N := Nat.findGreatest Good cap
  have hGood : Good N := Nat.findGreatest_spec (Nat.zero_le cap) empty
  have hmax (N' : ℕ) (hN' : Good N') : N' ≤ N := Nat.le_findGreatest (hbound _ hN') hN'
  obtain ⟨F⟩ := hGood
  refine ⟨N,F,hCost F,?_⟩
  intro d hd
  by_contra! hBad
  have hFar (b : ℝ) : ∃ᶠ n in atTop, ∃ s : ℝ,
      (∀ i, b ≤ |s - F.all i n|) ∧ d ≤ mass (F.seq n) s := by
    exact (not_eventually.1 (hBad (max b 1)
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))).mono fun n hn ↦ by
      push Not at hn
      obtain ⟨s,hgap,hmass⟩ := hn
      exact ⟨s,fun i ↦ (le_max_left _ _).trans (hgap i),hmass⟩
  obtain ⟨ν,s,hν,hsep,hmass⟩ :=
    choose_escaping_continuation_centre (fun n z ↦ mass (F.seq n) z) F.all hFar
  obtain ⟨ρ,hρ,hs⟩ := hRealize (F.seq ∘ ν) (F.mono.comp hν)
    s (fun i ↦ hsep (.inl i)) d hd (Eventually.of_forall hmass)
  have hGap : Far F.all (ν ∘ ρ) (s ∘ ρ) :=
    fun i ↦ (hsep i).comp hρ.tendsto_atTop
  exact (Nat.not_succ_le_self N) (hmax _ (F.extend (hν.comp hρ) hKeep hGap hs))

end JainFirst.Unconditional.MovingHomotopyLevels
