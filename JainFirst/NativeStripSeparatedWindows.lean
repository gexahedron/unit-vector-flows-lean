module

public import JainFirst.NativeStripPositiveProfile
public import JainFirst.StripLevelsOrder
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling
import Mathlib.Data.Nat.Find

/-! # Finite packing of separated windows of actual native strip energy -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- The literal original footprint of a complex strip window under a real
longitudinal translation. -/
@[expose]
def longitudinalWindow (s R : ℝ) : Set ℂ :=
  affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 R)

/-- The geometric mass of the translated window on the original native strip. -/
@[expose]
def Strip.longitudinalWindowMass (u : Strip P input output) (s R : ℝ) : ℝ :=
  ∫ z in longitudinalWindow s R, u.complexDensity z

theorem longitudinalWindow_measurable (s R : ℝ) : MeasurableSet (longitudinalWindow s R) :=
  measurableSet_affineFootprint ((isCompact_closedBall _ _).inter_left isClosed_complexStrip) _ _

private theorem abs_re_sub_le_of_mem_longitudinalWindow {z : ℂ} {s R : ℝ}
    (hz : z ∈ longitudinalWindow s R) : |z.re - s| ≤ R := by
  obtain ⟨w, hw, rfl⟩ := hz
  change |((s : ℂ) + (1 : ℝ) • w).re - s| ≤ R
  rw [one_smul, Complex.add_re, Complex.ofReal_re, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw.2)

private theorem longitudinalWindow_disjoint {s t R Q : ℝ} (h : R + Q < |s - t|) :
    Disjoint (longitudinalWindow s R) (longitudinalWindow t Q) := by
  refine disjoint_left.2 fun z hs ht ↦ ?_
  have hdist := dist_triangle s z.re t
  simp only [Real.dist_eq] at hdist
  rw [abs_sub_comm s z.re] at hdist
  exact (not_lt_of_ge (hdist.trans (add_le_add
    (abs_re_sub_le_of_mem_longitudinalWindow hs)
    (abs_re_sub_le_of_mem_longitudinalWindow ht)))) h

/-- Distinct longitudinal profiles with a fixed positive share of the actual
geometric mass have cardinality bounded by the original energy budget. -/
theorem longitudinalWindow_count_mul_cost_le
    (u : ℕ → Strip P input output) {A χ : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    {N : ℕ} (c : Fin N → ℕ → ℝ) (R : Fin N → ℝ)
    (hSep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop)
    (hCost : ∀ i, ∀ᶠ n in atTop, χ ≤ (u n).longitudinalWindowMass (c i n) (R i)) :
    (N : ℝ) * χ ≤ A := by
  classical
  have hDisjoint : ∀ᶠ n in atTop, Pairwise (Disjoint on fun i ↦ longitudinalWindow (c i n) (R i)) := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ (h hij).elim
    exact ((hSep i j hij).eventually (eventually_gt_atTop (R i + R j))).mono
      fun _ h _ ↦ longitudinalWindow_disjoint h
  obtain ⟨n, hn, hdn⟩ := ((eventually_all.2 hCost).and hDisjoint).exists
  apply level_count_mul_gap_le hn
  have h := StableExtraction.sum_setIntegral_le_total_of_disjoint
    (D := univ) MeasurableSet.univ (u n).integrable_complexDensity.integrableOn
    (fun z _ ↦ (u n).complexDensity_nonneg z)
    (fun i ↦ longitudinalWindow_measurable (c i n) (R i)) (fun _ ↦ subset_univ _) hdn
  exact h.trans (by simpa only [setIntegral_univ, (u n).integral_complexDensity] using hA n)

private theorem choose_strictly_increasing_with_escaping_windows
    (u : ℕ → Strip P input output) {N : ℕ} (c : Fin N → ℕ → ℝ) {d : ℝ}
    (h : ∀ R : ℝ, ∃ᶠ n in atTop, ∃ s : ℝ,
      (∀ i, R ≤ |s - c i n|) ∧ d ≤ (u n).longitudinalWindowMass s 2) :
    ∃ (ν : ℕ → ℕ) (s : ℕ → ℝ), StrictMono ν ∧
      (∀ i, Tendsto (fun n ↦ |s n - c i (ν n)|) atTop atTop) ∧
      ∀ n, d ≤ (u (ν n)).longitudinalWindowMass (s n) 2 := by
  classical
  have hFind (m k : ℕ) :
      ∃ n ≥ k, ∃ s : ℝ, (∀ i, (m : ℝ) ≤ |s - c i n|) ∧
        d ≤ (u n).longitudinalWindowMass s 2 := frequently_atTop.1 (h m) k
  choose pick hp value hsep hcost using hFind
  let ν : ℕ → ℕ := Nat.rec (pick 0 0) (fun m n ↦ pick (m + 1) (n + 1))
  let key : ℕ → ℕ := Nat.rec 0 (fun m _ ↦ ν m + 1)
  let s (m : ℕ) := value m (key m)
  have hPick (m : ℕ) : ν m = pick m (key m) := by
    cases m <;> rfl
  refine ⟨ν, s, strictMono_nat_of_lt_succ (fun m ↦ ?_), fun i ↦ ?_, fun m ↦ ?_⟩
  · exact Nat.lt_of_succ_le (hp (m + 1) (ν m + 1))
  · apply tendsto_atTop_mono (fun m ↦ ?_) tendsto_natCast_atTop_atTop
    rw [hPick m]
    exact hsep m (key m) i
  rw [hPick m]
  exact hcost m (key m)

/-- If each persistent translated window can be promoted to a fixed window
with the common profile cost, finitely many profiles cover every persistent
local mass. The residual conclusion supplies small local windows independently
of any total neck energy statement. -/
theorem exists_maximal_longitudinalWindows
    (u : ℕ → Strip P input output) {A χ : ℝ} (hA : ∀ n, (u n).energy ≤ A) (hχ : 0 < χ)
    (hPromote : ∀ (τ : ℕ → ℕ), StrictMono τ → ∀ (s : ℕ → ℝ) {d : ℝ}, 0 < d →
      (∀ᶠ n in atTop, d ≤ (u (τ n)).longitudinalWindowMass (s n) 2) →
      ∃ (ρ : ℕ → ℕ) (R : ℝ), StrictMono ρ ∧ 0 < R ∧
        ∀ᶠ n in atTop, χ ≤ (u (τ (ρ n))).longitudinalWindowMass (s (ρ n)) R) :
    ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ) (R : Fin N → ℝ), StrictMono σ ∧
      (N : ℝ) * χ ≤ A ∧ (∀ i, 0 < R i) ∧
      (∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop) ∧
      (∀ i, ∀ᶠ n in atTop, χ ≤ (u (σ n)).longitudinalWindowMass (c i n) (R i)) ∧
      ∀ d > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
        (∀ i, R₀ ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < d := by
  classical
  let Good (N : ℕ) : Prop :=
    ∃ (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ) (R : Fin N → ℝ), StrictMono σ ∧
      (∀ i, 0 < R i) ∧
      (∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop) ∧
      ∀ i, ∀ᶠ n in atTop, χ ≤ (u (σ n)).longitudinalWindowMass (c i n) (R i)
  have hGood (N : ℕ) (h : Good N) : (N : ℝ) * χ ≤ A := by
    obtain ⟨σ, c, R, _, _, hsep, hcost⟩ := h
    exact longitudinalWindow_count_mul_cost_le (u ∘ σ) (fun n ↦ hA (σ n)) c R hsep hcost
  obtain ⟨M, hM⟩ := exists_nat_gt (A / χ)
  have hNle (N : ℕ) (h : Good N) : N ≤ M := by
    have hn : (N : ℝ) ≤ (M : ℝ) := ((le_div_iff₀ hχ).2 (hGood N h)).trans hM.le
    exact Nat.cast_le.1 hn
  let N := Nat.findGreatest Good M
  have hEmpty : Good 0 := ⟨id, Fin.elim0, Fin.elim0, strictMono_id,
    (fun i ↦ Fin.elim0 i), (fun i ↦ Fin.elim0 i), fun i ↦ Fin.elim0 i⟩
  have hChoose : Good N := Nat.findGreatest_spec (Nat.zero_le M) hEmpty
  have hBound := hGood N hChoose
  obtain ⟨σ, c, R, hσ, hRad, hSep, hCost⟩ := hChoose
  refine ⟨N, σ, c, R, hσ, hBound, hRad, hSep, hCost, ?_⟩
  intro d hd
  by_contra! hBad
  have hFar (B : ℝ) : ∃ᶠ n in atTop, ∃ s : ℝ,
      (∀ i, B ≤ |s - c i n|) ∧ d ≤ (u (σ n)).longitudinalWindowMass s 2 := by
    exact (not_eventually.1 (hBad (max B 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))).mono
      fun n hn ↦ by
        push Not at hn
        obtain ⟨s, hR, hmass⟩ := hn
        exact ⟨s, fun i ↦ (le_max_left _ _).trans (hR i), hmass⟩
  obtain ⟨ν, s, hν, hEscape, hMass⟩ := choose_strictly_increasing_with_escaping_windows (u ∘ σ) c hFar
  obtain ⟨ρ, S, hρ, hS, hNew⟩ :=
    hPromote (σ ∘ ν) (hσ.comp hν) s hd (Eventually.of_forall hMass)
  let τ := ν ∘ ρ
  let c' : Fin (N + 1) → ℕ → ℝ := Fin.snoc (fun i n ↦ c i (τ n)) (s ∘ ρ)
  let R' : Fin (N + 1) → ℝ := Fin.snoc R S
  have hτ : StrictMono τ := hν.comp hρ
  have hLarger : Good (N + 1) := by
    refine ⟨σ ∘ τ, c', R', hσ.comp hτ, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simpa only [R', Fin.snoc_last] using hS
      simpa only [R', Fin.snoc_castSucc] using hRad k
    · intro i j
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · intro h
          exact (h rfl).elim
        intro _
        simpa only [c', Fin.snoc_last, Fin.snoc_castSucc, Function.comp_def, τ] using
          (hEscape j).comp hρ.tendsto_atTop
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · intro _
        simpa only [c', Fin.snoc_last, Fin.snoc_castSucc, Function.comp_def, τ,
          abs_sub_comm] using (hEscape i).comp hρ.tendsto_atTop
      intro hij
      simpa only [c', Fin.snoc_castSucc, Function.comp_def] using
        (hSep i j (fun h ↦ hij (congrArg Fin.castSucc h))).comp hτ.tendsto_atTop
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [c', R', τ, Function.comp_def, Fin.snoc_last] using hNew
    simpa only [c', R', τ, Function.comp_def, Fin.snoc_castSucc] using
      (hτ.tendsto_atTop.eventually (hCost j))
  exact (Nat.not_succ_le_self N) (Nat.le_findGreatest (hNle _ hLarger) hLarger)

end JainFirst.Floer
