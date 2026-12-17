module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy
public import Mathlib.Data.Nat.Find

/-! A finite maximality combinator for exact continuation centres. The
centre at zero is retained on every further subsequence. Only escaping
centres are charged. The particular positive-mass realization is left
to the native end-window estimate, not postulated as a compactness result. -/

@[expose] public noncomputable section

open Filter Function
open scoped Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false

/-- A common subsequence carries the central window and N escaping centres.
The escaping centres have the specified realization on that same subsequence;
pairwise divergence in particular separates every nonzero index from zero. -/
structure ContinuationCentreFamily (P : (ℕ → ℕ) → (ℕ → ℝ) → Prop) (N : ℕ) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  centre : Fin (N + 1) → ℕ → ℝ
  central : ∀ n, centre 0 n = 0
  separated : ∀ i j, i ≠ j → Tendsto (fun n ↦ |centre i n - centre j n|) atTop atTop
  realizes : ∀ i, i ≠ 0 → P subsequence (centre i)

variable {P : (ℕ → ℕ) → (ℕ → ℝ) → Prop}

/-- The count-zero witness needs no realization premise: only the central
window, not an escaping centre, is present. -/
def ContinuationCentreFamily.centralOnly (P : (ℕ → ℕ) → (ℕ → ℝ) → Prop) :
    ContinuationCentreFamily P 0 where
  subsequence := id
  strictMono := strictMono_id
  centre := fun _ _ ↦ 0
  central := fun _ ↦ rfl
  separated := fun i j h ↦ (h ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim
  realizes := fun i h ↦ (h (Fin.eq_zero i)).elim

/-- Addition of one new realized centre on a strict further subsequence
preserves the original indices, in particular the central one. -/
theorem ContinuationCentreFamily.exists_append
    {N : ℕ} (F : ContinuationCentreFamily P N) {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (hStable : ∀ σ ρ : ℕ → ℕ, StrictMono σ → StrictMono ρ → ∀ s,
      P σ s → P (σ ∘ ρ) (s ∘ ρ))
    (s : ℕ → ℝ)
    (hsep : ∀ i, Tendsto (fun n ↦ |s n - F.centre i (τ n)|) atTop atTop)
    (hs : P (F.subsequence ∘ τ) s) :
    ∃ G : ContinuationCentreFamily P (N + 1),
      G.subsequence = F.subsequence ∘ τ ∧
      (∀ i : Fin (N + 1), G.centre i.castSucc = F.centre i ∘ τ) ∧
      G.centre (Fin.last (N + 1)) = s := by
  let c : Fin (N + 1 + 1) → ℕ → ℝ := Fin.snoc (fun i ↦ F.centre i ∘ τ) s
  have hc0 : ∀ n, c 0 n = 0 := by
    intro n
    change c ((0 : Fin (N + 1)).castSucc) n = 0
    simpa only [c, Fin.snoc_castSucc, comp_apply] using F.central (τ n)
  have hcSep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop := by
    intro i j
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · intro h
        exact (h rfl).elim
      · intro _
        simpa only [c, Fin.snoc_last, Fin.snoc_castSucc, comp_apply] using hsep j
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · intro _
        simpa only [c, Fin.snoc_last, Fin.snoc_castSucc, comp_apply, abs_sub_comm] using hsep i
      · intro hij
        simpa only [c, Fin.snoc_castSucc, comp_def] using
          (F.separated i j (fun h ↦ hij (congrArg Fin.castSucc h))).comp hτ.tendsto_atTop
  have hcP : ∀ i, i ≠ 0 → P (F.subsequence ∘ τ) (c i) := by
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · intro _
      simpa only [c, Fin.snoc_last] using hs
    · intro hj
      have hj' : j ≠ 0 := fun h ↦ hj (by simpa only [h] using (show (0 : Fin (N + 1)).castSucc = 0 from rfl))
      simpa only [c, Fin.snoc_castSucc] using
        hStable _ _ F.strictMono hτ (F.centre j) (F.realizes j hj')
  refine ⟨⟨F.subsequence ∘ τ,F.strictMono.comp hτ,c,hc0,hcSep,hcP⟩,rfl,?_,?_⟩
  · intro i
    change c i.castSucc = F.centre i ∘ τ
    simp only [c, Fin.snoc_castSucc]
  · change c (Fin.last (N + 1)) = s
    simp only [c, Fin.snoc_last]

/-- From frequent masses arbitrarily far from every retained centre, extract
one strict subsequence and one centre on it with every longitudinal gap
diverging and the same positive mass lower bound. -/
theorem choose_escaping_continuation_centre
    {ι : Type*} (mass : ℕ → ℝ → ℝ) (c : ι → ℕ → ℝ) {d : ℝ}
    (h : ∀ R : ℝ, ∃ᶠ n in atTop, ∃ s : ℝ,
      (∀ i, R ≤ |s - c i n|) ∧ d ≤ mass n s) :
    ∃ (ν : ℕ → ℕ) (s : ℕ → ℝ), StrictMono ν ∧
      (∀ i, Tendsto (fun n ↦ |s n - c i (ν n)|) atTop atTop) ∧
      ∀ n, d ≤ mass (ν n) (s n) := by
  classical
  have hFind (m k : ℕ) :
      ∃ n ≥ k, ∃ s : ℝ, (∀ i, (m : ℝ) ≤ |s - c i n|) ∧ d ≤ mass n s :=
    frequently_atTop.1 (h m) k
  choose pick hp value hsep hcost using hFind
  let ν : ℕ → ℕ := Nat.rec (pick 0 0) (fun m n ↦ pick (m + 1) (n + 1))
  let key : ℕ → ℕ := Nat.rec 0 (fun m _ ↦ ν m + 1)
  let s (m : ℕ) := value m (key m)
  have hPick (m : ℕ) : ν m = pick m (key m) := by
    cases m <;> rfl
  refine ⟨ν,s,strictMono_nat_of_lt_succ (fun m ↦ ?_),fun i ↦ ?_,fun m ↦ ?_⟩
  · exact Nat.lt_of_succ_le (hp (m + 1) (ν m + 1))
  · apply tendsto_atTop_mono (fun m ↦ ?_) tendsto_natCast_atTop_atTop
    rw [hPick m]
    exact hsep m (key m) i
  rw [hPick m]
  exact hcost m (key m)

/-- The residual statement excludes persistent mass at any window whose
longitudinal distance from every selected centre tends to infinity. -/
def ContinuationCentreFamily.ResidualVanishing {N : ℕ}
    (F : ContinuationCentreFamily P N) (mass : ℕ → ℝ → ℝ) : Prop :=
  ∀ d > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
    (∀ i, R ≤ |s - F.centre i n|) → mass (F.subsequence n) s < d

/-- A maximal finite realized family has vanishing residual window mass.
The explicit realization premise is the only analytical input besides the
finite cardinality cap. In any putative extension, the subsequence is refined
and every previous centre, including zero, is kept at its original index. -/
theorem exists_maximal_continuation_centres
    (mass : ℕ → ℝ → ℝ) (cap : ℕ)
    (hcap : ∀ N, Nonempty (ContinuationCentreFamily P N) → N ≤ cap)
    (hStable : ∀ σ τ : ℕ → ℕ, StrictMono σ → StrictMono τ → ∀ s,
      P σ s → P (σ ∘ τ) (s ∘ τ))
    (hRealize : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ s : ℕ → ℝ,
      Tendsto (fun n ↦ |s n|) atTop atTop → ∀ d > (0 : ℝ),
      (∀ᶠ n in atTop, d ≤ mass (σ n) (s n)) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P (σ ∘ ρ) (s ∘ ρ)) :
    ∃ (N : ℕ) (F : ContinuationCentreFamily P N), N ≤ cap ∧
      (∀ N', Nonempty (ContinuationCentreFamily P N') → N' ≤ N) ∧
      F.ResidualVanishing mass := by
  classical
  let Good (N : ℕ) := Nonempty (ContinuationCentreFamily P N)
  let N := Nat.findGreatest Good cap
  have hGood : Good N := Nat.findGreatest_spec (Nat.zero_le cap)
    (show Good 0 from ⟨ContinuationCentreFamily.centralOnly P⟩)
  have hmax (N' : ℕ) (hN' : Good N') : N' ≤ N := Nat.le_findGreatest (hcap _ hN') hN'
  obtain ⟨F⟩ := hGood
  refine ⟨N,F,hcap _ ⟨F⟩,hmax,?_⟩
  intro d hd
  by_contra! hBad
  have hFar (b : ℝ) : ∃ᶠ n in atTop, ∃ s : ℝ,
      (∀ i, b ≤ |s - F.centre i n|) ∧ d ≤ mass (F.subsequence n) s := by
    exact (not_eventually.1 (hBad (max b 1)
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))).mono fun n hn ↦ by
      push Not at hn
      obtain ⟨s,hgap,hmass⟩ := hn
      exact ⟨s,fun i ↦ (le_max_left _ _).trans (hgap i),hmass⟩
  obtain ⟨ν,s,hν,hsep,hmass⟩ :=
    choose_escaping_continuation_centre (fun n z ↦ mass (F.subsequence n) z) F.centre hFar
  have hEscape : Tendsto (fun n ↦ |s n|) atTop atTop := by
    simpa only [F.central, sub_zero] using hsep 0
  obtain ⟨ρ,hρ,hs⟩ := hRealize (F.subsequence ∘ ν) (F.strictMono.comp hν)
    s hEscape d hd (Eventually.of_forall hmass)
  have hGap (i : Fin (N + 1)) :
      Tendsto (fun n ↦ |(s ∘ ρ) n - F.centre i ((ν ∘ ρ) n)|) atTop atTop :=
    (hsep i).comp hρ.tendsto_atTop
  obtain ⟨G, -⟩ := F.exists_append (hν.comp hρ) hStable (s ∘ ρ) hGap hs
  exact (Nat.not_succ_le_self N) (hmax (N + 1) ⟨G⟩)

/-- Cost-form corollary: one positive lower energy charge per escaping
centre and the original upper budget bound count, without charging the
central window. -/
theorem exists_maximal_continuation_centres_of_cost
    (mass : ℕ → ℝ → ℝ) {χ B : ℝ} (hχ : 0 < χ)
    (hCost : ∀ N, Nonempty (ContinuationCentreFamily P N) → (N : ℝ) * χ ≤ B)
    (hStable : ∀ σ τ : ℕ → ℕ, StrictMono σ → StrictMono τ → ∀ s,
      P σ s → P (σ ∘ τ) (s ∘ τ))
    (hRealize : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ s : ℕ → ℝ,
      Tendsto (fun n ↦ |s n|) atTop atTop → ∀ d > (0 : ℝ),
      (∀ᶠ n in atTop, d ≤ mass (σ n) (s n)) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P (σ ∘ ρ) (s ∘ ρ)) :
    ∃ (N : ℕ) (F : ContinuationCentreFamily P N), (N : ℝ) * χ ≤ B ∧
      (∀ N', Nonempty (ContinuationCentreFamily P N') → N' ≤ N) ∧
      F.ResidualVanishing mass := by
  obtain ⟨cap,hcap⟩ := exists_nat_gt (B / χ)
  have hbound (N : ℕ) (hN : Nonempty (ContinuationCentreFamily P N)) : N ≤ cap := by
    have hh : (N : ℝ) ≤ (cap : ℝ) := ((le_div_iff₀ hχ).2 (hCost N hN)).trans hcap.le
    exact Nat.cast_le.1 hh
  obtain ⟨N,F,_,hMax,hResidual⟩ :=
    exists_maximal_continuation_centres mass cap hbound hStable hRealize
  exact ⟨N,F,hCost _ ⟨F⟩,hMax,hResidual⟩

section NativeCost

open Floer MeasureTheory Set TauCeti
open scoped BigOperators Manifold ContDiff

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- A fixed native window charge for each realized escaping centre yields the
actual cardinality bound. The centre at index zero is not counted. -/
theorem ContinuationCentreFamily.cost_le_native_energy
    {N : ℕ} (F : ContinuationCentreFamily P N)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {χ B : ℝ} (hB : ∀ᶠ n in atTop, (u n).energy ≤ B)
    (hCharge : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ s : ℕ → ℝ, P σ s →
      ∃ (W : Set (ℝ × ℝ)) (R : ℝ), MeasurableSet W ∧ W ⊆ closedStrip ∧
        (∀ q ∈ W, |q.1| ≤ R) ∧ ∀ᶠ n in atTop,
          χ ≤ ∫ q in shiftedContinuationWindow (s n) W, continuationDensity D (u (σ n)).map q) :
    (N : ℝ) * χ ≤ B := by
  classical
  let c (i : Fin N) := F.centre i.succ
  have hP (i : Fin N) := F.realizes i.succ (Fin.succ_ne_zero i)
  choose W R hW hWS hR hMass using fun (i : Fin N) ↦
    hCharge F.subsequence F.strictMono (c i) (hP i)
  have hSep (i j : Fin N) (hij : i ≠ j) :
      Tendsto (fun n ↦ |c i n - c j n|) atTop atTop :=
    F.separated i.succ j.succ (fun h ↦ hij (Fin.succ_inj.mp h))
  have hSum := sum_shiftedContinuationWindow_energy_le (u ∘ F.subsequence) c W R hW hWS hR hSep
  obtain ⟨n,hm,hs,hb⟩ := ((eventually_all.2 hMass).and
    (hSum.and (F.strictMono.tendsto_atTop.eventually hB))).exists
  calc
    (N : ℝ) * χ = ∑ _ : Fin N, χ := by simp
    _ ≤ ∑ i : Fin N, ∫ q in shiftedContinuationWindow (c i n) (W i),
        continuationDensity D (u (F.subsequence n)).map q := Finset.sum_le_sum (fun i _ ↦ hm i)
    _ ≤ B := hs.trans hb

end NativeCost

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ContinuationCentreFamily.exists_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ContinuationCentreFamily.exists_append

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_maximal_continuation_centres_of_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.exists_maximal_continuation_centres_of_cost

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ContinuationCentreFamily.cost_le_native_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ContinuationCentreFamily.cost_le_native_energy
