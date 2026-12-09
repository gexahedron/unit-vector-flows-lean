module

public import JainFirst.Unconditional.Gluing.CollarGluing

/-!
# Gate 4, coverage (step 4): the topological reduction

Coverage (`hcover` of `gluingAtFace_of_convergence_and_coverage`) asks that every sequence
converging natively to a face is eventually glued, with lengths tending to infinity. This file
reduces it, in a space `Y` whose points have open neighbourhoods embedded openly in `ℝ` (the
one-dimensional class fibre), to:

* the continuous injective glued family `g` on `Ioi R₀` and its convergence to the face
  (`hconv`), from packages 1–3;
* preconnected "Newton neighbourhoods" `N ε R ∋ g R` (the Lyapunov–Schmidt graphs of
  `LyapunovSchmidt.lean`, mapped to `Y`);
* convergence of near-glued points: points of `N ε_k R_k` with `ε_k → 0`, `R_k → ∞` converge to
  the face (`hNGC`, the general form of `hconv`);
* closeness: a sequence converging to the face is eventually in `N ε R` for every `ε` and
  arbitrarily large `R` (`hclose`, the named hypothesis owned by gate2-close);
* from Gate 3: native limits are unique (`huniq`, `hsep`) and stable under subsequences (`hsub`).

The key point (`cover_of_preconnected_neighbourhoods`): the glued arc `g '' Ioi a` is open in `Y`
(one-dimensional invariance of domain) and its only possible boundary point in `Y` is `g a`
(`closure_image_Ioi_subset`); a preconnected `N ε₀ R` meeting the arc and avoiding `g a` lies in
the arc. No gauge fixing of length or translation is needed.
-/

@[expose] public noncomputable section

open Filter Function Set Topology

namespace JainFirst.Unconditional.Gluing

set_option autoImplicit false

variable {Y : Type*} [TopologicalSpace Y]

/-- **Closure of a glued arc.** For `g` continuous on `Ioi R₀`, `a > R₀`, if native convergence to
the face holds along `R m → ∞` and excludes convergence in `Y`, and limits in `Y` are unique,
then the closure of `g '' Ioi a` in `Y` adds at most the point `g a`. -/
theorem closure_image_Ioi_subset [FirstCountableTopology Y] (conv : (ℕ → Y) → Prop)
    (hsep : ∀ (seq : ℕ → Y) (y : Y), Tendsto seq atTop (𝓝 y) → ¬ conv seq)
    (huniq : ∀ (seq : ℕ → Y) (y y' : Y), Tendsto seq atTop (𝓝 y) →
      Tendsto seq atTop (𝓝 y') → y = y')
    {R₀ a : ℝ} (ha : R₀ < a) {g : ℝ → Y} (hcont : ContinuousOn g (Ioi R₀))
    (hconv : ∀ R : ℕ → ℝ, (∀ m, R₀ < R m) → Tendsto R atTop atTop → conv (g ∘ R)) :
    closure (g '' Ioi a) ⊆ g '' Ioi a ∪ {g a} := by
  intro z hz
  obtain ⟨seq, hseqW, hseq⟩ := mem_closure_iff_seq_limit.1 hz
  choose R hR hgR using hseqW
  by_cases hbdd : ∃ M : ℝ, ∃ᶠ m in atTop, R m ≤ M
  · obtain ⟨M, hM⟩ := hbdd
    obtain ⟨φ, hφ, hφM⟩ := extraction_of_frequently_atTop hM
    have hmem : ∀ k, (R ∘ φ) k ∈ Icc a (max a M) := fun k ↦
      ⟨(show a < R (φ k) from hR (φ k)).le, (hφM k).trans (le_max_right _ _)⟩
    obtain ⟨R', hR', ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
    have hgcont : ContinuousAt g R' :=
      hcont.continuousAt (Ioi_mem_nhds (lt_of_lt_of_le ha hR'.1))
    have h1 : Tendsto (seq ∘ (φ ∘ ψ)) atTop (𝓝 (g R')) := by
      have he : seq ∘ (φ ∘ ψ) = g ∘ ((R ∘ φ) ∘ ψ) := by
        funext k
        simp only [comp_apply, hgR]
      rw [he]
      exact hgcont.tendsto.comp hlim
    have h2 : Tendsto (seq ∘ (φ ∘ ψ)) atTop (𝓝 z) :=
      hseq.comp (hφ.comp hψ).tendsto_atTop
    have hz' : z = g R' := huniq _ _ _ h2 h1
    rcases eq_or_lt_of_le hR'.1 with h | h
    · exact Or.inr (by rw [mem_singleton_iff, hz', ← h])
    · exact Or.inl ⟨R', h, hz'.symm⟩
  · simp only [not_exists, Filter.not_frequently, not_le] at hbdd
    have hRt : Tendsto R atTop atTop :=
      tendsto_atTop.2 fun M ↦ (hbdd M).mono fun _ hm ↦ hm.le
    have hc := hconv R (fun m ↦ lt_trans ha (hR m)) hRt
    have he : g ∘ R = seq := funext hgR
    rw [he] at hc
    exact (hsep seq z hseq hc).elim

/-- **Topological coverage.** In a space whose points have open neighbourhoods embedded openly
in `ℝ`, a continuous injective glued family converging to the face, preconnected neighbourhoods
`N ε R` containing `g R` for large `R`, convergence of near-glued points to the face, and
closeness of every natively convergent sequence give coverage: every sequence converging to the
face is eventually `g R` with `R` arbitrarily large. -/
theorem cover_of_preconnected_neighbourhoods (conv : (ℕ → Y) → Prop)
    (hsub : ∀ (seq : ℕ → Y) (φ : ℕ → ℕ), StrictMono φ → conv seq → conv (seq ∘ φ))
    (hsep : ∀ (seq : ℕ → Y) (y : Y), Tendsto seq atTop (𝓝 y) → ¬ conv seq)
    (huniq : ∀ (seq : ℕ → Y) (y y' : Y), Tendsto seq atTop (𝓝 y) →
      Tendsto seq atTop (𝓝 y') → y = y')
    (hloc : ∀ v : Y, ∃ W : Set Y, IsOpen W ∧ v ∈ W ∧ ∃ φ : W → ℝ, IsOpenEmbedding φ)
    {R₀ : ℝ} {g : ℝ → Y} (hcont : ContinuousOn g (Ioi R₀)) (hinj : InjOn g (Ioi R₀))
    (hconv : ∀ R : ℕ → ℝ, (∀ m, R₀ < R m) → Tendsto R atTop atTop → conv (g ∘ R))
    (N : ℝ → ℝ → Set Y) (hN : ∀ ε R, IsPreconnected (N ε R))
    (hgN : ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, g R ∈ N ε R)
    (hNGC : ∀ (ε R : ℕ → ℝ) (y : ℕ → Y), (∀ k, 0 < ε k) → Tendsto ε atTop (𝓝 0) →
      Tendsto R atTop atTop → (∀ k, y k ∈ N (ε k) (R k)) → conv y)
    (hclose : ∀ seq, conv seq → ∀ ε > (0 : ℝ), ∀ R₁ : ℝ, ∀ᶠ m in atTop,
      ∃ R, R₁ < R ∧ seq m ∈ N ε R) :
    ∀ seq, conv seq → ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ R, R₀ < R ∧ R₁ < R ∧ g R = seq m := by
  have := FaceCollars.firstCountable_of_locallyReal hloc
  have ha : R₀ < R₀ + 1 := by linarith
  set a := R₀ + 1 with ha_def
  set W := g '' Ioi a with hW_def
  have hsubset : Ioi a ⊆ Ioi R₀ := Ioi_subset_Ioi ha.le
  have hWopen : IsOpen W :=
    isOpen_image_of_locallyReal hloc isOpen_Ioi (hcont.mono hsubset) (hinj.mono hsubset)
  have hcl := closure_image_Ioi_subset conv hsep huniq ha hcont hconv
  -- Step A: the boundary point `g a` is eventually outside `N ε₀ R`.
  have hA : ∃ ε₀ > (0 : ℝ), ∀ᶠ R in atTop, g a ∉ N ε₀ R := by
    by_contra hcon
    simp only [not_exists, not_and, Filter.not_eventually, not_not] at hcon
    have hfreq : ∀ k : ℕ, ∃ R ≥ (k : ℝ), g a ∈ N (1 / ((k : ℝ) + 1)) R := fun k ↦
      Filter.frequently_atTop.1 (hcon _ (by positivity)) k
    choose R hRk hRmem using hfreq
    have hRt : Tendsto R atTop atTop :=
      tendsto_atTop_mono hRk tendsto_natCast_atTop_atTop
    have hc := hNGC (fun k ↦ 1 / ((k : ℝ) + 1)) R (fun _ ↦ g a) (fun _ ↦ by positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat hRt hRmem
    exact hsep _ (g a) tendsto_const_nhds hc
  obtain ⟨ε₀, hε₀, hεA⟩ := hA
  -- Step B: for large `R`, the preconnected `N ε₀ R` lies in the glued arc.
  have hB : ∀ᶠ R in atTop, N ε₀ R ⊆ W := by
    filter_upwards [hεA, hgN ε₀ hε₀, eventually_gt_atTop a] with R h1 h2 h3
    refine (hN ε₀ R).subset_left_of_subset_union hWopen isClosed_closure.isOpen_compl
      (disjoint_compl_right_iff_subset.2 subset_closure) (fun y hy ↦ ?_)
      ⟨g R, h2, R, h3, rfl⟩
    by_cases hy' : y ∈ closure W
    · rcases hcl hy' with h | h
      · exact Or.inl h
      · exact absurd (mem_singleton_iff.1 h ▸ hy) h1
    · exact Or.inr hy'
  -- Step C: coverage.
  intro seq hseq R₁
  obtain ⟨RB, hRB⟩ := eventually_atTop.1 hB
  have hW : ∀ᶠ m in atTop, seq m ∈ W := (hclose seq hseq ε₀ hε₀ RB).mono
    fun m ⟨R, hR, hm⟩ ↦ hRB R hR.le hm
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop (hcon.and_eventually hW)
  have hR' : ∀ k, ∃ R, R ∈ Icc a (max a R₁) ∧ g R = seq (φ k) := by
    intro k
    obtain ⟨hnot, R, hRa, hgR⟩ := hφP k
    refine ⟨R, ⟨(show a < R from hRa).le, ?_⟩, hgR⟩
    by_contra hlt
    exact hnot ⟨R, lt_trans ha hRa, lt_of_le_of_lt (le_max_right _ _) (not_le.1 hlt), hgR⟩
  choose R hRI hgR using hR'
  obtain ⟨R', hR'I, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hRI
  have hgcont : ContinuousAt g R' :=
    hcont.continuousAt (Ioi_mem_nhds (lt_of_lt_of_le ha hR'I.1))
  have h1 : Tendsto (seq ∘ (φ ∘ ψ)) atTop (𝓝 (g R')) := by
    have he : seq ∘ (φ ∘ ψ) = g ∘ (R ∘ ψ) := by
      funext k
      simp only [comp_apply, hgR]
    rw [he]
    exact hgcont.tendsto.comp hlim
  exact hsep _ _ h1 (hsub seq (φ ∘ ψ) (hφ.comp hψ) hseq)

end JainFirst.Unconditional.Gluing
