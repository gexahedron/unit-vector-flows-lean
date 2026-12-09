module

public import JainFirst.Unconditional.CrossBlock.Compactness.SelectedCuts
public import JainFirst.Unconditional.CrossBlock.Compactness.AnalyticGap
public import JainFirst.Unconditional.CrossBlock.Mass.Budget
public import JainFirst.Floer.NativeStripSelectedCuts
import all JainFirst.StripCompactnessRescaling

/-!
# Confined retained-chain extraction (G2)

Package P8 (second file) of `research/agents/cross_block_bubbles/compactness/PLAN.md`: the acceptance statement G2,
`confinedChainExtraction` (= `ConfinedChainExtractionStatement` of `Interfaces.lean`). A bounded-energy sequence of
zero-Hamiltonian strips with values in a compact set `K` of a possibly noncompact target, between closed transverse
Lagrangian labels with finitely many chords, has a subsequence carrying a `RetainedProfileChain`
(`Mass/Budget.lean`).

Three parts:

* **Endpoint assembly** (`selected_finite_endpoints_confined`), modelled line by line on
  `prescribedHeight_selected_finite_endpoints` (Pairwise/TrineHeightSelectedEndpoints:47–121): the moving cuts of the
  ordered selected profiles (`exists_nativeStrip_selected_movingCuts_confined`), the exterior cuts
  (`exists_hamiltonianStrip_exterior_cuts_confined`) and the local mass between consecutive cuts
  (`nativeStrip_local_mass_between_selected_cuts`, base, compactness-free) feed the confined neck matching
  (`confined_neck_chords_match_of_local_mass`, P7) on every complementary neck: the exterior chords and all adjacent
  profile chords match.
* **Empty case** (`exists_retainedProfileChain_of_eventually_stationary_confined`): if no profile is selected, all
  radius-two windows are uniformly small, so the confined stationarity theorem
  (`eventually_stationary_of_all_windows_small_confined`, P7) makes the tail stationary; a stationary zero-Hamiltonian
  strip is constant (`Native.Gluing.stationary_strip_map`) with zero density, and the chain is the single stationary
  level given by one late member of the sequence (the constant strip of the plan, with the original chords), with
  empty concentration.
* **Conversion** (`ConfinedSelectedStripProfile.toRetainedProfile`): the fields `strip`, `concentration`,
  `convergence` and `compact_mass` are identical; `separated` comes from the order of the centres, `matched`,
  `output_eq` and `input_eq` from the endpoint assembly.

The nonstationary gap `hGap` of the selected profiles (P6) is the confined analytic gap
`exists_confined_analytic_energyGap` (P7); the discreteness of `L₀ ∩ L₁` comes from the finiteness of the chords
(`finite_inter_of_finite_chords`, P0). No compactness of the target or of the label carriers is used.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.Floer JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

/-! ### The single stationary level -/

section Stationary

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}

/-- A stationary zero-Hamiltonian strip reads the constant output point in complex coordinates. -/
private theorem complexMap_eq_of_not_nonstationary_confined (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    {x y : HamiltonianChord P L₀ L₁} (w : Strip P x y) (hw : ¬w.Nonstationary) (z : ℂ) :
    w.complexMap z = y.val chordStart := by
  have hmap := Native.Gluing.stationary_strip_map P hH w hw
  change stripMap w.map (Complex.equivRealProdCLM z) = _
  unfold stripMap
  rw [hmap]
  rfl

/-- **Empty case.** A strip sequence which is eventually stationary carries a retained chain with one stationary
level: a late member of the sequence itself (constant, by `Native.Gluing.stationary_strip_map`), at centre `0`, with
empty concentration and the original exterior chords. -/
theorem exists_retainedProfileChain_of_eventually_stationary_confined
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) {input output : HamiltonianChord P L₀ L₁}
    (v : ℕ → Strip P input output) (hv : ∀ᶠ n in atTop, ¬(v n).Nonstationary) :
    Nonempty (RetainedProfileChain v) := by
  obtain ⟨n₀, hn₀⟩ := hv.exists
  have hconv : TendstoLocallyUniformlyOn
      (fun n ↦ ((v n).longitudinalShift ((fun _ : ℕ ↦ (0 : ℝ)) n)).complexMap)
      (v n₀).complexMap atTop (complexStrip \ ↑(∅ : Finset ℂ)) := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn (Metric.tendstoUniformlyOn_iff.2 ?_)
    intro ε hε
    filter_upwards [hv] with n hn z _
    rw [Strip.longitudinalShift_complexMap, complexMap_eq_of_not_nonstationary_confined hH _ hn,
      complexMap_eq_of_not_nonstationary_confined hH _ hn₀, dist_self]
    exact hε
  have hmass : ∀ K', IsCompact K' → K' ⊆ complexStrip \ ↑(∅ : Finset ℂ) →
      Tendsto (fun n ↦ ∫ z in affineFootprint (((fun _ : ℕ ↦ (0 : ℝ)) n : ℝ) : ℂ) 1 K',
        (v n).complexDensity z) atTop (𝓝 (∫ z in K', (v n₀).complexDensity z)) := by
    intro K' _ _
    rw [strip_complexDensity_eq_zero_of_stationary_confined hH (v n₀) hn₀]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hv] with n hn
    rw [strip_complexDensity_eq_zero_of_stationary_confined hH (v n) hn]
    simp
  exact ⟨{
    length := 0
    center := fun _ _ ↦ 0
    profile := fun _ ↦
      { input := input
        output := output
        strip := v n₀
        concentration := ∅
        concentration_subset := by simp
        convergence := hconv
        compact_mass := hmass }
    separated := fun i j hij ↦ (hij (Subsingleton.elim (α := Fin 1) i j)).elim
    matched := fun i ↦ i.elim0
    output_eq := rfl
    input_eq := rfl }⟩

end Stationary

/-! ### Profiles, endpoints and the chain -/

section Chain

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- **Conversion.** A confined selected level is a retained profile of the same sequence at the same centres: the
fields `strip`, `concentration`, `convergence` and `compact_mass` are identical. -/
def ConfinedSelectedStripProfile.toRetainedProfile {P : StripData form} {L₀ L₁ : Set M} {e : M → W}
    {input output : HamiltonianChord P L₀ L₁} {u : ℕ → Strip P input output} {c : ℕ → ℝ} {χ : ℝ}
    (p : ConfinedSelectedStripProfile e u c χ) : RetainedProfile u c where
  input := p.input
  output := p.output
  strip := p.strip
  concentration := p.concentration
  concentration_subset := p.concentration_subset
  convergence := p.convergence
  compact_mass := p.compact_mass

/-- **Endpoint assembly, confined.** Copy of `prescribedHeight_selected_finite_endpoints`
(Pairwise/TrineHeightSelectedEndpoints:47) for zero-Hamiltonian strips with values in a compact set `K`: every
nonempty ordered family of confined selected profiles matches its original exterior chords and all adjacent profile
chords. Its concentration sets may be nonempty and the original energy bound is unrestricted. -/
theorem selected_finite_endpoints_confined
    (P : StripData form) {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {L₀ L₁ : Set M} (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) (hDisc : IsDiscrete (L₀ ∩ L₁))
    {K : Set M} (hK : IsCompact K)
    {input output : HamiltonianChord P L₀ L₁}
    {u : ℕ → Strip P input output} {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (huK : ∀ n, range (u n).map ⊆ K)
    {N : ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ConfinedSelectedStripProfile e u (c i) χ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - c i n|) → (u n).longitudinalWindowMass s 2 < η) :
    output = (p 0).output ∧
      (∀ i : Fin N, (p i.castSucc).input = (p i.succ).output) ∧
      (p (Fin.last N)).input = input := by
  obtain ⟨σ, R, _, hR, _, hOrd, hLeft, hRight, _, _, hSmall'⟩ :=
    exists_nativeStrip_selected_movingCuts_confined hH p hOrder hSmall
  let center (i : Fin (N + 1)) (n : ℕ) := c i (σ n)
  let a (i : Fin (N + 1)) (n : ℕ) := center i n - R n
  let b (i : Fin (N + 1)) (n : ℕ) := center i n + R n
  have hGap (i : Fin N) (n : ℕ) : b i.castSucc n < a i.succ n :=
    hOrd i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)) n
  have hMono (n : ℕ) : Monotone (fun i ↦ center i n) := by
    intro i j hij
    rcases hij.lt_or_eq with h | rfl
    · have h' := hOrd i j h n
      change center i n + R n < center j n - R n at h'
      linarith only [h', hR n]
    · rfl
  have hMassL : ∀ η > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ≤ a 0 n, (u (σ n)).longitudinalWindowMass s 2 < η := by
    intro η hη
    filter_upwards [hSmall' η hη] with n hn s hs
    apply hn s
    intro i
    have hl := hMono n (Fin.zero_le i)
    change s ≤ center 0 n - R n at hs
    exact (by linarith only [hs, hl] : R n ≤ -(s - center i n)).trans (neg_le_abs _)
  have hMassR : ∀ η > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ≥ b (Fin.last N) n, (u (σ n)).longitudinalWindowMass s 2 < η := by
    intro η hη
    filter_upwards [hSmall' η hη] with n hn s hs
    apply hn s
    intro i
    have hr := hMono n (Fin.le_last i)
    change center (Fin.last N) n + R n ≤ s at hs
    exact (by linarith only [hs, hr] : R n ≤ s - center i n).trans (le_abs_self _)
  have hMassM (i : Fin N) :=
    JainFirst.Floer.V4.nativeStrip_local_mass_between_selected_cuts σ R hR hOrd hSmall'
      i.castSucc i.succ rfl
  obtain ⟨l, r, hBounds, hOut, hIn, _, _⟩ :=
    exists_hamiltonianStrip_exterior_cuts_confined hH (u ∘ σ) (a 0) (b (Fin.last N))
  have hLocalL : ∀ η > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ∈ Icc (l n) (a 0 n), (u (σ n)).longitudinalWindowMass s 2 < η :=
    fun η hη ↦ (hMassL η hη).mono fun _ hn s hs ↦ hn s hs.2
  have hLocalR : ∀ η > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ∈ Icc (b (Fin.last N) n) (r n), (u (σ n)).longitudinalWindowMass s 2 < η :=
    fun η hη ↦ (hMassR η hη).mono fun _ hn s hs ↦ hn s hs.1
  have hOutEq := (confined_neck_chords_match_of_local_mass P he he' hω hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH
    hDisc hK output (p 0).output (u ∘ σ) (fun n ↦ hA (σ n)) (fun n ↦ huK (σ n)) l (a 0)
    (Eventually.of_forall fun n ↦ (hBounds n).1.le) hLocalL hOut (hLeft 0)).1
  have hInEq := (confined_neck_chords_match_of_local_mass P he he' hω hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH
    hDisc hK (p (Fin.last N)).input input (u ∘ σ) (fun n ↦ hA (σ n)) (fun n ↦ huK (σ n))
    (b (Fin.last N)) r (Eventually.of_forall fun n ↦ (hBounds n).2.le) hLocalR
    (hRight (Fin.last N)) hIn).1
  refine ⟨hOutEq, fun i ↦ ?_, hInEq⟩
  exact (confined_neck_chords_match_of_local_mass P he he' hω hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH
    hDisc hK (p i.castSucc).input (p i.succ).output (u ∘ σ) (fun n ↦ hA (σ n))
    (fun n ↦ huK (σ n)) (b i.castSucc) (a i.succ) (Eventually.of_forall fun n ↦ (hGap i n).le)
    (hMassM i) (hRight i.castSucc) (hLeft i.succ)).1

/-- **Confined retained-chain extraction (acceptance statement G2).** A bounded-energy sequence of zero-Hamiltonian
strips with values in a compact set `K` of a possibly noncompact target, between closed Lagrangian embedded labels
with finitely many transverse chords, has a subsequence carrying a retained chain of actual native limit profiles
(`RetainedProfileChain`, Mass/Budget.lean). Binders = `ConfinedChainExtractionStatement` of `Interfaces.lean`. -/
theorem confinedChainExtraction (P : StripData form) (hω : form.IsSymplectic) {e : M → W}
    (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {L₀ L₁ : Set M} (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (hFinite : Finite (HamiltonianChord P L₀ L₁))
    (hT : ∀ a b, j₀ a = j₁ b →
      IsCompl (LinearMap.range (mfderiv I₀ I j₀ a).toLinearMap)
        (LinearMap.range (mfderiv I₁ I j₁ b).toLinearMap))
    {K : Set M} (hK : IsCompact K)
    {input output : HamiltonianChord P L₀ L₁} (v : ℕ → Strip P input output) {B : ℝ}
    (hB : ∀ n, (v n).energy ≤ B) (hvK : ∀ n, range (v n).map ⊆ K) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Nonempty (RetainedProfileChain (fun n ↦ v (ψ n))) := by
  have hDisc : IsDiscrete (L₀ ∩ L₁) := (finite_inter_of_finite_chords hH hFinite).isDiscrete
  obtain ⟨η, hη, hGap⟩ :=
    exists_confined_analytic_energyGap P hω he he' hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hT hK
  obtain ⟨χ, -, hSel⟩ := exists_confined_selected_profiles P hω he he' hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH
    hDisc hK hη (fun {_ _} w hw hn ↦ hGap _ _ w hw hn)
  obtain ⟨N, σ, c, hσ, -, hOrder, -, hProf, hSmall⟩ := hSel v hB hvK
  refine ⟨σ, hσ, ?_⟩
  let p : ∀ i, ConfinedSelectedStripProfile e (v ∘ σ) (c i) χ := fun i ↦ (hProf i).some
  cases N with
  | zero =>
    have hMass : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
        (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
          ((v ∘ σ) n).complexDensity z) < ε := by
      intro ε hε
      obtain ⟨R, -, hR⟩ := hSmall ε hε
      filter_upwards [hR] with n hn s
      exact hn s fun i ↦ i.elim0
    exact exists_retainedProfileChain_of_eventually_stationary_confined hH (v ∘ σ)
      (eventually_stationary_of_all_windows_small_confined P he he' hω hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hT
        hK (v ∘ σ) (fun n ↦ hB (σ n)) (fun n ↦ hvK (σ n)) hMass)
  | succ N =>
    obtain ⟨hOut, hMatch, hIn⟩ := selected_finite_endpoints_confined P he he' hω hj₀ hj₁ hL₀ hL₁
      hC₀ hC₁ hH hDisc hK (u := v ∘ σ) (fun n ↦ hB (σ n)) (fun n ↦ hvK (σ n)) p hOrder hSmall
    have hSep (i j : Fin (N + 1)) (hij : i ≠ j) :
        Tendsto (fun n ↦ |c i n - c j n|) atTop atTop := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact tendsto_atTop_mono (fun n ↦ by rw [abs_sub_comm]; exact le_abs_self _)
          (hOrder i j h)
      · exact tendsto_atTop_mono (fun n ↦ le_abs_self _) (hOrder j i h)
    exact ⟨{
      length := N
      center := c
      profile := fun i ↦ (p i).toRetainedProfile
      separated := hSep
      matched := hMatch
      output_eq := hOut.symm
      input_eq := hIn }⟩

end Chain

end JainFirst.Unconditional.CrossBlock.Confined
