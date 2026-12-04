module

public import JainFirst.Unconditional.CrossBlock.Compactness.Basic
public import JainFirst.Unconditional.CrossBlock.Compactness.Interfaces
public import JainFirst.Unconditional.CrossBlock.Compactness.PrincipalLevel
public import JainFirst.NativeStripPositiveProfile
public import JainFirst.NativeStripSeparatedWindows
public import JainFirst.NativeStripOrderedWindows
public import JainFirst.NativeStripShiftMass
public import JainFirst.Native.GluingConstantStrip
import all JainFirst.StripBubbleAccounting
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling

/-!
# Persistent and selected profiles of strip sequences confined to a compact region

Package P6 of `research/agents/cross_block_bubbles/compactness/PLAN.md`: zero-Hamiltonian confined versions of
`exists_nativeStrip_profile_of_positive_window` (Floer/NativeStripPersistentProfile:46) and
`exists_nativeStrip_selected_profiles` (Floer/NativeStripSelectedProfiles:131).

* The profile structure is `ConfinedSelectedStripProfile` of `Interfaces.lean` (the fields of
  `NativeSelectedStripProfile` without `straightened_convergence`, with `embedded_gradient` on the actual shifted
  maps). It is not redefined here; `ConfinedSelectedStripProfile.subsequence` is the copy of
  `NativeSelectedStripProfile.subsequence`.
* A stationary zero-Hamiltonian strip has zero density (`strip_complexDensity_eq_zero_of_stationary_confined`,
  replacing NativeStripStationaryMass:26, which straightens by the chord flow): it is constant by
  `Native.Gluing.stationary_strip_map`.
* The nonstationary energy gap `hGap` is required only for strips with values in `K` (PLAN §2.4 item 10); the
  principal level produced by `exists_homogeneousStrip_principal_level_confined` takes values in `K`, and so do the
  translated strips of the sequence (`Strip.range_longitudinalShift_subset`).

Otherwise the proofs are the base proofs with the straightened fields dropped.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology Uniformity

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.Floer JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option linter.unusedSectionVars false

section Stationary

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- **Stationary zero-Hamiltonian strips have zero density.** Replaces
`hamiltonianStrip_complexDensity_eq_zero_of_stationary` (NativeStripStationaryMass:26), whose proof straightens by
the chord flow: for zero Hamiltonian a stationary strip is constant (`Native.Gluing.stationary_strip_map`), so its
native density vanishes, including its zero extension. -/
theorem strip_complexDensity_eq_zero_of_stationary_confined
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) (u : Strip P input output) (hu : ¬u.Nonstationary) :
    u.complexDensity = 0 := by
  have hmap := Native.Gluing.stationary_strip_map P hH u hu
  have hreal : stripMap u.map = fun _ : ℝ × ℝ ↦ output.val chordStart := by
    funext z
    unfold stripMap
    rw [hmap]
    rfl
  funext z
  by_cases hz : z ∈ Complex.equivRealProdCLM ⁻¹' openStrip
  · rw [Strip.complexDensity, indicator_of_mem hz]
    change stripDensity P u.map (Complex.equivRealProdCLM z) = 0
    rw [stripDensity, hreal, mfderiv_const]
    exact SmoothBundleForm.eval₂_zero_left _ _ _
  · rw [Strip.complexDensity, indicator_of_notMem hz]
    rfl

end Stationary

section Profiles

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}

/-- Taking a subsequence keeps the exact same filled maps, endpoints and concentration points on a confined selected
level. Copy of `NativeSelectedStripProfile.subsequence` (Floer/NativeStripSelectedProfiles) without the straightened
field. -/
def ConfinedSelectedStripProfile.subsequence {e : M → W}
    {input output : HamiltonianChord P L₀ L₁} {u : ℕ → Strip P input output}
    {c : ℕ → ℝ} {χ : ℝ} (p : ConfinedSelectedStripProfile e u c χ)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    ConfinedSelectedStripProfile e (u ∘ σ) (c ∘ σ) χ := by
  refine ⟨p.input, p.output, p.strip, p.concentration, p.concentration_subset,
    p.essential, p.radius, p.radius_pos, hσ.eventually p.window_mass, ?_, ?_, ?_, ?_⟩
  · intro z hz r hr
    exact hσ.eventually (p.concentration_mass z hz r hr)
  · exact Floer.V4.nativeProfileLocallyUniformOn_subsequence p.convergence hσ
  · intro K' hK' hsub
    obtain ⟨B, hB⟩ := p.embedded_gradient K' hK' hsub
    exact ⟨B, fun n ↦ hB (σ n)⟩
  intro K' hK' hsub
  exact (p.compact_mass K' hK' hsub).comp hσ

/-- Copy of the private `exists_shared_finite_subsequence` of Floer/NativeStripSelectedProfiles: one strict
subsequence along which finitely many subsequence-stable properties hold simultaneously. -/
private theorem exists_shared_finite_subsequence_confined {ι : Type*} [Fintype ι]
    (Q : ι → (ℕ → ℕ) → Prop)
    (hKeep : ∀ (i : ι) (σ : ℕ → ℕ), Q i σ → ∀ (ρ : ℕ → ℕ), StrictMono ρ → Q i (σ ∘ ρ))
    (hAdd : ∀ (i : ι) (σ : ℕ → ℕ), StrictMono σ → ∃ (ρ : ℕ → ℕ), StrictMono ρ ∧ Q i (σ ∘ ρ)) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∀ i, Q i σ := by
  classical
  have h (s : Finset ι) : ∃ σ, StrictMono σ ∧ ∀ i ∈ s, Q i σ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | @insert i s hi hs =>
      obtain ⟨σ, hσ, hP⟩ := hs
      obtain ⟨ρ, hρ, hQ⟩ := hAdd i σ hσ
      refine ⟨σ ∘ ρ, hσ.comp hρ, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hQ
      exact hKeep j σ (hP j hj) ρ hρ
  obtain ⟨σ, hσ, hs⟩ := h Finset.univ
  exact ⟨σ, hσ, fun i ↦ hs i (Finset.mem_univ i)⟩

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

omit [BoundarylessManifold I M] [SecondCountableTopology M] in
/-- **Confined persistent profile.** Copy of `exists_nativeStrip_profile_of_positive_window` for zero-Hamiltonian
strips with values in a compact set `K`, with closed labels and the nonstationary gap required only for strips with
values in `K`: a translated window with persistent positive mass has a principal-level limit or a concentration
point, and either pays a common positive cost `χ` on some fixed window. The level takes values in `K`. -/
theorem exists_nativeStrip_profile_of_positive_window_confined
    (P : StripData form) (hω : form.IsSymplectic) {e : M → W}
    (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {L₀ L₁ : Set M} (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) (hDisc : IsDiscrete (L₀ ∩ L₁))
    {K : Set M} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    (hGap : ∀ {input output : HamiltonianChord P L₀ L₁} (w : Strip P input output),
      range w.map ⊆ K → w.Nonstationary → δ ≤ w.energy) :
    ∃ χ > (0 : ℝ), ∀ {input output : HamiltonianChord P L₀ L₁}
      (u : ℕ → Strip P input output) {A : ℝ}, (∀ k, (u k).energy ≤ A) →
      (∀ k, range (u k).map ⊆ K) →
      ∀ c : ℕ → ℝ, ∀ {r m : ℝ}, 0 < m →
      (∀ᶠ k in atTop, m ≤ ∫ z in affineFootprint (c k : ℂ) 1 (complexStrip ∩ closedBall 0 r),
        (u k).complexDensity z) →
      ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (input' output' : HamiltonianChord P L₀ L₁)
        (v : Strip P input' output') (R : ℝ), StrictMono σ ∧ 0 < R ∧ ↑Z ⊆ complexStrip ∧
        (Z.Nonempty ∨ v.Nonstationary) ∧
        (∀ᶠ k in atTop, χ ≤ ∫ z in affineFootprint (c (σ k) : ℂ) 1
          (complexStrip ∩ closedBall 0 R), (u (σ k)).complexDensity z) ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ k in atTop, χ ≤
          ∫ w in affineFootprint (c (σ k) : ℂ) 1 (ball z r ∩ complexStrip),
            (u (σ k)).complexDensity w) ∧
        TendstoLocallyUniformlyOn (fun k ↦ ((u (σ k)).longitudinalShift (c (σ k))).complexMap)
          v.complexMap atTop (complexStrip \ ↑Z) ∧
        (∀ K', IsCompact K' → K' ⊆ complexStrip \ ↑Z → ∃ C, ∀ k, ∀ z ∈ K',
          ‖fderivWithin ℝ (e ∘ ((u (σ k)).longitudinalShift (c (σ k))).complexMap)
            complexStrip z‖ ≤ C) ∧
        (∀ K', IsCompact K' → K' ⊆ complexStrip \ ↑Z →
          Tendsto (fun k ↦ ∫ z in affineFootprint (c (σ k) : ℂ) 1 K', (u (σ k)).complexDensity z)
            atTop (𝓝 (∫ z in K', v.complexDensity z))) ∧
        range v.map ⊆ K := by
  obtain ⟨d, hd, hExtract⟩ := exists_homogeneousStrip_principal_level_confined P hω he he'
    hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hDisc hK
  let χ := min d (δ / 2)
  refine ⟨χ, lt_min hd (half_pos hδ), ?_⟩
  intro input output u A hA huK c r m hm hMass
  let w (k : ℕ) := (u k).longitudinalShift (c k)
  have hw (k : ℕ) : (w k).energy ≤ A :=
    ((u k).longitudinalShift_energy (c k)).trans_le (hA k)
  have hwK (k : ℕ) : range (w k).map ⊆ K := Strip.range_longitudinalShift_subset (huK k) (c k)
  obtain ⟨σ, Z, p, q, v, hσ, hZ, _, hZmass, hVal, hGrad, _, hvK, hLocal⟩ := hExtract w hw hwK
  let Kw (R : ℝ) := complexStrip ∩ closedBall (0 : ℂ) R
  have hKw (R : ℝ) : IsCompact (Kw R) :=
    (isCompact_closedBall _ _).inter_left isClosed_complexStrip
  have hMass' (V' : Set ℂ) (hV' : MeasurableSet V') (k : ℕ) :
      (∫ z in V', (w (σ k)).complexDensity z) =
        ∫ z in affineFootprint (c (σ k) : ℂ) 1 V', (u (σ k)).complexDensity z :=
    (u (σ k)).longitudinalShift_mass (c (σ k)) hV'
  have hCost : ∃ R > (0 : ℝ), (Z.Nonempty ∨ v.Nonstationary) ∧
      ∀ᶠ k in atTop, χ ≤ ∫ z in Kw R, (w (σ k)).complexDensity z := by
    by_cases hZne : Z.Nonempty
    · obtain ⟨z, hz⟩ := hZne
      let R := ‖z‖ + 1
      have hR : 0 < R := by dsimp [R]; positivity
      refine ⟨R, hR, Or.inl ⟨z, hz⟩, ?_⟩
      have hSub : ball z 1 ∩ complexStrip ⊆ Kw R := by
        intro y hy
        refine ⟨hy.2, mem_closedBall_zero_iff.2 ?_⟩
        have h := dist_triangle y z 0
        rw [dist_zero_right, dist_zero_right] at h
        have h' := mem_ball.1 hy.1
        dsimp [R]
        linarith
      filter_upwards [hZmass z hz 1 one_pos] with k hk
      exact (min_le_left _ _).trans (hk.trans (setIntegral_mono_set
        (w (σ k)).integrable_complexDensity.integrableOn
        (Eventually.of_forall (w (σ k)).complexDensity_nonneg)
        (Eventually.of_forall hSub)))
    have hZe : Z = ∅ := Finset.not_nonempty_iff_eq_empty.1 hZne
    have hSub (R : ℝ) : Kw R ⊆ complexStrip \ (Z : Set ℂ) := by
      rw [hZe, Finset.coe_empty, sdiff_empty]
      exact inter_subset_left
    have hV : v.Nonstationary := by
      by_contra hNeg
      have hZero := strip_complexDensity_eq_zero_of_stationary_confined hH v hNeg
      have h := hLocal (Kw r) (hKw r) (hSub r)
      simp only [hZero, Pi.zero_apply, integral_zero] at h
      have hOrig := hσ.tendsto_atTop.eventually hMass
      have hSmall := h.eventually (gt_mem_nhds hm)
      obtain ⟨k, hk, hk'⟩ := (hOrig.and hSmall).exists
      exact (not_lt_of_ge ((hMass' (Kw r) (hKw r).measurableSet k).symm ▸ hk)) hk'
    have hmid : δ / 2 < v.energy := (half_lt_self hδ).trans_le (hGap v hvK hV)
    obtain ⟨k, hk⟩ := (v.tendsto_native_ball_window_mass.eventually (lt_mem_nhds hmid)).exists
    let R := (k : ℝ) + 1
    refine ⟨R, by dsimp [R]; positivity, Or.inr hV, ?_⟩
    filter_upwards [(hLocal (Kw R) (hKw R) (hSub R)).eventually (lt_mem_nhds hk)] with n hn
    exact (min_le_right _ _).trans hn.le
  obtain ⟨R, hR, hEssential, hCost'⟩ := hCost
  refine ⟨σ, Z, p, q, v, R, hσ, hR, hZ, hEssential, ?_, ?_, hVal, hGrad, ?_, hvK⟩
  · filter_upwards [hCost'] with k hk
    rwa [← hMass' (Kw R) (hKw R).measurableSet k]
  · intro z hz r hr
    filter_upwards [hZmass z hz r hr] with k hk
    rw [← hMass' (ball z r ∩ complexStrip)
      (measurableSet_ball.inter isClosed_complexStrip.measurableSet) k]
    exact (min_le_left _ _).trans hk
  intro V' hV' hSub
  exact (hLocal V' hV' hSub).congr (hMass' V' hV'.measurableSet)

/-- **Confined selected profiles.** Copy of `exists_nativeStrip_selected_profiles` for zero-Hamiltonian strips with
values in a compact set `K` of a target which need not be compact, with closed labels and the nonstationary gap
required only for strips with values in `K`: a single subsequence retains finitely many ordered, separated filled
levels (`ConfinedSelectedStripProfile`), their point concentrations, and the uniform vanishing of residual local
windows far from their centers. -/
theorem exists_confined_selected_profiles
    (P : StripData form) (hω : form.IsSymplectic) {e : M → W}
    (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {L₀ L₁ : Set M} (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) (hDisc : IsDiscrete (L₀ ∩ L₁))
    {K : Set M} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ)
    (hGap : ∀ {input output : HamiltonianChord P L₀ L₁} (w : Strip P input output),
      range w.map ⊆ K → w.Nonstationary → δ ≤ w.energy) :
    ∃ χ > (0 : ℝ), ∀ {input output : HamiltonianChord P L₀ L₁}
      (u : ℕ → Strip P input output) {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      (∀ n, range (u n).map ⊆ K) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ), StrictMono σ ∧ (N : ℝ) * χ ≤ A ∧
        (∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) ∧
        (∀ᶠ n in atTop, StrictMono (fun i ↦ c i n)) ∧
        (∀ i, Nonempty (ConfinedSelectedStripProfile e (u ∘ σ) (c i) χ)) ∧
        ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
          (∀ i, R ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < ε := by
  obtain ⟨χ, hχ, hProfile⟩ := exists_nativeStrip_profile_of_positive_window_confined P hω he he'
    hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hDisc hK hδ hGap
  refine ⟨χ, hχ, ?_⟩
  intro input output u A hA huK
  have hPromote (τ : ℕ → ℕ) (_ : StrictMono τ) (d : ℕ → ℝ) {m : ℝ} (hm : 0 < m)
      (h : ∀ᶠ n in atTop, m ≤ (u (τ n)).longitudinalWindowMass (d n) 2) :
      ∃ (ρ : ℕ → ℕ) (R : ℝ), StrictMono ρ ∧ 0 < R ∧
        ∀ᶠ n in atTop, χ ≤ (u (τ (ρ n))).longitudinalWindowMass (d (ρ n)) R := by
    obtain ⟨ρ, Z, p, q, v, R, hρ, hR, hZ, hEssential, hCost, hRest⟩ :=
      hProfile (u ∘ τ) (fun n ↦ hA (τ n)) (fun n ↦ huK (τ n)) d hm h
    exact ⟨ρ, R, hρ, hR, hCost⟩
  obtain ⟨N, σ, c, R, hσ, hBudget, hR, hSep, hCost, hSmall⟩ :=
    exists_maximal_longitudinalWindows u hA hχ hPromote
  let Q (i : Fin N) (τ : ℕ → ℕ) : Prop :=
    Nonempty (ConfinedSelectedStripProfile e (u ∘ σ ∘ τ) (c i ∘ τ) χ)
  obtain ⟨τ, hτ, hAll⟩ := exists_shared_finite_subsequence_confined Q
    (fun i μ h ρ hρ ↦ by
      obtain ⟨p⟩ := h
      exact ⟨p.subsequence hρ.tendsto_atTop⟩)
    (fun i μ hμ ↦ by
      have hmass := hμ.tendsto_atTop.eventually (hCost i)
      obtain ⟨ρ, Z, p, q, v, S, hρ, hS, hZ, hEss, hCost', hCon, hVal, hGrad, hMass, _⟩ :=
        hProfile (u ∘ σ ∘ μ) (fun n ↦ hA (σ (μ n))) (fun n ↦ huK (σ (μ n))) (c i ∘ μ) hχ hmass
      exact ⟨ρ, hρ, ⟨⟨p, q, v, Z, hZ, hEss, S, hS, hCost', hCon, hVal, hGrad, hMass⟩⟩⟩)
  obtain ⟨ρ, π, hρ, hOrder, hOrdered⟩ := exists_ordered_separated_longitudinal_centers
    (fun i ↦ c i ∘ τ) (fun i j h ↦ (hSep i j h).comp hτ.tendsto_atTop)
  let ν := τ ∘ ρ
  refine ⟨N, σ ∘ ν, fun i ↦ c (π i) ∘ ν, hσ.comp (hτ.comp hρ), hBudget,
    hOrder, hOrdered, ?_, ?_⟩
  · intro i
    obtain ⟨p⟩ := hAll (π i)
    exact ⟨p.subsequence hρ.tendsto_atTop⟩
  intro ε hε
  obtain ⟨S, hS, hh⟩ := hSmall ε hε
  refine ⟨S, hS, ?_⟩
  filter_upwards [(hτ.comp hρ).tendsto_atTop.eventually hh] with n hn s hs
  apply hn s
  intro i
  obtain ⟨j, rfl⟩ := π.surjective i
  exact hs j

end Profiles

end JainFirst.Unconditional.CrossBlock.Confined
