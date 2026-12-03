module

public import JainFirst.Floer.NativeStripPersistentProfile
public import JainFirst.NativeStripSeparatedWindows
public import JainFirst.NativeStripOrderedWindows
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling

/-!
# A simultaneous selected native profile family on the literal pair

Arbitrary fixed nondegenerate compact brane supports can be used, in
particular the literal intermediate graph supports. A single subsequence
retains all its filled levels, point concentrations and the uniform
vanishing of residual local windows far from their centers.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology Uniformity

namespace JainFirst.Floer.V4

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}

/-- A filled native level of one particular original translated sequence.
Its remaining point concentrations are represented in the same coordinates. -/
structure NativeSelectedStripProfile
    (hω : form.IsSymplectic) (e : M → W)
    {sourceInput sourceOutput : HamiltonianChord P L₀ L₁}
    (u : ℕ → Strip P sourceInput sourceOutput)
    (c : ℕ → ℝ) (χ : ℝ) where
  input : HamiltonianChord P L₀ L₁
  output : HamiltonianChord P L₀ L₁
  strip : Strip P input output
  concentration : Finset ℂ
  concentration_subset : ↑concentration ⊆ complexStrip
  essential : concentration.Nonempty ∨ strip.Nonstationary
  radius : ℝ
  radius_pos : 0 < radius
  window_mass : ∀ᶠ n in atTop, χ ≤ (u n).longitudinalWindowMass (c n) radius
  concentration_mass : ∀ z ∈ concentration, ∀ r > 0, ∀ᶠ n in atTop, χ ≤
    ∫ w in affineFootprint (c n : ℂ) 1 (ball z r ∩ complexStrip), (u n).complexDensity w
  convergence : TendstoLocallyUniformlyOn (fun n ↦ ((u n).longitudinalShift (c n)).complexMap)
    strip.complexMap atTop (complexStrip \ ↑concentration)
  straightened_convergence : TendstoLocallyUniformlyOn
    (fun n ↦ (chordFlowStraightenedStrip hω ((u n).longitudinalShift (c n))).complexMap)
    (chordFlowStraightenedStrip hω strip).complexMap atTop (complexStrip \ ↑concentration)
  embedded_gradient : ∀ K, IsCompact K → K ⊆ complexStrip \ ↑concentration →
    ∃ B, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘
        (chordFlowStraightenedStrip hω ((u n).longitudinalShift (c n))).complexMap)
        complexStrip z‖ ≤ B
  compact_mass : ∀ K, IsCompact K → K ⊆ complexStrip \ ↑concentration →
    Tendsto (fun n ↦ ∫ z in affineFootprint (c n : ℂ) 1 K, (u n).complexDensity z)
      atTop (𝓝 (∫ z in K, strip.complexDensity z))

theorem nativeProfileLocallyUniformOn_subsequence {A B : Type*} [TopologicalSpace A] [UniformSpace B]
    {u : ℕ → A → B} {v : A → B} {U : Set A} (h : TendstoLocallyUniformlyOn u v atTop U)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    TendstoLocallyUniformlyOn (u ∘ σ) v atTop U := by
  intro W hW x hx
  obtain ⟨K, hK, hlocal⟩ := h W hW x hx
  exact ⟨K, hK, hσ.eventually hlocal⟩

/-- Taking a subsequence keeps the exact same filled maps, endpoints and
concentration points on that level. -/
def NativeSelectedStripProfile.subsequence
    {hω : form.IsSymplectic} {e : M → W}
    {input output : HamiltonianChord P L₀ L₁}
    {u : ℕ → Strip P input output}
    {c : ℕ → ℝ} {χ : ℝ}
    (p : NativeSelectedStripProfile hω e u c χ)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    NativeSelectedStripProfile hω e (u ∘ σ) (c ∘ σ) χ := by
  refine ⟨p.input, p.output, p.strip, p.concentration, p.concentration_subset,
    p.essential, p.radius, p.radius_pos, hσ.eventually p.window_mass, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz r hr
    exact hσ.eventually (p.concentration_mass z hz r hr)
  · exact nativeProfileLocallyUniformOn_subsequence p.convergence hσ
  · exact nativeProfileLocallyUniformOn_subsequence p.straightened_convergence hσ
  · intro K hK hsub
    obtain ⟨B, hB⟩ := p.embedded_gradient K hK hsub
    exact ⟨B, fun n ↦ hB (σ n)⟩
  intro K hK hsub
  exact (p.compact_mass K hK hsub).comp hσ

private theorem exists_shared_finite_subsequence {ι : Type*} [Fintype ι]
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
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]


/-- The selected ordered actual profile family of any fixed native pair
with a uniform positive nonstationary energy gap. Each member is produced
by the original translated maps and densities, not by a supplied compactification. -/
theorem exists_nativeStrip_selected_profiles
    (hω : form.IsSymplectic) {e : M → W}
    (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hDisc : IsDiscrete (chordInitialPoints P L₀ L₁))
    {δ : ℝ} (hδ : 0 < δ)
    (hGap : ∀ {input output : HamiltonianChord P L₀ L₁} (u : Strip P input output),
      u.Nonstationary → δ ≤ u.energy) :
    ∃ χ > (0 : ℝ), ∀ {input output : HamiltonianChord P L₀ L₁}
      (u : ℕ → Strip P input output) {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ), StrictMono σ ∧ (N : ℝ) * χ ≤ A ∧
        (∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) ∧
        (∀ᶠ n in atTop, StrictMono (fun i ↦ c i n)) ∧
        (∀ i, Nonempty (NativeSelectedStripProfile hω e (u ∘ σ) (c i) χ)) ∧
        ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
          (∀ i, R ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < ε := by
  obtain ⟨χ, hχ, hProfile⟩ := exists_nativeStrip_profile_of_positive_window hω he he'
    hj₀ hj₁ hL₀ hL₁ hDisc hδ hGap
  refine ⟨χ, hχ, ?_⟩
  intro input output u A hA
  have hPromote (τ : ℕ → ℕ) (_ : StrictMono τ) (d : ℕ → ℝ) {m : ℝ} (hm : 0 < m)
      (h : ∀ᶠ n in atTop, m ≤ (u (τ n)).longitudinalWindowMass (d n) 2) :
      ∃ (ρ : ℕ → ℕ) (R : ℝ), StrictMono ρ ∧ 0 < R ∧
        ∀ᶠ n in atTop, χ ≤ (u (τ (ρ n))).longitudinalWindowMass (d (ρ n)) R := by
    obtain ⟨ρ, Z, p, q, v, R, hρ, hR, hZ, hEssential, hCost, hRest⟩ :=
      hProfile (u ∘ τ) (fun n ↦ hA (τ n)) d hm h
    exact ⟨ρ, R, hρ, hR, hCost⟩
  obtain ⟨N, σ, c, R, hσ, hBudget, hR, hSep, hCost, hSmall⟩ :=
    exists_maximal_longitudinalWindows u hA hχ hPromote
  let Q (i : Fin N) (τ : ℕ → ℕ) : Prop :=
    Nonempty (NativeSelectedStripProfile hω e (u ∘ σ ∘ τ) (c i ∘ τ) χ)
  obtain ⟨τ, hτ, hAll⟩ := exists_shared_finite_subsequence Q
    (fun i μ h ρ hρ ↦ by
      obtain ⟨p⟩ := h
      exact ⟨p.subsequence hρ.tendsto_atTop⟩)
    (fun i μ hμ ↦ by
      have hmass := hμ.tendsto_atTop.eventually (hCost i)
      obtain ⟨ρ, Z, p, q, v, S, hρ, hS, hZ, hEss, hCost', hCon, hVal, hStr, hGrad, hMass⟩ :=
        hProfile (u ∘ σ ∘ μ) (fun n ↦ hA (σ (μ n))) (c i ∘ μ) hχ hmass
      exact ⟨ρ, hρ, ⟨⟨p, q, v, Z, hZ, hEss, S, hS, hCost', hCon, hVal, hStr, hGrad, hMass⟩⟩⟩)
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


end JainFirst.Floer.V4
