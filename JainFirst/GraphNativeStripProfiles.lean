module

public import JainFirst.GraphNativeStripEnergyGap
public import JainFirst.NativeStripSeparatedWindows
public import JainFirst.NativeStripOrderedWindows
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling

/-! # Simultaneous ordered native strip levels and their actual concentrations -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology Uniformity

namespace JainFirst.Floer.V4

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}

local notation "modelS" => sphereProductModel (Dart E)
local notation "formS" => sphereProductForm (Dart E)
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
local notation "Label" => Option V2.Label
local notation "L" X => V2.decoratedLabels G X

/-- A filled native level of one particular original translated sequence.
Its remaining point concentrations are represented in the same coordinates. -/
structure GraphNativeStripProfile
    {P : StripData (I := modelS) formS} {X Y : Label}
    {sourceInput sourceOutput : HamiltonianChord (I := modelS) P (L X) (L Y)}
    (u : ℕ → Strip (I := modelS) (L₀ := L X) (L₁ := L Y) P sourceInput sourceOutput)
    (c : ℕ → ℝ) (χ : ℝ) where
  input : HamiltonianChord (I := modelS) P (L X) (L Y)
  output : HamiltonianChord (I := modelS) P (L X) (L Y)
  strip : Strip (I := modelS) (L₀ := L X) (L₁ := L Y) P input output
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
      ‖fderivWithin ℝ (sphereProductInclusion (Dart E) ∘
        (chordFlowStraightenedStrip hω ((u n).longitudinalShift (c n))).complexMap)
        complexStrip z‖ ≤ B
  compact_mass : ∀ K, IsCompact K → K ⊆ complexStrip \ ↑concentration →
    Tendsto (fun n ↦ ∫ z in affineFootprint (c n : ℂ) 1 K, (u n).complexDensity z)
      atTop (𝓝 (∫ z in K, strip.complexDensity z))

private theorem locallyUniformOn_subsequence {A B : Type*} [TopologicalSpace A] [UniformSpace B]
    {u : ℕ → A → B} {v : A → B} {U : Set A} (h : TendstoLocallyUniformlyOn u v atTop U)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    TendstoLocallyUniformlyOn (u ∘ σ) v atTop U := by
  intro W hW x hx
  obtain ⟨K, hK, hlocal⟩ := h W hW x hx
  exact ⟨K, hK, hσ.eventually hlocal⟩

/-- Taking a subsequence keeps the exact same filled maps, endpoints and
concentration points on that level. -/
def GraphNativeStripProfile.subsequence
    {P : StripData (I := modelS) formS} {X Y : Label}
    {input output : HamiltonianChord (I := modelS) P (L X) (L Y)}
    {u : ℕ → Strip (I := modelS) (L₀ := L X) (L₁ := L Y) P input output}
    {c : ℕ → ℝ} {χ : ℝ}
    (p : GraphNativeStripProfile (G := G) (X := X) (Y := Y) u c χ)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    GraphNativeStripProfile (G := G) (X := X) (Y := Y) (u ∘ σ) (c ∘ σ) χ := by
  refine ⟨p.input, p.output, p.strip, p.concentration, p.concentration_subset,
    p.essential, p.radius, p.radius_pos, hσ.eventually p.window_mass, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz r hr
    exact hσ.eventually (p.concentration_mass z hz r hr)
  · exact locallyUniformOn_subsequence p.convergence hσ
  · exact locallyUniformOn_subsequence p.straightened_convergence hσ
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

variable (G) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The same original subsequence supplies all finitely many actual filled
longitudinal levels, with centers in their increasing physical order. Outside
fixed-radius neighborhoods of these centers the original fixed-radius local
mass is eventually uniformly small. -/
theorem exists_roundGraphRelative_ordered_strip_profiles
    (pair : Label → Label → StripData (I := modelS) formS)
    (hH : ∀ X Y, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (X Y : Label) :
    ∃ χ > (0 : ℝ), ∀ {input output : HamiltonianChord (I := modelS) (pair X Y) (L X) (L Y)}
      (u : ℕ → Strip (I := modelS) (pair X Y) input output) {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ), StrictMono σ ∧ (N : ℝ) * χ ≤ A ∧
        (∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) ∧
        (∀ᶠ n in atTop, StrictMono (fun i ↦ c i n)) ∧
        (∀ i, Nonempty (GraphNativeStripProfile (G := G) (X := X) (Y := Y) (u ∘ σ) (c i) χ)) ∧
        ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
          (∀ i, R ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < ε := by
  obtain ⟨η, hη, hgap⟩ := exists_roundGraphRelative_nativeStrip_energyGap G φ pair hH X Y
  obtain ⟨χ, hχ, hProfile⟩ := exists_graphNativeStrip_profile_of_positive_window
    G φ (pair X Y) X Y (@Finite.of_fintype _ (roundGraphRelativePairGenerators G φ pair hH X Y))
    hη (fun u hu ↦ hgap _ _ u hu)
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
    Nonempty (GraphNativeStripProfile (G := G) (X := X) (Y := Y) (u ∘ σ ∘ τ) (c i ∘ τ) χ)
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
