module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonTransfer
import all JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinement

/-! Native ghost lens readback directly from zero clean test mass.
No paid-core global residual premise is required. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod IR I
local notation "L" => Complex.equivRealProdCLM
local notation "aff" => StableExtraction.planeRescale

/-- A finite actual family of positive lenses admits common physical
ghost values on a single strict further selection. Each actual clean compact test has native mass tending to
zero. No premise about the total residual on all neck bands is needed. -/
theorem exists_common_native_interior_lens_values_of_zero_clean_mass
    {ι : Type} [Fintype ι] {origin : ℕ → ℕ} (hOrigin : StrictMono origin)
    (hω : form.IsSymplectic) (D : ContinuationData form)
    {e : R2 × M → W} (he : IsEmbedding e) (heS : ContMDiff IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    {s : ι → R2} (hs : ∀ i, s i ∈ A) {p₀ : M} (hp₀ : p₀ ∈ K)
    {v : ℕ → R2 → M} {V : ℕ → Set R2} (hV : ∀ n, IsOpen (V n))
    (hVA : ∀ n, V n ⊆ A) (hv : ∀ n, ContMDiffOn IR I ∞ (v n) (V n))
    (hvK : ∀ n, MapsTo (v n) (V n) K)
    (hEq : ∀ n z, z ∈ V n → LocalContinuationEquation D (v n) z)
    {c : ι → ℕ → ℂ} {d : ι → ℕ → ℝ} (hd : ∀ i n, 0 < d i n)
    (hc : ∀ i, Tendsto (c i) atTop (𝓝 (Complex.equivRealProdCLM.symm (s i))))
    (hd₀ : ∀ i, Tendsto (d i) atTop (𝓝 0))
    (F : ι → Finset ℂ)
    (hExhaust : ∀ i T, IsCompact T → T ⊆ (↑(F i) : Set ℂ)ᶜ →
      ∀ᶠ n in atTop, MapsTo (L ∘ aff (c i n) (d i n)) T (V n))
    {g : ℕ → ℂ → ℝ} (hg : ∀ n, Integrable (g n))
    (hRead : ∀ n z, L z ∈ V n → g n z = localContinuationDensity D (v n) (L z))
    (hVoid : ∀ i T, IsCompact T → T ⊆ (↑(F i) : Set ℂ)ᶜ →
      Tendsto (fun n ↦ ∫ z in StripCompactness.affineFootprint (c i n) (d i n) T, g n z)
        atTop (𝓝 0)) :
    ∃ (τ : ℕ → ℕ) (q : ι → M), StrictMono τ ∧ StrictMono (origin ∘ τ) ∧
      (∀ i, q i ∈ K) ∧
      ∀ i y, y ∉ F i →
        Tendsto (fun n ↦ v (τ n) (L (aff (c i (τ n)) (d i (τ n)) y))) atTop (𝓝 (q i)) := by
  classical
  let P (i : ι) (ψ : ℕ → ℕ) : Prop := ∃ q ∈ K, ∀ y ∉ F i,
    Tendsto (fun n ↦ v (ψ n) (L (aff (c i (ψ n)) (d i (ψ n)) y))) atTop (𝓝 q)
  have hStep (i : ι) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ P i (ψ ∘ ψ') := by
    obtain ⟨_,_,R,_,_,hXR⟩ := finite_old_lens_clean_positive_real_rays (F i)
    obtain ⟨ψ',q,hψ',hq,hvL⟩ :=
      exists_common_native_interior_neck_bypass_value hω D he heS hA hK (hs i) hp₀
        (v := v ∘ ψ) (V := V ∘ ψ) (fun n ↦ hV (ψ n))
        (fun n ↦ hVA (ψ n)) (fun n ↦ hv (ψ n)) (fun n ↦ hvK (ψ n))
        (fun n z hz ↦ hEq (ψ n) z hz)
        (c := c i ∘ ψ) (d := d i ∘ ψ) (fun n ↦ hd i (ψ n))
        ((hc i).comp hψ.tendsto_atTop) ((hd₀ i).comp hψ.tendsto_atTop)
        (F i) (hXR R le_rfl)
        (fun T hT hTF ↦ hψ.tendsto_atTop.eventually (hExhaust i T hT hTF))
        (g := g ∘ ψ) (fun n ↦ hg (ψ n)) (fun n z hz ↦ hRead (ψ n) z hz)
        (fun T hT hTF ↦ (hVoid i T hT hTF).comp hψ.tendsto_atTop)
    exact ⟨ψ',hψ',q,hq,fun y hy ↦ hvL y hy⟩
  obtain ⟨τ,hτ,hAll⟩ := simultaneous_strict_refinement (s := (Finset.univ : Finset ι)) (P := P)
    (fun i _ ψ hψ ↦ hStep i ψ hψ) (fun i _ ψ ψ' hψ' h ↦ by
      obtain ⟨q,hq,hV⟩ := h
      exact ⟨q,hq,fun y hy ↦ (hV y hy).comp hψ'.tendsto_atTop⟩)
  choose q hq hVal using fun i ↦ hAll i (Finset.mem_univ i)
  exact ⟨τ,q,hτ,hOrigin.comp hτ,hq,fun i y hy ↦ hVal i y hy⟩

/-- One actual outer source ball supplies every zero-mass ghost lens
window and does not change the given local equation. A finite actual family of positive lenses admits common physical
ghost values on a single strict further selection. Each actual clean compact test has native mass tending to
zero. No premise about the total residual on all neck bands is needed. -/
theorem exists_common_native_interior_lens_values_of_outer_ball_and_zero_clean_mass
    {ι : Type} [Fintype ι] {origin : ℕ → ℕ} (hOrigin : StrictMono origin)
    (hω : form.IsSymplectic) (D : ContinuationData form)
    {e : R2 × M → W} (he : IsEmbedding e) (heS : ContMDiff IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    {s : ι → R2} (hs : ∀ i, s i ∈ A) {p₀ : M} (hp₀ : p₀ ∈ K)
    {v : ℕ → R2 → M} {V : ℕ → Set R2} (hV : ∀ n, IsOpen (V n))
    (hVA : ∀ n, V n ⊆ A) (hv : ∀ n, ContMDiffOn IR I ∞ (v n) (V n))
    (hvK : ∀ n, MapsTo (v n) (V n) K)
    (hEq : ∀ n z, z ∈ V n → LocalContinuationEquation D (v n) z)
    {c : ι → ℕ → ℂ} {d : ι → ℕ → ℝ} (hd : ∀ i n, 0 < d i n)
    (hc : ∀ i, Tendsto (c i) atTop (𝓝 (Complex.equivRealProdCLM.symm (s i))))
    (hd₀ : ∀ i, Tendsto (d i) atTop (𝓝 0))
    (F : ι → Finset ℂ)
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    (hRatio : ∀ i, Tendsto (fun n ↦ d i n/ρ n) atTop (𝓝 0))
    {μ : ℝ} (hμ : 0 < μ)
    (hPhysical : ∀ i, ∀ᶠ n in atTop, MapsTo L (ball (c i n) (μ*ρ n)) (V n))
    {g : ℕ → ℂ → ℝ} (hg : ∀ n, Integrable (g n))
    (hRead : ∀ n z, L z ∈ V n → g n z = localContinuationDensity D (v n) (L z))
    (hVoid : ∀ i T, IsCompact T → T ⊆ (↑(F i) : Set ℂ)ᶜ →
      Tendsto (fun n ↦ ∫ z in StripCompactness.affineFootprint (c i n) (d i n) T, g n z)
        atTop (𝓝 0)) :
    ∃ (τ : ℕ → ℕ) (q : ι → M), StrictMono τ ∧ StrictMono (origin ∘ τ) ∧
      (∀ i, q i ∈ K) ∧
      ∀ i y, y ∉ F i →
        Tendsto (fun n ↦ v (τ n) (L (aff (c i (τ n)) (d i (τ n)) y))) atTop (𝓝 (q i)) := by
  have hWindows := simultaneous_interior_neck_lens_exhaustion_of_outer_balls L hd hρ hRatio hμ hPhysical
  exact exists_common_native_interior_lens_values_of_zero_clean_mass hOrigin hω D he heS hA hK
    hs hp₀ hV hVA hv hvK hEq hd hc hd₀ F (fun i T hT _ ↦ hWindows i T hT) hg hRead hVoid

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_common_native_interior_lens_values_of_zero_clean_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_common_native_interior_lens_values_of_zero_clean_mass

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_common_native_interior_lens_values_of_outer_ball_and_zero_clean_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_common_native_interior_lens_values_of_outer_ball_and_zero_clean_mass
