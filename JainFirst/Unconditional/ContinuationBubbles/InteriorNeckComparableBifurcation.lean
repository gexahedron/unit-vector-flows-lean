module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableContinuation
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableSmallerNative
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore
public import JainFirst.LagrangianBoundaryEnergy

/-! The actual original-data interior comparable-scale bifurcation:
one genuine nonconstant comparable-scale sphere or smaller original
native concentration. Both outcomes retain the chosen physical chart. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000

variable {E H M W Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "P" => ({0} : Set ℂ)ᶜ
local notation "aff" => StableExtraction.planeRescale

/-- The actual comparable-scale interior neck with a charged fixed-relative
ball produces either a nonconstant sphere at its own scale, or a genuine
original-energy charge on an o(comparable-scale) physical ball away from
the collapsed inner coordinate. -/
theorem exists_native_comparable_sphere_or_smaller_charge
    (hω : form.IsSymplectic) (D : ContinuationData form)
    {i : M → Y} (hi : IsEmbedding i) (hiS : ContMDiff I 𝓘(ℝ,Y) ∞ i)
    {e : R2 × M → W} (he : IsEmbedding e) (hei : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    {v : ℕ → R2 → M} {V : ℕ → Set R2} (hV : ∀ n, IsOpen (V n))
    (hVA : ∀ n, V n ⊆ A) (hv : ∀ n, ContMDiffOn IR I ∞ (v n) (V n))
    (hvK : ∀ n, MapsTo (v n) (V n) K)
    (hEq : ∀ n z, z ∈ V n → LocalContinuationEquation D (v n) z)
    {c x : ℕ → ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hRadius : ∀ n, ‖x n-c n‖ = d n)
    {p : R2} (hc : Tendsto c atTop (𝓝 (Complex.equivRealProdCLM.symm p))) (hd0 : Tendsto d atTop (𝓝 0))
    (hExhaust : ∀ T : Set ℂ, IsCompact T → T ⊆ P →
      ∀ᶠ n in atTop, MapsTo (L ∘ aff (c n) (d n)) T (V n))
    {g : ℕ → ℂ → ℝ} (hg : ∀ n, Integrable (g n)) (hg₀ : ∀ n z, 0 ≤ g n z)
    (hRead : ∀ n z, L z ∈ V n → g n z = localContinuationDensity D (v n) (L z))
    {B : ℝ} (hB : ∀ᶠ n in atTop, ∫ z, g n z ≤ B) {δ : ℝ} (hδ : 0 < δ)
    (hCharge : ∀ᶠ n in atTop, δ ≤ ∫ z in ball (x n) (d n/4), g n z)
    :
    (∃ δ' > 0, ∃ (σ : ℕ → ℕ) (q : ℂ) (y : ℕ → ℂ) (r : ℕ → ℝ),
      StrictMono σ ∧ q ≠ 0 ∧ (∀ n, y n ≠ 0) ∧ Tendsto y atTop (𝓝 q) ∧
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n,
        δ' ≤ ∫ z in ball (aff (c (σ n)) (d (σ n)) (y n)) (d (σ n)*r n), g (σ n) z)) ∨
    (∃ (σ : ℕ → ℕ) (w : ℂ → R2 × M) (s : HolomorphicSphere (D.complexStructure.freezeSmooth p)),
      StrictMono σ ∧ ContMDiffOn IC IG ∞ w P ∧
      (∀ z ∈ P, s.val (z : OnePoint ℂ) = (w z).2) ∧ (∃ z y, s.val z ≠ s.val y) ∧
      δ ≤ s.area form ∧ s.area form ≤ B ∧
      Tendsto (Prod.snd ∘ w) (𝓝[≠] (0 : ℂ)) (𝓝 (s.val (0 : ℂ))) ∧
      Tendsto (Prod.snd ∘ w) (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧
      (∀ z, s.val z ∈ K) ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ e ∘ (fixedPhysicalGraph (v (σ n)) ∘ L) ∘ aff (c (σ n)) (d (σ n)))
        (e ∘ w) atTop P ∧
      (∀ q k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k
          (extChartAt IG q ∘ (fixedPhysicalGraph (v (σ n)) ∘ L) ∘ aff (c (σ n)) (d (σ n))))
        (iteratedFDeriv ℝ k (extChartAt IG q ∘ w)) atTop (P ∩ w ⁻¹' (extChartAt IG q).source)) ∧
      TendstoLocallyUniformlyOn (fun n z ↦ (d (σ n))^2 * g (σ n) (aff (c (σ n)) (d (σ n)) z))
        (boundaryAreaDensity form (Prod.snd ∘ w) univ) atTop P) := by
  classical
  by_cases hBad : ∃ S : Set ℂ, IsCompact S ∧ S ⊆ P ∧
    ¬∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ S,
      ‖fderiv ℝ (e ∘ (fixedPhysicalGraph (v n) ∘ L) ∘ aff (c n) (d n)) z‖ ≤ C
  · left
    obtain ⟨S,hS,hSP,hBS⟩ := hBad
    obtain ⟨n,hn⟩ := (hExhaust {1} isCompact_singleton (by
      intro z hz
      have h : z = 1 := by simpa using hz
      rw [h]
      simp)).exists
    have hmem : L (aff (c n) (d n) (1:ℂ)) ∈ V n := hn (mem_singleton (1 : ℂ))
    have hAK : (A ×ˢ K).Nonempty := ⟨(L (aff (c n) (d n) (1:ℂ)),
      v n (L (aff (c n) (d n) (1:ℂ)))),hVA n hmem,hvK n hmem⟩
    obtain ⟨δ',hδ',σ,q,y,r,hσ,hq,hy,hY,hrp,hR,hMass⟩ :=
      exists_native_comparable_smaller_charge_of_unbounded hω D he hei.contMDiff
        hA hK hAK hV hVA hv hvK hEq hd hd0 hExhaust hg hRead hS hSP hBS
    obtain ⟨N,hN⟩ := eventually_atTop.1 hMass
    let τ := fun n : ℕ ↦ n+N
    have hτ : StrictMono τ := fun _ _ h ↦ Nat.add_lt_add_right h _
    exact ⟨δ',hδ',σ ∘ τ,q,y ∘ τ,r ∘ τ,hσ.comp hτ,hSP hq,
      fun n ↦ hSP (hy (τ n)),hY.comp hτ.tendsto_atTop,
      fun n ↦ hrp (τ n),hR.comp hτ.tendsto_atTop,
      fun n ↦ hN (τ n) (Nat.le_add_left _ _)⟩
  · right
    have hBound (T : Set ℂ) (hT : IsCompact T) (hTP : T ⊆ P) :
        ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ T,
          ‖fderiv ℝ (e ∘ (fixedPhysicalGraph (v n) ∘ L) ∘ aff (c n) (d n)) z‖ ≤ C :=
      not_not.mp (fun h ↦ hBad ⟨T,hT,hTP,h⟩)
    exact exists_native_comparable_sphere_if_locally_bounded hω D hi hiS he hei hA hK
      hV hVA hv hvK hEq hd hRadius hc hd0 hExhaust hg hg₀ hRead hB hδ hCharge hBound

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_comparable_sphere_or_smaller_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_comparable_sphere_or_smaller_charge
