module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionNormalization
public import JainFirst.Unconditional.ContinuationBubbles.InteriorLocalSphere
public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsNativeData

/-! The whole-plane branch of an actual normalized compact selected
concentration. Every graph jet, physical area and frozen structure is
read back on the same original selected family and strict refinement. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 StripCompactness ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Y" => (Dart E → Vec3)
local notation "I" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IG" => ModelWithCorners.prod IR I
local notation "L" => Complex.equivRealProdCLM
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))} {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- This reads an actual whole-plane graph after the Hofer trichotomy.
It covers the central slot and either autonomous slot with exactly the
given literal local datum, without a proxy strip sequence. -/
theorem compact_native_sphere_of_normalized
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) (D' : ContinuationData Ω)
    {p : R2} {c : ℕ → ℂ} {ε R : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (Complex.equivRealProdCLM.symm p)))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    (hR : Tendsto R atTop atTop) (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
    (hScale : let e : R2 × X → R2 × Y := Prod.map id ι
      let g := compactSelectedPhysicalGraph u σ a
      ∀ᶠ n in atTop,
        ε n * ‖fderivWithin ℝ (e ∘ g n) complexStrip (c n)‖ = 1 ∧
        ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
          ε n * ‖fderivWithin ℝ (e ∘ g n) complexStrip y‖ ≤ 2)
    (hNative : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball (Complex.equivRealProdCLM.symm p) 1,
      let w := selectedBubbleWindowMap u σ a n
      LocalContinuationEquation D' w (L z) ∧
        selectedShiftedBubbleDensity u σ a n z = localContinuationDensity D' w (L z))
    {U : Set ℂ} (hU : MeasurableSet U) (hNear : U ∈ 𝓝 (Complex.equivRealProdCLM.symm p))
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ z in U, selectedShiftedBubbleDensity u σ a n z) ≤ A) :
    let e : R2 × X → R2 × Y := Prod.map id ι
    let g := compactSelectedPhysicalGraph u σ a
    ∃ (τ : ℕ → ℕ) (Γ : ℂ → R2 × X) (s : HolomorphicSphere (D'.complexStructure.freezeSmooth (L (Complex.equivRealProdCLM.symm p)))),
      StrictMono τ ∧ ContMDiff IC IG ∞ Γ ∧ ‖fderiv ℝ (e ∘ Γ) 0‖ = 1 ∧
      (∃ x y, s.val x ≠ s.val y) ∧ 0 < s.area Ω ∧ s.area Ω ≤ A ∧
      (∀ z : ℂ, s.val (z : OnePoint ℂ) = (Γ z).2) ∧
      Tendsto (Prod.snd ∘ Γ) (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ g (τ n) ∘
        StableExtraction.planeRescale (c (τ n)) (ε (τ n))) (e ∘ Γ) atTop ∧
      ∀ x k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (extChartAt IG x ∘ g (τ n) ∘
          StableExtraction.planeRescale (c (τ n)) (ε (τ n))))
        (iteratedFDeriv ℝ k (extChartAt IG x ∘ Γ)) atTop (Γ ⁻¹' (extChartAt IG x).source) := by
  let G := Diffeomorph.refl IG (R2 × X) ∞
  have hG : (G.symm : R2 × X → R2 × X) = id := rfl
  let e : R2 × X → R2 × Y := Prod.map id ι
  let w := selectedBubbleWindowMap u σ a
  let d := selectedShiftedBubbleDensity u σ a
  have hg := (compact_bubble_graph_embedding (E := E))
  have hi := (compact_bubble_native_embedding (E := E))
  have hEq := hNative.mono fun _ h z hz ↦ (h z hz).1
  have hD := hNative.mono fun _ h z hz ↦ (h z hz).2
  have hScale' : let f (n : ℕ) := e ∘ G.symm ∘ fixedPhysicalGraph (w n) ∘ L
      ∀ᶠ n in atTop, ε n * ‖fderivWithin ℝ (f n) complexStrip (c n)‖ = 1 ∧
        ∀ z ∈ complexStrip, dist (c n) z ≤ ε n * R n →
          ε n * ‖fderivWithin ℝ (f n) complexStrip z‖ ≤ 2 := by
    simpa only [hG,Function.id_comp,
      compactSelectedPhysicalGraph,Function.comp_assoc] using hScale
  obtain ⟨τ,Γ,s,hτ,hΓ,hNorm,hNC,hpos,hbd,hRead,hInf,_,hVal,hJets⟩ :=
    exists_local_native_interior_sphere_of_normalized (D := D') hΩ G hi.isEmbedding
      hi.isImmersion.contMDiff hg.isEmbedding hg.isImmersion w isCompact_univ
      (compact_bubble_window_smooth u σ a) (fun _ ↦ mapsTo_univ _ _)
      hEq d (fun n ↦ (selected_shifted_bubble_density_control u σ a n).1)
      (fun n ↦ (selected_shifted_bubble_density_control u σ a n).2.1) hD
      hc hε hε₀ hb ht hR hShrink hScale' hU hNear hA
  refine ⟨τ,Γ,s,hτ,hΓ,hNorm,hNC,hpos,hbd,hRead,hInf,?_,?_⟩
  · simpa only [hG,Function.id_comp,
      compactSelectedPhysicalGraph,Function.comp_assoc] using hVal
  · simpa only [hG,Function.id_comp,
      compactSelectedPhysicalGraph,Function.comp_assoc] using hJets

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_native_sphere_of_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_native_sphere_of_normalized
