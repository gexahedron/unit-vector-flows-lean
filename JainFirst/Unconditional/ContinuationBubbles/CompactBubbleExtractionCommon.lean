module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionTerminal
public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsRefinement

/-! Finite simultaneous compact extraction: later refinements preserve
all earlier bubbles on the same original indexed maps and shifts. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationRemovable ContinuationCentralSmallEnergy ContinuationCentralEquationPassage StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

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
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "HP" => boundaryHalfPlane

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

 /-- One already extracted bubble along this entire supplied sequence. -/
def CompactNativeBubbleAlong (D' : ContinuationData Ω) (L₀ L₁ : Set X)
    (g : ℕ → ℂ → R2 × X) (p : R2) (A : ℝ) : Prop :=
  let e : R2 × X → R2 × Y := Prod.map id ι
  ∃ (c : ℕ → ℂ) (ε : ℕ → ℝ),
    (∀ n, 0 < ε n) ∧ Tendsto c atTop (𝓝 (LInv p)) ∧ Tendsto ε atTop (𝓝 0) ∧
    ((∃ Γ : ℂ → R2 × X, ContMDiff IC IG ∞ Γ ∧ CompactPhysicalSphereAt D' p A Γ ∧
        TendstoLocallyUniformly (fun n ↦ e ∘ g n ∘
          StableExtraction.planeRescale (c n) (ε n)) (e ∘ Γ) atTop ∧
        ∀ x k, TendstoLocallyUniformlyOn
          (fun n ↦ iteratedFDeriv ℝ k (extChartAt IG x ∘ g n ∘ StableExtraction.planeRescale (c n) (ε n)))
          (iteratedFDeriv ℝ k (extChartAt IG x ∘ Γ)) atTop (Γ ⁻¹' (extChartAt IG x).source)) ∨
      ∃ upper : Bool, p.2 = (if upper then 1 else 0) ∧
        ∃ Γ : ℂ → R2 × X, ContMDiffOn IC IG ∞ Γ HP ∧
          CompactPhysicalDiscAt D' (if upper then L₁ else L₀) p A Γ ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ g n ∘ boundaryAffine upper (c n).re (ε n)) (e ∘ Γ) atTop HP ∧
          ∀ x k, TendstoLocallyUniformlyOn
            (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt IG x ∘ g n ∘
              boundaryAffine upper (c n).re (ε n)) HP)
            (iteratedFDerivWithin ℝ k (extChartAt IG x ∘ Γ) HP) atTop
            (HP ∩ Γ ⁻¹' (extChartAt IG x).source))


/-- Further refining a selected sequence preserves every native area,
boundary value, centre and all original graph jets. -/
theorem CompactNativeBubbleAlong.refine
    {g : ℕ → ℂ → R2 × X} {D' : ContinuationData Ω} {p : R2} {A : ℝ}
    (h : CompactNativeBubbleAlong D' L₀ L₁ g p A)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    CompactNativeBubbleAlong D' L₀ L₁ (g ∘ τ) p A := by
  obtain ⟨c,ε,hε,hc,hε₀,hCase⟩ := h
  refine ⟨c ∘ τ,ε ∘ τ,fun n ↦ hε (τ n),hc.comp hτ.tendsto_atTop, hε₀.comp hτ.tendsto_atTop,?_⟩
  rcases hCase with hs | hd
  · obtain ⟨Γ,hΓ,hs,hV,hJ⟩ := hs
    rw [← tendstoLocallyUniformlyOn_univ] at hV
    have hV' := level_window_convergence_subsequence hV hτ
    rw [tendstoLocallyUniformlyOn_univ] at hV'
    exact Or.inl ⟨Γ,hΓ,hs,hV',fun x k ↦ level_window_convergence_subsequence (hJ x k) hτ⟩
  · obtain ⟨upper,hp,Γ,hΓ,hd,hV,hJ⟩ := hd
    exact Or.inr ⟨upper,hp,Γ,hΓ,hd,level_window_convergence_subsequence hV hτ,
      fun x k ↦ level_window_convergence_subsequence (hJ x k) hτ⟩

/-- Finite simultaneous extraction over the prescribed actual compact
ordered level windows. Each point may use a separate actual charging
neighbourhood, but every bubble uses one joined original subsequence. -/
theorem compact_native_bubbles_on_common_refinement
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {ι' : Type} [Fintype ι'] (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (a : ι' → ℕ → ℝ) (δ : ι' → ℝ) (Z : ι' → Finset R2) (v : ι' → R2 → X)
    (hWin : ∀ i, NativeSelectedBubbleWindows u σ (a i) (δ i) univ (Z i) (v i))
    (d : ι' → ContinuationData Ω)
    (hData : ∀ i p, p ∈ Z i → CompactBubbleLocalDatum u σ (a i) (d i) p)
    (U : ι' → R2 → Set ℂ) (A : ι' → R2 → ℝ)
    (hMass : ∀ i p, p ∈ Z i → MeasurableSet (U i p) ∧ U i p ∈ 𝓝 (LInv p) ∧
      ∀ᶠ n in atTop, (∫ z in U i p, selectedShiftedBubbleDensity u σ (a i) n z) ≤ A i p) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ i, NativeSelectedBubbleWindows u (σ ∘ τ) (a i ∘ τ) (δ i) univ (Z i) (v i)) ∧
      ∀ i p, p ∈ Z i →
        CompactNativeBubbleAlong (d i) L₀ L₁
          (compactSelectedPhysicalGraph u (σ ∘ τ) (a i ∘ τ)) p (A i p) := by
  let Cert (i : ι') (p : R2) (ρ : ℕ → ℕ) (a' : ℕ → ℝ) :=
    CompactNativeBubbleAlong (d i) L₀ L₁ (compactSelectedPhysicalGraph u ρ a') p (A i p)
  refine common_selected_bubble_refinement u σ hσ a δ (fun _ ↦ univ) Z v hWin Cert ?_ ?_
  · intro i p _ τ ρ _ hρ h
    exact h.refine hρ
  · intro i p hp τ hτ hWin'
    obtain ⟨hM,hN,hBd⟩ := hMass i p hp
    have hData' : CompactBubbleLocalDatum u (σ ∘ τ) (a i ∘ τ) (d i) p :=
      hτ.tendsto_atTop.eventually (hData i p hp)
    have hBd' : ∀ᶠ n in atTop, (∫ z in U i p, selectedShiftedBubbleDensity u
        (σ ∘ τ) (a i ∘ τ) n z) ≤ A i p :=
      hτ.tendsto_atTop.eventually hBd
    obtain ⟨ρ,c,ε,hρ,hε,hc,hε₀,hDone⟩ :=
      compact_native_bubble_at F b u hL hU hWin' hp (d i) hData' hM hN hBd'
    exact ⟨ρ,hρ,c,ε,hε,hc,hε₀,hDone⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactNativeBubbleAlong.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactNativeBubbleAlong.refine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_native_bubbles_on_common_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_native_bubbles_on_common_refinement
