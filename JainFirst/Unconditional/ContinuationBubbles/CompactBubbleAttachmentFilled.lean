module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentOuterRay
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentDescendant
import all JainFirst.Floer.Strip

/-! The outer ray of a root reads the already filled native selected
level, while every prelimit sample remains in its literal original
puncture-free source. Interior and signed boundary charts use this same
strict reindexing principle. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage
  StableExtraction StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- Recover the filled native parent value from original off-puncture
graph samples, not by claiming the approximating maps converge at
the concentrating point. -/
theorem exists_compact_selected_filled_outer_neck_ray
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    {σ : ℕ → ℕ} {s : ℕ → ℝ} {δ : ℝ} {Z : Finset R2} {v w : R2 → X}
    (hWin : NativeSelectedBubbleWindows u σ s δ univ Z v)
    {D' : ContinuationData Ω}
    (hFilled : NativePunctureRemovalOutcome D' (fun _ ↦ L₀) (fun _ ↦ L₁) univ Z v w)
    {p : R2} (hp : p ∈ Z)
    {A : ℂ → R2} (hA : Continuous A) (hinj : Injective A)
    {H : Set ℂ} (hH : IsClosed H) {q : ℂ} (hq : A q = p)
    {r : ℝ} (hr : 0 < r) (hMap : MapsTo A (H ∩ ball q r) closedStrip)
    {c : ℕ → ℂ} {ε : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 q))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hSide : ∀ n (t : ℝ), c n + (t : ℂ) ∈ H) :
    ∃ (τ : ℕ → ℕ) (ρ : ℕ → ℝ), StrictMono τ ∧
      (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ε (τ n) / ρ n) atTop (𝓝 0) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
        Tendsto (fun n ↦ selectedBubbleWindowMap u (σ ∘ τ) (s ∘ τ) n
          (A (c (τ n) + (ρ n*t : ℝ)))) atTop (𝓝 (w p)) := by
  classical
  let O := A ⁻¹' (((Z.erase p : Finset R2) : Set R2)ᶜ)
  have hO : IsOpen O := ((Z.erase p).finite_toSet.isClosed.isOpen_compl).preimage hA
  have hqO : q ∈ O := by
    change A q ∉ Z.erase p
    rw [hq]
    exact fun h ↦ (Finset.mem_erase.1 h).1 rfl
  obtain ⟨d,hd,hdo⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hqO)
  let R := min r d
  have hR : 0 < R := lt_min hr hd
  have hShape (z : ℂ) (hz : z ∈ H ∩ ball q R) : A z ∈ closedStrip :=
    hMap ⟨hz.1,ball_subset_ball (min_le_left _ _) hz.2⟩
  have hActual : MapsTo A ((H ∩ ball q R) \ {q}) (closedStrip \ (Z : Set R2)) := by
    intro z hz
    refine ⟨hShape z hz.1,?_⟩
    intro hzZ
    have hnz : z ≠ q := fun he ↦ hz.2 (mem_singleton_iff.2 he)
    have hpz : A z ≠ p := fun he ↦ hnz (hinj (he.trans hq.symm))
    have hzo : z ∈ O := hdo (ball_subset_ball (min_le_right _ _) hz.1.2)
    exact hzo (Finset.mem_erase.2 ⟨hpz,hzZ⟩)
  have hAL : Tendsto A (𝓝[H] q) (𝓝[closedStrip] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hA.tendsto' q p hq).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin (s := H) (a := q),
      nhdsWithin_le_nhds (ball_mem_nhds q hR)] with z hz hz'
    exact hShape z ⟨hz,hz'⟩
  have hpS : p ∈ closedStrip := hFilled.punctures_in_strip hp
  have hw : ContinuousWithinAt (w ∘ A) H q := by
    have hh := (hFilled.smooth.continuousOn p hpS).tendsto.comp hAL
    change Tendsto (w ∘ A) (𝓝[H] q) (𝓝 (w (A q)))
    rwa [hq]
  have hVal : TendstoLocallyUniformlyOn
      (fun n ↦ selectedBubbleWindowMap u σ s n ∘ A) (w ∘ A) atTop ((H ∩ ball q R) \ {q}) :=
    (hWin.values_off.comp A hActual hA.continuousOn).congr_right
      (fun z hz ↦ (hFilled.eq_off (hActual hz)).symm)
  obtain ⟨τ,ρ,hτ,hρ,hρ₀,hRatio,hOut⟩ :=
    exists_compact_neck_outer_ray_refinement hH hR hw hVal hc hε hε₀ hSide
  exact ⟨τ,ρ,hτ,hρ,hρ₀,hRatio,fun t ht ↦ by simp only [Function.comp_apply,hq] at hOut; exact hOut t ht⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_selected_filled_outer_neck_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_selected_filled_outer_neck_ray
