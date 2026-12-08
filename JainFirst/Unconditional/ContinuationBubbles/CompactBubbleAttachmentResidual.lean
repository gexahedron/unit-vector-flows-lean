module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualPhysical
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessRescaling

/-! The exact selected compact marked-attachment or original physical charge alternative on interior and fixed-edge necks. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7900000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod IR I
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- Interior physical equality, or a genuinely charged original ball. -/
theorem exists_compact_selected_interior_neck_attachment_or_probe
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    {p : R2} (hp : p ∈ openStrip) (hData : CompactBubbleLocalDatum u σ s D' p) (x : X) :
    let e := compactNeckEuclideanReadback (E := E)
    let w := selectedBubbleWindowMap u σ s
    ∃ η > 0,
      ∀ {c : ℕ → ℂ} {ε ρ : ℕ → ℝ},
      Tendsto c atTop (𝓝 (LInv p)) → (∀ n, 0 < ε n) → (∀ n, 0 < ρ n) →
      Tendsto ε atTop (𝓝 0) → Tendsto ρ atTop (𝓝 0) →
      Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0) →
      ∀ {a b : ℝ}, 0 < a → 0 < b →
      (∀ᶠ n in atTop, ∀ t ∈ ({b,2*b} : Set ℝ), let z := L (c n + (ρ n*t : ℝ));
        dist (e (z,w n z)) (e (p,x)) < η) →
      ∀ {parent child : ℝ → X} {y : X},
      Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x) → Tendsto child atTop (𝓝 y) →
      (∀ t ∈ Ioo 0 (2*b/3), Tendsto (fun n ↦ w n (L (c n + (ρ n*t : ℝ)))) atTop (𝓝 (parent t))) →
      (∀ R ≥ 2*a, Tendsto (fun n ↦ w n (L (c n + (ε n*R : ℝ)))) atTop (𝓝 (child R))) →
      x = y ∨ OriginalSelectedNeckCharge u σ s L interiorNeckAnnulus
        (fun c z ↦ ball z (‖z-c‖/4)) c ε ρ a b := by
  obtain ⟨η₁,hη₁,θ,hθ,hMatch⟩ := exists_compact_selected_interior_neck_attachment u σ s D' hp hData x
  obtain ⟨η₂,hη₂,δ,hδ,hRes⟩ := compact_selected_interior_padded_mass_or_probe u σ s D' hp hData x hθ
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,?_⟩
  intro c ε ρ hc hε hρ hε₀ hρ₀ hRatio a b ha hb hAnchor parent child y hParent hChild hOut hIn
  have hOne := hAnchor.mono fun n hn ↦ (hn b (by simp)).trans_le (min_le_left η₁ η₂)
  have hTwo := hAnchor.mono fun n hn ↦ (hn (2*b) (by simp)).trans_le (min_le_right η₁ η₂)
  rcases hRes hc hε hρ hρ₀ hRatio ha hb hTwo with hMass | ⟨τ,hτ,z,hz,hS⟩
  · exact Or.inl (hMatch hc hε hρ hε₀ hρ₀ hRatio ha hb hMass hOne hParent hChild hOut hIn)
  · right
    exact original_selected_neck_charge_of_complex u (A := (L : ℂ → R2)) Complex.volume_preserving_equiv_real_prod
      Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding hδ hτ (fun n ↦ (hz n).1)
      (hS.mono fun n hn q hq ↦ Ioo_subset_Icc_self (hn hq))
      (fun n ↦ by simpa only [Complex.equivRealProdCLM.symm_apply_apply] using (hz n).2)

/-- Boundary physical equality, or a genuinely charged original signed half-ball. -/
theorem exists_compact_selected_boundary_neck_attachment_or_probe
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    (upper : Bool)
    (hBrane : CompactRemovalBraneAt (if upper then L₁ else L₀))
    {p : R2} (hp : p.2 = if upper then 1 else 0)
    (hData : CompactBubbleLocalDatum u σ s D' p) {x : X} (hx : x ∈ (if upper then L₁ else L₀)) :
    let e := compactNeckEuclideanReadback (E := E)
    let w := selectedBubbleWindowMap u σ s
    let B := boundarySourceAffine upper p
    ∃ η > 0,
      ∀ {c : ℕ → ℂ} {ε ρ : ℕ → ℝ},
      Tendsto c atTop (𝓝 0) → (∀ n, 0 < ε n) → (∀ n, 0 < ρ n) →
      Tendsto ε atTop (𝓝 0) → Tendsto ρ atTop (𝓝 0) →
      Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0) → (∀ n, (c n).im = 0) →
      ∀ {a b : ℝ}, 0 < a → 0 < b →
      (∀ᶠ n in atTop, ∀ t ∈ ({b,2*b} : Set ℝ), let z := B (c n + (ρ n*t : ℝ)); dist (e (z,w n z)) (e (p,x)) < η) →
      ∀ {parent child : ℝ → X} {y : X},
      Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x) → Tendsto child atTop (𝓝 y) →
      (∀ t ∈ Ioo 0 (2*b/3), Tendsto (fun n ↦ w n (B (c n + (ρ n*t : ℝ)))) atTop (𝓝 (parent t))) →
      (∀ R ≥ 2*a, Tendsto (fun n ↦ w n (B (c n + (ε n*R : ℝ)))) atTop (𝓝 (child R))) →
      x = y ∨ OriginalSelectedNeckCharge u σ s B boundaryNeckHalfAnnulus
        boundaryNeckProbe c ε ρ a b := by
  obtain ⟨η₁,hη₁,θ,hθ,hMatch⟩ := exists_compact_selected_boundary_neck_attachment u σ s D' upper hBrane hp hData hx
  obtain ⟨η₂,hη₂,δ,hδ,hRes⟩ := compact_selected_boundary_padded_mass_or_probe
    u σ s D' upper hBrane hp hData hx hθ
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,?_⟩
  intro c ε ρ hc hε hρ hε₀ hρ₀ hRatio hReal a b ha hb hAnchor parent child y hParent hChild hOut hIn
  have hOne := hAnchor.mono fun n hn ↦ (hn b (by simp)).trans_le (min_le_left η₁ η₂)
  have hTwo := hAnchor.mono fun n hn ↦ (hn (2*b) (by simp)).trans_le (min_le_right η₁ η₂)
  rcases hRes hc hε hρ hρ₀ hRatio hReal ha hb hTwo with hMass | ⟨τ,hτ,z,hz⟩
  · exact Or.inl (hMatch hc hε hρ hε₀ hρ₀ hRatio hReal ha hb hMass hOne hParent hChild hOut hIn)
  · right
    exact original_selected_neck_charge_of_complex u (measurePreserving_boundarySourceAffine upper p)
      (measurableEmbedding_boundarySourceAffine upper p) hδ hτ (fun n ↦ (hz n).1)
      (Eventually.of_forall fun n ↦ (hz n).2.1) (fun n ↦ (hz n).2.2)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_selected_interior_neck_attachment_or_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_selected_interior_neck_attachment_or_probe

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_selected_boundary_neck_attachment_or_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_selected_boundary_neck_attachment_or_probe
