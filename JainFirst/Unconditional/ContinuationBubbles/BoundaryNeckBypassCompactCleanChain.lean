module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCompactOrderedZero
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCompactCleanGap

/-! Compact fixed-brane signed attachment using only fixed clean native
physical tests. The proof does not assume vanishing energy on a growing
annulus that can contain old represented bubbles. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage ContinuationCentralSmallEnergy
  StripCompactness StableExtraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000
set_option Elab.async false

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "HP" => boundaryHalfPlane

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}

theorem compact_selected_boundary_radial_mark_chain_of_zero_clean_mass
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (shift : ℕ → ℝ) (D' : ContinuationData Ω) (upper : Bool)
    (hBrane : CompactRemovalBraneAt (if upper then L₁ else L₀)) {p : R2}
    (hp : p.2 = if upper then 1 else 0)
    (hData : CompactBubbleLocalDatum u σ shift D' p)
    {x y : X} (hx : x ∈ (if upper then L₁ else L₀))
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    {m : ℕ} (hmPos : 0 < m)
    (width : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ i n, 0 < width i n) (hw₀ : ∀ i, Tendsto (width i) atTop (𝓝 0))
    (hRadial : ∀ i j, i < j → RadialBelow (width i) (width j))
    (F : SignedBoundaryNeckMiddleIndex m → Finset ℂ) :
    let B := boundarySourceAffine upper p
    let w := selectedBubbleWindowMap u σ shift
    (∀ i T, IsCompact T → T ⊆ HP \ (↑(F i) : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in originalNeckProbeFootprint B (shift n)
        (planeRescale (c n) (width i.1 n) '' T),
          continuationDensity D (u (σ n)).map z) atTop (𝓝 0)) →
    (∀ (i : Fin m) (ψ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono ψ → (∀ n, 0 < d n) →
      Tendsto d atTop (𝓝 0) →
      Tendsto (fun n ↦ width i.castSucc (ψ n)/d n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/width i.succ (ψ n)) atTop (𝓝 0) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        let Q (n : ℕ) := originalNeckProbeFootprint B (shift (ψ (κ n)))
          (planeRescale (c (ψ (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
        (∀ᶠ n in atTop, Q n ⊆ closedStrip) ∧ Tendsto (fun n ↦
          ∫ q in Q n, continuationDensity D (u ((σ ∘ ψ ∘ κ) n)).map q) atTop (𝓝 0)) →
    ∀ {parent child : ℝ → X},
      Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x) → Tendsto child atTop (𝓝 y) →
      ∀ {rParent rChild : ℝ}, 0 < rParent →
      (∀ t ∈ Ioo 0 rParent, Tendsto (fun n ↦ w n (B (c n + ((width (Fin.last m) n*t:ℝ):ℂ))))
        atTop (𝓝 (parent t))) →
      (∀ R ≥ rChild, Tendsto (fun n ↦ w n (B (c n + ((width 0 n*R:ℝ):ℂ)))) atTop (𝓝 (child R))) →
      ∃ (τ : ℕ → ℕ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
        Nonempty (NativeSignedBoundaryOrderedMarkReadout B (w ∘ τ) (c ∘ τ)
          (fun i ↦ width i ∘ τ) univ (if upper then L₁ else L₀) x y F) ∧ x = y := by
  classical
  dsimp only
  intro hVoid hCleanGap parent child hParent hChild rParent rChild hrParent hOut hIn
  obtain ⟨τ,hτ,hOrigin,⟨R⟩⟩ :=
    compact_selected_boundary_ordered_readout_of_zero_clean_mass u σ hσ shift D' upper hBrane hp hData hx
      hc hcR hmPos width hw hw₀ hRadial F hVoid hParent hChild hrParent hOut hIn
  have hEdge (i : Fin m) : R.mark i.castSucc = R.mark i.succ := by
    have h0 : i.succ ≠ 0 := Fin.succ_ne_zero _
    have hNotLast : i.castSucc ≠ Fin.last m := by
      intro heq
      have he := congrArg Fin.val heq
      change i.val = m at he
      omega
    obtain ⟨f,_,hfLim,b,hb,hfRay⟩ := R.outer i.succ h0
    obtain ⟨f',_,hf'Lim,a,hf'Ray⟩ := R.inner i.castSucc hNotLast
    symm
    exact compact_boundary_neck_marks_equal_of_original_clean_ring_mass_on_actual_rays u
      (σ ∘ τ) (shift ∘ τ) D' upper hBrane hp (hτ.tendsto_atTop.eventually hData) (R.label i.succ h0)
      (c := c ∘ τ) (ε := width i.castSucc ∘ τ) (ρ := width i.succ ∘ τ)
      (hc.comp hτ.tendsto_atTop) (fun n ↦ hw _ (τ n)) (fun n ↦ hw _ (τ n))
      ((hw₀ _).comp hτ.tendsto_atTop) ((hw₀ _).comp hτ.tendsto_atTop)
      ((hRadial _ _ (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).comp hτ.tendsto_atTop)
      (fun n ↦ hcR (τ n)) hfLim hf'Lim hb hfRay hf'Ray
      (fun ψ d hψ hd hd₀ hSmall hLarge ↦ hCleanGap i (τ ∘ ψ) d (hτ.comp hψ) hd hd₀ hSmall hLarge)
  have hMarks (k : Fin (m+1)) : R.mark k = R.mark 0 := by
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih => exact (hEdge k).symm.trans ih
  have hXY := hMarks (Fin.last m)
  rw [R.last,R.first] at hXY
  exact ⟨τ,hτ,hOrigin,⟨R⟩,hXY⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_boundary_radial_mark_chain_of_zero_clean_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_boundary_radial_mark_chain_of_zero_clean_mass
