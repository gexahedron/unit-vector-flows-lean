module

public import JainFirst.Floer.NativeStripSelectedBreak
public import JainFirst.Floer.StripBreakCutClass
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripClassCore

/-!
# Original class and energy on the full selected subsequence

Every subsequence of two selected profiles has a further subsequence
admitting physical cut controls and no-neck energy. The underlying
component maps do not depend on these extractions. Hence both the energy
limit and the integral class agreement hold along the full selected sequence.
-/

@[expose] public noncomputable section

open Complex Filter Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

section EqualMaps

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {x y x' y' : HamiltonianChord P L₀ L₁}

/-- The integral labelled class depends on the compactified strip map and
its literal supports, not on how the identical chord endpoints are named. -/
theorem Strip.polygonClass_eq_of_map_eq (u : Strip P x y) (v : Strip P x' y')
    (h : u.map = v.map) : u.polygonClass = v.polygonClass := by
  cases u
  cases v
  cases h
  rfl

end EqualMaps

namespace V4

open StripCompactness

variable {E H M W F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {j₀ : N₀ → M} {j₁ : N₁ → M}
  {input output : HamiltonianChord P L₀ L₁}

/-- The actual selected bubble-free two-profile sequence retains its full
limiting energy and eventually the exact sum of its integral labelled
classes, without changing either of the extracted profile maps. -/
theorem nativeStrip_selected_two_level_class_energy
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      P hω.isNondegenerate j₀ j₁ (chordFlow P 0))
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hDisc : IsDiscrete (L₀ ∩ chordFlow P 0 1 ⁻¹' L₁))
    (retracts : SquareNeighborhoodRetracts M F L₀ L₁)
    {w : ℕ → Strip P input output} {A : ℝ} (hA : ∀ n, (w n).energy ≤ A)
    {c : Fin 2 → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, NativeSelectedStripProfile hω e w (c i) χ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - c i n|) → (w n).longitudinalWindowMass s 2 < ε)
    (hZ : ∀ i, (p i).concentration = ∅) :
    Tendsto (fun n ↦ (w n).energy) atTop (𝓝 ((p 0).strip.energy + (p 1).strip.energy)) ∧
      ∀ᶠ n in atTop, (w n).polygonClass = (p 0).strip.polygonClass + (p 1).strip.polygonClass := by
  have hC₀ : IsCompact L₀ := hL₀ ▸ isCompact_range hnd.1.isEmbedding.continuous
  have hC₁ : IsCompact L₁ := hL₁ ▸ isCompact_range hnd.2.1.isEmbedding.continuous
  have hSub (ν : ℕ → ℕ) (hν : StrictMono ν) : ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n ↦ (w (ν (σ n))).energy) atTop (𝓝 ((p 0).strip.energy + (p 1).strip.energy)) ∧
      ∀ᶠ n in atTop, (w (ν (σ n))).polygonClass = (p 0).strip.polygonClass + (p 1).strip.polygonClass := by
    let pp (i : Fin 2) := (p i).subsequence hν.tendsto_atTop
    have hZ' (i : Fin 2) : (pp i).concentration = ∅ := hZ i
    have hSm : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
        (∀ i, R ≤ |s - (c i ∘ ν) n|) → ((w ∘ ν) n).longitudinalWindowMass s 2 < ε := by
      intro ε hε
      obtain ⟨R, hR, hNear⟩ := hSmall ε hε
      exact ⟨R, hR, hν.tendsto_atTop.eventually hNear⟩
    obtain ⟨σ, g, u, v, hσ, hu, hv, _, _, hE, hCuts⟩ :=
      exists_nativeStrip_selected_two_level_break he he' hω hnd hL₀ hL₁ hDisc
        (w := w ∘ ν) (fun n ↦ hA (ν n)) pp
        (fun i j hij ↦ (hOrder i j hij).comp hν.tendsto_atTop) hSm hZ'
    have heU : u.energy = (p 0).strip.energy := by
      unfold Strip.energy
      change u.map = (p 0).strip.map at hu
      rw [hu]
    have heV : v.energy = (p 1).strip.energy := by
      unfold Strip.energy
      change v.map = (p 1).strip.map at hv
      rw [hv]
    have hClass := Strip.eventually_polygonClass_eq_two_level_of_cut_controls retracts hC₀ hC₁
      (fun n ↦ w (ν (σ n))) u v hCuts
    refine ⟨σ, hσ, ?_, ?_⟩
    · simpa only [heU, heV, Function.comp_apply] using hE
    · have hcu := u.polygonClass_eq_of_map_eq (p 0).strip hu
      have hcv := v.polygonClass_eq_of_map_eq (p 1).strip hv
      simpa only [hcu, hcv] using hClass
  constructor
  · refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    by_contra hb
    obtain ⟨ν, hν, hv⟩ := extraction_of_frequently_atTop (not_eventually.1 hb)
    obtain ⟨σ, _, hE, _⟩ := hSub ν hν
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hE ε hε).exists
    exact hv (σ n) hn
  · by_contra hb
    obtain ⟨ν, hν, hv⟩ := extraction_of_frequently_atTop (not_eventually.1 hb)
    obtain ⟨σ, _, _, hClass⟩ := hSub ν hν
    obtain ⟨n, hn⟩ := hClass.exists
    exact hv (σ n) hn

end V4
end JainFirst.Floer
