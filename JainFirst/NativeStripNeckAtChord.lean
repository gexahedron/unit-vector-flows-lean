module

public import JainFirst.NativeStripNeckMatching
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip

/-! # Actual chord matching and no energy across a native transverse gap -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} (P : StripData form)
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {j₀ : N₀ → M} {j₁ : N₁ → M}

local notation "L₀" => range j₀
local notation "L₁" => range j₁
local notation "L₁'" => chordFlow P 0 1 ⁻¹' range j₁

/-- The fixed actual nondegenerate pair supplies the requisite chart itself.
Uniformly small local mass along the neck then matches the original
Hamiltonian end chords and gives zero limit of total original neck energy. -/
theorem hamiltonianStrip_neck_at_chord
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      P hω.isNondegenerate j₀ j₁ (chordFlow P 0))
    (hDisc : IsDiscrete (L₀ ∩ L₁'))
    {input output : HamiltonianChord P L₀ L₁}
    (g h : HamiltonianChord P L₀ L₁)
    (u : ℕ → Strip P input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (a b : ℕ → ℝ) (hab : ∀ᶠ n in atTop, a n < b n)
    (hMass : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (a n) (b n),
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (u n).complexDensity z) < ε)
    (hstart : Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u n)).slice (a n)) atTop
      (𝓝 (ContinuousMap.const ChordInterval (g.val chordStart))))
    (hfinish : Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u n)).slice (b n)) atTop
      (𝓝 (ContinuousMap.const ChordInterval (h.val chordStart)))) :
    g = h ∧ Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ Icc (0 : ℝ) 1, stripDensity P (u n).map z)
      atTop (𝓝 0) := by
  have hg : chordFlow P 0 1 (g.val chordStart) ∈ L₁ := by
    rw [chord_eq_flow P hω.isNondegenerate g chordFinish]
    exact g.property.2.1
  let p : ↥(L₀ ∩ L₁') := ⟨g.val chordStart, g.property.1, hg⟩
  have hEq := hamiltonianStrip_neck_chords_match_of_local_mass P he he' hω
    hnd.1 hnd.2.1 rfl rfl hDisc g h u hA a b (hab.mono fun _ h ↦ h.le) hMass hstart hfinish
  obtain ⟨ψ, Q, hp, hp₀, _, hI₀, hI₁, hL₀, hL₁, hForm⟩ := exists_chordFlow_endDarbouxChart P hω hnd g
  have hU : TendstoUniformlyOn
      (fun n t ↦ (chordFlowStraightenedStrip hω (u n)).map (stripParameter (a n), t))
      (fun _ ↦ (p : M)) atTop univ := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.1 hstart ε hε] with n hn t _
    let f := (chordFlowStraightenedStrip hω (u n)).slice (a n)
    let g₀ := ContinuousMap.const ChordInterval (p : M)
    change dist (g₀ t) (f t) < ε
    rw [dist_comm]
    exact (ContinuousMap.dist_apply_le_dist (f := f) (g := g₀) t).trans_lt hn
  exact ⟨hEq.1, tendsto_hamiltonianStrip_neck_energy_zero_of_local_mass P he he' hω
    hnd.1 hnd.2.1 rfl rfl hDisc p ψ hp hp₀ hForm hI₀ hI₁ hL₀ hL₁ u hA a b hab hMass hU⟩

end JainFirst.Floer.V4
