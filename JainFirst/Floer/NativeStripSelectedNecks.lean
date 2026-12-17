module

public import JainFirst.NativeStripExteriorCuts
public import JainFirst.Floer.HamiltonianBreakNeckCloseness
public import JainFirst.Floer.StripSelectedBodyEnergy
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.HamiltonianBreakNeckCloseness

/-!
# Physical separation and exact energy for two selected native levels

All three original gaps are treated by the native no-neck theorem. The
exterior gaps begin or end at finite cuts selected from the actual original
Hamiltonian chords. No chord agreement or total-energy equality is assumed.
-/

@[expose] public noncomputable section

open Complex Filter Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "T" => Icc (0 : ℝ) 1
local notation "Point" => ContinuousMap.const ChordInterval

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {j₀ : N₀ → M} {j₁ : N₁ → M}

/-- The selected two-level cuts read the true matched exterior and interior
chords. On the same subsequence, the native total energy is the sum of the
two retained original bodies in the limit. The only analytic neck premise
is vanishing local original mass, not vanishing full neck energy. -/
theorem nativeStrip_selected_two_level_neck_energy
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      P hω.isNondegenerate j₀ j₁ (chordFlow P 0))
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hDisc : IsDiscrete (L₀ ∩ chordFlow P 0 1 ⁻¹' L₁))
    {input output leftIn leftOut rightIn rightOut : HamiltonianChord P L₀ L₁}
    (w : ℕ → Strip P input output)
    {A : ℝ} (hA : ∀ n, (w n).energy ≤ A)
    (a b R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (horder : ∀ n, a n + R n < b n - R n)
    (hMass : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ∈ twoLevelRealNeckSet (a n) (b n) (R n),
        (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
          (w n).complexDensity z) < ε)
    (hLOut : Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (w n)).slice (a n - R n))
      atTop (𝓝 (Point (leftOut.val chordStart))))
    (hLIn : Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (w n)).slice (a n + R n))
      atTop (𝓝 (Point (leftIn.val chordStart))))
    (hROut : Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (w n)).slice (b n - R n))
      atTop (𝓝 (Point (rightOut.val chordStart))))
    (hRIn : Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (w n)).slice (b n + R n))
      atTop (𝓝 (Point (rightIn.val chordStart))))
    {E₀ E₁ : ℝ}
    (hBodyL : Tendsto (fun n ↦ ∫ z in Icc (a n - R n) (a n + R n) ×ˢ T,
      stripDensity P (w n).map z) atTop (𝓝 E₀))
    (hBodyR : Tendsto (fun n ↦ ∫ z in Icc (b n - R n) (b n + R n) ×ˢ T,
      stripDensity P (w n).map z) atTop (𝓝 E₁)) :
    output = leftOut ∧ leftIn = rightOut ∧ rightIn = input ∧
      Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (E₀ + E₁)) := by
  subst L₀
  subst L₁
  obtain ⟨l, r, hBounds, hOut, hIn, hTailL, hTailR⟩ :=
    exists_hamiltonianStrip_exterior_cuts hω w (fun n ↦ a n - R n) (fun n ↦ b n + R n)
  have hLocalL : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (l n) (a n - R n),
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (w n).complexDensity z) < ε := by
    intro ε hε
    exact (hMass ε hε).mono fun n hn s hs ↦ hn s (Or.inl (Or.inl hs.2))
  have hLocalM : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (a n + R n) (b n - R n),
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (w n).complexDensity z) < ε := by
    intro ε hε
    exact (hMass ε hε).mono fun n hn s hs ↦ hn s (Or.inl (Or.inr hs))
  have hLocalR : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (b n + R n) (r n),
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (w n).complexDensity z) < ε := by
    intro ε hε
    exact (hMass ε hε).mono fun n hn s hs ↦ hn s (Or.inr hs.1)
  obtain ⟨hEqL, hNeckL⟩ := hamiltonianStrip_neck_at_chord P he he' hω hnd hDisc
    output leftOut w hA l (fun n ↦ a n - R n) (Eventually.of_forall fun n ↦ (hBounds n).1)
    hLocalL hOut hLOut
  obtain ⟨hEqM, hNeckM⟩ := hamiltonianStrip_neck_at_chord P he he' hω hnd hDisc
    leftIn rightOut w hA (fun n ↦ a n + R n) (fun n ↦ b n - R n)
    (Eventually.of_forall horder) hLocalM hLIn hROut
  obtain ⟨hEqR, hNeckR⟩ := hamiltonianStrip_neck_at_chord P he he' hω hnd hDisc
    rightIn input w hA (fun n ↦ b n + R n) r (Eventually.of_forall fun n ↦ (hBounds n).2)
    hLocalR hRIn hIn
  refine ⟨hEqL, hEqM, hEqR, ?_⟩
  have hT := hTailL.add hNeckL |>.add hBodyL |>.add hNeckM |>.add hBodyR |>.add hNeckR |>.add hTailR
  simp only [zero_add, add_zero] at hT
  refine hT.congr fun n ↦ ?_
  exact ((w n).energy_eq_seven_regions (hBounds n).1.le
    (by linarith only [hR n] : a n - R n ≤ a n + R n) (horder n).le
    (by linarith only [hR n] : b n - R n ≤ b n + R n) (hBounds n).2.le).symm

end JainFirst.Floer.V4
