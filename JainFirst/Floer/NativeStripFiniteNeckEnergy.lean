module

public import JainFirst.NativeStripExteriorCuts
public import JainFirst.NativeStripSeparatedWindows
public import JainFirst.Floer.HamiltonianBreakNeckCloseness
public import JainFirst.Floer.FiniteStripSelectedMass
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.HamiltonianBreakNeckCloseness

/-!
# Physical separation and exact energy for finitely many native levels

Every original gap is treated by the native no-neck theorem. The
exterior gaps begin or end at finite cuts selected from the actual original
Hamiltonian chords. No chord agreement or total-energy equality is assumed.
-/

@[expose] public noncomputable section

open Complex Filter Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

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


local notation "massAt" w:max n:max s:max => Strip.longitudinalWindowMass (w n) s 2

/-- Genuine ordered cuts and local original mass control force matching at
all internal and exterior chords, and conservation of the full energy over
an arbitrary nonempty finite set of retained original-source bodies. -/
theorem nativeStrip_selected_finite_neck_energy
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      P hω.isNondegenerate j₀ j₁ (chordFlow P 0))
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hDisc : IsDiscrete (L₀ ∩ chordFlow P 0 1 ⁻¹' L₁))
    {input output : HamiltonianChord P L₀ L₁} (w : ℕ → Strip P input output)
    {A : ℝ} (hA : ∀ n, (w n).energy ≤ A) {N : ℕ}
    (a b : Fin (N + 1) → ℕ → ℝ)
    (hBody : ∀ i n, a i n ≤ b i n)
    (hGap : ∀ (i : Fin N) n, b i.castSucc n < a i.succ n)
    (hMassL : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≤ a 0 n, massAt w n s < ε)
    (hMassR : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≥ b (Fin.last N) n, massAt w n s < ε)
    (hMassM : ∀ (i : Fin N) ε, 0 < ε → ∀ᶠ n in atTop,
      ∀ s ∈ Icc (b i.castSucc n) (a i.succ n), massAt w n s < ε)
    (L R : Fin (N + 1) → HamiltonianChord P L₀ L₁)
    (hL : ∀ i, Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (w n)).slice (a i n))
      atTop (𝓝 (Point ((L i).val chordStart))))
    (hR : ∀ i, Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (w n)).slice (b i n))
      atTop (𝓝 (Point ((R i).val chordStart))))
    (Ebody : Fin (N + 1) → ℝ)
    (hEnergy : ∀ i, Tendsto (fun n ↦ ∫ z in Icc (a i n) (b i n) ×ˢ T,
      stripDensity P (w n).map z) atTop (𝓝 (Ebody i))) :
    output = L 0 ∧ (∀ i : Fin N, R i.castSucc = L i.succ) ∧ R (Fin.last N) = input ∧
      Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (∑ i, Ebody i)) := by
  subst L₀
  subst L₁
  obtain ⟨l, r, hBounds, hOut, hIn, hTailL, hTailR⟩ :=
    exists_hamiltonianStrip_exterior_cuts hω w (a 0) (b (Fin.last N))
  have hLocalL : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (l n) (a 0 n), massAt w n s < ε :=
    fun ε hε ↦ (hMassL ε hε).mono fun _ hn s hs ↦ hn s hs.2
  have hLocalR : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (b (Fin.last N) n) (r n), massAt w n s < ε :=
    fun ε hε ↦ (hMassR ε hε).mono fun _ hn s hs ↦ hn s hs.1
  obtain ⟨hEqL, hNeckL⟩ := hamiltonianStrip_neck_at_chord P he he' hω hnd hDisc
    output (L 0) w hA l (a 0) (Eventually.of_forall fun n ↦ (hBounds n).1)
    hLocalL hOut (hL 0)
  obtain ⟨hEqR, hNeckR⟩ := hamiltonianStrip_neck_at_chord P he he' hω hnd hDisc
    (R (Fin.last N)) input w hA (b (Fin.last N)) r (Eventually.of_forall fun n ↦ (hBounds n).2)
    hLocalR (hR (Fin.last N)) hIn
  have hInner (i : Fin N) := hamiltonianStrip_neck_at_chord P he he' hω hnd hDisc
    (R i.castSucc) (L i.succ) w hA (b i.castSucc) (a i.succ)
    (Eventually.of_forall (hGap i)) (hMassM i) (hR i.castSucc) (hL i.succ)
  refine ⟨hEqL, fun i ↦ (hInner i).1, hEqR, ?_⟩
  have hWholeTailL : Tendsto (fun n ↦ ∫ z in Iic (a 0 n) ×ˢ T,
      stripDensity P (w n).map z) atTop (𝓝 0) := by
    have h := hTailL.add hNeckL
    rw [add_zero] at h
    exact h.congr fun n ↦ ((w n).left_tail_mass_eq_add_gap (hBounds n).1.le).symm
  have hWholeTailR : Tendsto (fun n ↦ ∫ z in Ici (b (Fin.last N) n) ×ˢ T,
      stripDensity P (w n).map z) atTop (𝓝 0) := by
    have h := hNeckR.add hTailR
    rw [add_zero] at h
    exact h.congr fun n ↦ ((w n).right_tail_mass_eq_gap_add (hBounds n).2.le).symm
  have hBodySum := tendsto_finsetSum Finset.univ (fun i _ ↦ hEnergy i)
  have hGapSum := tendsto_finsetSum Finset.univ (fun i _ ↦ (hInner i).2)
  have hT := (hWholeTailL.add hBodySum).add hGapSum |>.add hWholeTailR
  simp only [Finset.sum_const_zero, zero_add, add_zero] at hT
  refine hT.congr fun n ↦ ?_
  exact ((w n).energy_eq_finite_body_gap_sum (fun i ↦ a i n) (fun i ↦ b i n)
    (fun i ↦ hBody i n) (fun i ↦ (hGap i n).le)).symm

end JainFirst.Floer.V4
