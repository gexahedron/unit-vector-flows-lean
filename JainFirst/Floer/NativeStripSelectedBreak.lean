module

public import JainFirst.Floer.NativeStripSelectedCuts
public import JainFirst.Floer.NativeStripSelectedNecks
import all JainFirst.Floer.HamiltonianBreakNeckCloseness
import all JainFirst.Floer.StripCore
import all JainFirst.NativeStripSeparatedWindows
import all JainFirst.StripLevelsMatching

/-!
# Actual attachment of a bubble-free selected two-level end

Two members of the genuine maximal local-mass profile extraction, with no
concentration points, determine an actual broken strip. On a common
subsequence, neither chord agreement, total energy conservation, nor the
compactified labelled cut comparisons are additional premises.
-/

@[expose] public noncomputable section

open Complex Filter Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

section EqualEnds

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {x y x' y' : HamiltonianChord P L₀ L₁}

/-- Read a strip with identified end chords without changing any value of
its literal compactified map or its physical equation. -/
def Strip.withEqualEnds (u : Strip P x y) (hx : x = x') (hy : y = y') : Strip P x' y' where
  map := u.map
  atOutput t := (u.atOutput t).trans (congrArg (fun g : HamiltonianChord P L₀ L₁ ↦ g.val t) hy)
  atInput t := (u.atInput t).trans (congrArg (fun g : HamiltonianChord P L₀ L₁ ↦ g.val t) hx)
  atLower := u.atLower
  atUpper := u.atUpper
  smooth := u.smooth
  equation := u.equation
  finiteEnergy := u.finiteEnergy

end EqualEnds

namespace V4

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
  {input output : HamiltonianChord P L₀ L₁}

local notation "T" => Icc (0 : ℝ) 1

/-- If the finite selected family has exactly two profiles and neither has
concentration, their same real windows yield genuine matched, nonstationary
native strips with the original exterior endpoints. The total energy tends
to the sum, and all labelled cut controls hold along the same subsequence. -/
theorem exists_nativeStrip_selected_two_level_break
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      P hω.isNondegenerate j₀ j₁ (chordFlow P 0))
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hDisc : IsDiscrete (L₀ ∩ chordFlow P 0 1 ⁻¹' L₁))
    {w : ℕ → Strip P input output} {A : ℝ} (hA : ∀ n, (w n).energy ≤ A)
    {c : Fin 2 → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, NativeSelectedStripProfile hω e w (c i) χ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - c i n|) → (w n).longitudinalWindowMass s 2 < ε)
    (hZ : ∀ i, (p i).concentration = ∅) :
    ∃ (σ : ℕ → ℕ) (middle : HamiltonianChord P L₀ L₁)
      (u : Strip P middle output) (v : Strip P input middle), StrictMono σ ∧
      u.map = (p 0).strip.map ∧ v.map = (p 1).strip.map ∧ u.Nonstationary ∧ v.Nonstationary ∧
      Tendsto (fun n ↦ (w (σ n)).energy) atTop (𝓝 (u.energy + v.energy)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, Nonempty (TwoLevelCutControl (w (σ n)) u v ε) := by
  obtain ⟨σ, R, hσ, hR, hRtop, hOrd, hLeft, hRight, hBody, ⟨r, _, _, hEBody, _⟩, hGap⟩ :=
    exists_nativeStrip_selected_movingCuts p hOrder hSmall
  let a (n : ℕ) := c 0 (σ n)
  let b (n : ℕ) := c 1 (σ n)
  have hAB (n : ℕ) : a n + R n < b n - R n := hOrd 0 1 (by decide) n
  have hM : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ∈ twoLevelRealNeckSet (a n) (b n) (R n),
        (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
          (w (σ n)).complexDensity z) < ε := by
    intro ε hε
    filter_upwards [hGap ε hε] with n hn s hs
    change (w (σ n)).longitudinalWindowMass s 2 < ε
    apply hn s
    have hl : a n ≤ b n := by linarith only [hAB n, hR n]
    rcases hs with (hs | hs) | hs
    · change s ≤ a n - R n at hs
      intro i
      fin_cases i
      · exact (by linarith only [hs] : R n ≤ -(s - a n)).trans (neg_le_abs _)
      · exact (by linarith only [hl, hs] : R n ≤ -(s - b n)).trans (neg_le_abs _)
    · change a n + R n ≤ s ∧ s ≤ b n - R n at hs
      intro i
      fin_cases i
      · exact (by linarith only [hs.1] : R n ≤ s - a n).trans (le_abs_self _)
      · exact (by linarith only [hs.2] : R n ≤ -(s - b n)).trans (neg_le_abs _)
    · change b n + R n ≤ s at hs
      intro i
      fin_cases i
      · exact (by linarith only [hl, hs] : R n ≤ s - a n).trans (le_abs_self _)
      · exact (by linarith only [hs] : R n ≤ s - b n).trans (le_abs_self _)
  have hE (i : Fin 2) : Tendsto (fun n ↦ ∫ z in
      Icc (c i (σ n) - R n) (c i (σ n) + R n) ×ˢ T, stripDensity P (w (σ n)).map z)
      atTop (𝓝 (p i).strip.energy) := by
    refine (hEBody i).congr fun n ↦ ?_
    rw [hZ i, (w (σ n)).mass_affine_profileCore_empty (c i (σ n)) (R n) (r n)]
  obtain ⟨hOut, hMatch, hIn, hEnergy⟩ := nativeStrip_selected_two_level_neck_energy
    he he' hω hnd hL₀ hL₁ hDisc (w ∘ σ) (fun n ↦ hA (σ n)) a b R hR hAB hM
    (hLeft 0) (hRight 0) (hLeft 1) (hRight 1) (hE 0) (hE 1)
  let u := (p 0).strip.withEqualEnds rfl hOut.symm
  let v := (p 1).strip.withEqualEnds hIn hMatch.symm
  have hNonstationary (i : Fin 2) : (p i).strip.Nonstationary := by
    rcases (p i).essential with h | h
    · rw [hZ i] at h
      exact (Finset.not_nonempty_empty h).elim
    · exact h
  refine ⟨σ, (p 0).input, u, v, hσ, rfl, rfl, hNonstationary 0, hNonstationary 1, hEnergy, ?_⟩
  exact Strip.eventually_twoLevelCutControl_of_local_mass he he' hω hnd.1 hnd.2.1
    hL₀ hL₁ hDisc (w ∘ σ) u v (fun n ↦ hA (σ n)) a b R hRtop
    (Eventually.of_forall fun n ↦ (hAB n).le) (hBody 0 (hZ 0)) (hBody 1 (hZ 1)) hM

end V4
end JainFirst.Floer
