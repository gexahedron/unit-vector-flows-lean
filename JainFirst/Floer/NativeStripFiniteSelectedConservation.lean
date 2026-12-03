module

public import JainFirst.Floer.NativeStripFiniteNeckCloseness
public import JainFirst.Floer.FiniteStripPhysicalSewnClass
public import JainFirst.Floer.NativeStripSelectedConservation
import all JainFirst.Floer.StripSelectedBodyEnergy

/-!
# Actual class and energy of a finite bubble-free selected strip family

On the actual finitely many extracted profiles, all physical necks use
those profiles' original end chords. No additional choice of levels or
comparison maps, nor any assumption of class or energy additivity, is made.
Every subsequence has a further subsequence where the moving cuts and
clocks recover the full energy and original signed relative class.
-/

@[expose] public noncomputable section

open Complex Filter Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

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

local notation "T" => Icc (0 : ℝ) 1

/-- The selected original windows of an arbitrary nonempty finite family
identify all its actual chords, and along one subsequence conserve both
full energy and signed relative class. -/
theorem exists_nativeStrip_selected_finite_class_energy
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      P hω.isNondegenerate j₀ j₁ (chordFlow P 0))
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hDisc : IsDiscrete (L₀ ∩ chordFlow P 0 1 ⁻¹' L₁))
    (retracts : SquareNeighborhoodRetracts M F L₀ L₁)
    {w : ℕ → Strip P input output} {A : ℝ} (hA : ∀ n, (w n).energy ≤ A)
    {N : ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, NativeSelectedStripProfile hω e w (c i) χ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - c i n|) → (w n).longitudinalWindowMass s 2 < ε)
    (hZ : ∀ i, (p i).concentration = ∅) :
    output = (p 0).output ∧ (∀ i : Fin N, (p i.castSucc).input = (p i.succ).output) ∧
      (p (Fin.last N)).input = input ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n ↦ (w (σ n)).energy) atTop (𝓝 (∑ i, (p i).strip.energy)) ∧
      ∀ᶠ n in atTop, (w (σ n)).polygonClass = ∑ i, (p i).strip.polygonClass := by
  obtain ⟨σ, R, hσ, hR, hRtop, hOrd, hLeft, hRight, hBody, ⟨r, _, _, hEBody, _⟩, hSmall'⟩ :=
    exists_nativeStrip_selected_movingCuts p hOrder hSmall
  let center (i : Fin (N + 1)) (n : ℕ) := c i (σ n)
  let a (i : Fin (N + 1)) (n : ℕ) := center i n - R n
  let b (i : Fin (N + 1)) (n : ℕ) := center i n + R n
  have hAB (i : Fin (N + 1)) (n : ℕ) : a i n ≤ b i n := by
    change center i n - R n ≤ center i n + R n
    linarith only [hR n]
  have hGap (i : Fin N) (n : ℕ) : b i.castSucc n < a i.succ n :=
    hOrd i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)) n
  have hMono (n : ℕ) : Monotone (fun i ↦ center i n) := by
    intro i j hij
    rcases hij.lt_or_eq with h | rfl
    · have h' := hOrd i j h n
      change center i n + R n < center j n - R n at h'
      linarith only [h', hR n]
    · rfl
  have hMassL : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ≤ a 0 n, (w (σ n)).longitudinalWindowMass s 2 < ε := by
    intro ε hε
    filter_upwards [hSmall' ε hε] with n hn s hs
    apply hn s
    intro i
    have hl := hMono n (Fin.zero_le i)
    change s ≤ center 0 n - R n at hs
    exact (by linarith only [hs, hl] : R n ≤ -(s - center i n)).trans (neg_le_abs _)
  have hMassR : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ≥ b (Fin.last N) n, (w (σ n)).longitudinalWindowMass s 2 < ε := by
    intro ε hε
    filter_upwards [hSmall' ε hε] with n hn s hs
    apply hn s
    intro i
    have hr := hMono n (Fin.le_last i)
    change center (Fin.last N) n + R n ≤ s at hs
    exact (by linarith only [hs, hr] : R n ≤ s - center i n).trans (le_abs_self _)
  have hMassM (i : Fin N) :=
    nativeStrip_local_mass_between_selected_cuts σ R hR hOrd hSmall' i.castSucc i.succ rfl
  have hE (i : Fin (N + 1)) : Tendsto (fun n ↦ ∫ z in Icc (a i n) (b i n) ×ˢ T,
      stripDensity P (w (σ n)).map z) atTop (𝓝 (p i).strip.energy) := by
    refine (hEBody i).congr fun n ↦ ?_
    rw [hZ i, (w (σ n)).mass_affine_profileCore_empty (center i n) (R n) (r n)]
  obtain ⟨hOut, hMatch, hIn, hEnergy⟩ := nativeStrip_selected_finite_neck_energy
    he he' hω hnd hL₀ hL₁ hDisc (w ∘ σ) (fun n ↦ hA (σ n)) a b hAB hGap hMassL hMassR hMassM
    (fun i ↦ (p i).output) (fun i ↦ (p i).input) hLeft hRight (fun i ↦ (p i).strip.energy) hE
  obtain ⟨hPhysL, hPhysR, hPhysM⟩ := nativeStrip_selected_finite_neck_close
    he he' hω hnd hL₀ hL₁ hDisc (w ∘ σ) (fun n ↦ hA (σ n)) a b (fun i n ↦ (hGap i n).le)
    hMassL hMassR hMassM (fun i ↦ (p i).input) hRight
  let chords : Fin (N + 2) → HamiltonianChord P L₀ L₁ := Fin.cases output (fun i ↦ (p i).input)
  have hChL (i : Fin (N + 1)) : chords i.castSucc = (p i).output := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact hOut
    · rw [show j.succ.castSucc = j.castSucc.succ from Fin.ext rfl]
      exact hMatch j
  have hChR (i : Fin (N + 1)) : chords i.succ = (p i).input := rfl
  have hChOut : chords 0 = output := rfl
  have hChIn : chords (Fin.last (N + 1)) = input :=
    (hChR (Fin.last N)).trans hIn
  let u (i : Fin (N + 1)) : Strip P (chords i.succ) (chords i.castSucc) :=
    (p i).strip.withEqualEnds (hChR i).symm (hChL i).symm
  have hBody' (i : Fin (N + 1)) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc (-R n) (R n), ∀ t : ChordInterval,
        dist ((w (σ n)).map (stripParameter (s + center i n), t)) ((u i).map (stripParameter s, t)) < ε :=
    hBody i (hZ i) ε hε
  have hPhysM' (i : Fin N) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc (stripParameter (b i.castSucc n)) (stripParameter (a i.succ n)),
        ∀ t : ChordInterval, dist ((w (σ n)).map (s, t)) ((chords i.castSucc.succ).val t) < ε := by
    simpa only [hChR, Function.comp_apply] using hPhysM i ε hε
  have hC₀ : IsCompact L₀ := hL₀ ▸ isCompact_range hnd.1.isEmbedding.continuous
  have hC₁ : IsCompact L₁ := hL₁ ▸ isCompact_range hnd.2.1.isEmbedding.continuous
  have hClass := Strip.eventually_polygonClass_eq_sum_of_finite_physical_necks retracts hC₀ hC₁
    (w ∘ σ) chords hChOut hChIn u center R hR hRtop (fun i n ↦ (hGap i n).le) hBody' hPhysL hPhysR hPhysM'
  refine ⟨hOut, hMatch, hIn, σ, hσ, hEnergy, ?_⟩
  have hC (i : Fin (N + 1)) : (u i).polygonClass = (p i).strip.polygonClass :=
    (u i).polygonClass_eq_of_map_eq (p i).strip rfl
  simpa only [hC, Function.comp_apply] using hClass

/-- No further subsequence appears in the ultimate energy limit and eventual
relative class sum of the actual nonempty bubble-free selected family. -/
theorem nativeStrip_selected_finite_class_energy
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      P hω.isNondegenerate j₀ j₁ (chordFlow P 0))
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hDisc : IsDiscrete (L₀ ∩ chordFlow P 0 1 ⁻¹' L₁))
    (retracts : SquareNeighborhoodRetracts M F L₀ L₁)
    {w : ℕ → Strip P input output} {A : ℝ} (hA : ∀ n, (w n).energy ≤ A)
    {N : ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, NativeSelectedStripProfile hω e w (c i) χ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - c i n|) → (w n).longitudinalWindowMass s 2 < ε)
    (hZ : ∀ i, (p i).concentration = ∅) :
    Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (∑ i, (p i).strip.energy)) ∧
      ∀ᶠ n in atTop, (w n).polygonClass = ∑ i, (p i).strip.polygonClass := by
  have hSub (ν : ℕ → ℕ) (hν : StrictMono ν) : ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n ↦ (w (ν (σ n))).energy) atTop (𝓝 (∑ i, (p i).strip.energy)) ∧
      ∀ᶠ n in atTop, (w (ν (σ n))).polygonClass = ∑ i, (p i).strip.polygonClass := by
    let pp (i : Fin (N + 1)) := (p i).subsequence hν.tendsto_atTop
    have hSm : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
        (∀ i, R ≤ |s - (c i ∘ ν) n|) → ((w ∘ ν) n).longitudinalWindowMass s 2 < ε := by
      intro ε hε
      obtain ⟨R, hR, hNear⟩ := hSmall ε hε
      exact ⟨R, hR, hν.tendsto_atTop.eventually hNear⟩
    obtain ⟨_, _, _, σ, hσ, hEnergy, hClass⟩ := exists_nativeStrip_selected_finite_class_energy
      he he' hω hnd hL₀ hL₁ hDisc retracts (w := w ∘ ν) (fun n ↦ hA (ν n)) pp
      (fun i j hij ↦ (hOrder i j hij).comp hν.tendsto_atTop) hSm hZ
    exact ⟨σ, hσ, hEnergy, hClass⟩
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

end JainFirst.Floer.V4
