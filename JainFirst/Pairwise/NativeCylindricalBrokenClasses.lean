module

public import JainFirst.Pairwise.NativeCylindricalBrokenNecks
public import JainFirst.Floer.ConfinedFiniteStripPhysicalSewnClass
public import JainFirst.Unconditional.CrossBlock.Compactness.ChainExtraction
import all JainFirst.Floer.StripClassCore

/-!
# Original integral classes of confined cylindrical broken strips

The actual zero-Hamiltonian sequence, selected profiles, full chords and
the two boundary labels remain fixed.  Existing confined moving cuts and
whole physical neck control supply the hypotheses of the compact-image
relative homotopy.  No class-additivity, class conservation, gluing map,
or compactness of the entire cylindrical target is assumed.

A temporary further subsequence produces the growing cuts.  Applying the
same construction to every subsequence proves the eventual class identity
on the original selected sequence itself.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalBroken

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.StripCompactness
open JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option maxErrors 1
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E H M W F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Growing cuts of the same selected bubble-free profiles give an exact
class identity along one further subsequence.  The compact comparison set
is enlarged once by the finitely many fixed profile images; no maps or
profiles are replaced. -/
theorem exists_selected_finite_class_subsequence
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) (hDisc : IsDiscrete (L₀ ∩ L₁))
    (retracts : SquareNeighborhoodRetracts M F L₀ L₁)
    {K : Set M} (hK : IsCompact K)
    {input output : HamiltonianChord P L₀ L₁}
    {w : ℕ → Strip P input output} {A : ℝ} (hA : ∀ n, (w n).energy ≤ A)
    (hwK : ∀ n, range (w n).map ⊆ K)
    {N : ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ConfinedSelectedStripProfile e w (c i) χ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - c i n|) → (w n).longitudinalWindowMass s 2 < ε)
    (hZ : ∀ i, (p i).concentration = ∅) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᶠ n in atTop, (w (σ n)).polygonClass = ∑ i, (p i).strip.polygonClass := by
  obtain ⟨hOut, hMatch, hIn⟩ := selected_finite_endpoints_confined P he he' hω hj₀ hj₁
    hL₀ hL₁ hC₀ hC₁ hH hDisc hK hA hwK p hOrder hSmall
  obtain ⟨σ, R, hσ, hR, hRtop, hOrd, _, hRight, hBody, _, hSmall'⟩ :=
    exists_nativeStrip_selected_movingCuts_confined hH p hOrder hSmall
  let center (i : Fin (N + 1)) (n : ℕ) := c i (σ n)
  let a (i : Fin (N + 1)) (n : ℕ) := center i n - R n
  let b (i : Fin (N + 1)) (n : ℕ) := center i n + R n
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
  have hMassM (i : Fin N) := nativeStrip_local_mass_between_selected_cuts
    σ R hR hOrd hSmall' i.castSucc i.succ rfl
  obtain ⟨hPhysL, hPhysR, hPhysM⟩ := selected_finite_neck_close he he' hω hj₀ hj₁
    hL₀ hL₁ hC₀ hC₁ hH hDisc hK (w ∘ σ) (fun n ↦ hA (σ n))
    (fun n ↦ hwK (σ n)) a b (fun i n ↦ (hGap i n).le)
    hMassL hMassR hMassM (fun i ↦ (p i).input) hRight
  let chords : Fin (N + 2) → HamiltonianChord P L₀ L₁ := Fin.cases output (fun i ↦ (p i).input)
  have hChL (i : Fin (N + 1)) : chords i.castSucc = (p i).output := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact hOut
    · rw [show j.succ.castSucc = j.castSucc.succ from Fin.ext rfl]
      exact hMatch j
  have hChR (i : Fin (N + 1)) : chords i.succ = (p i).input := rfl
  have hChOut : chords 0 = output := rfl
  have hChIn : chords (Fin.last (N + 1)) = input := (hChR (Fin.last N)).trans hIn
  let u (i : Fin (N + 1)) : Strip P (chords i.succ) (chords i.castSucc) := {
    map := (p i).strip.map
    atOutput := fun t ↦ ((p i).strip.atOutput t).trans
      (congrArg (fun g : HamiltonianChord P L₀ L₁ ↦ g.val t) (hChL i).symm)
    atInput := fun t ↦ ((p i).strip.atInput t).trans
      (congrArg (fun g : HamiltonianChord P L₀ L₁ ↦ g.val t) (hChR i).symm)
    atLower := (p i).strip.atLower
    atUpper := (p i).strip.atUpper
    smooth := (p i).strip.smooth
    equation := (p i).strip.equation
    finiteEnergy := (p i).strip.finiteEnergy }
  let K' : Set M := K ∪ ⋃ i, range (p i).strip.map
  have hK' : IsCompact K' := hK.union (isCompact_iUnion fun i ↦
    isCompact_range (p i).strip.map.continuous)
  have hwK' (n : ℕ) : range ((w ∘ σ) n).map ⊆ K' :=
    fun _ hx ↦ Or.inl (hwK (σ n) hx)
  have huK' (i : Fin (N + 1)) : range (u i).map ⊆ K' :=
    fun _ hx ↦ Or.inr (mem_iUnion.2 ⟨i, hx⟩)
  have hBody' (i : Fin (N + 1)) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc (-R n) (R n), ∀ t : ChordInterval,
        dist ((w (σ n)).map (stripParameter (s + center i n), t))
          ((u i).map (stripParameter s, t)) < ε := hBody i (hZ i) ε hε
  have hPhysM' (i : Fin N) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc (stripParameter (b i.castSucc n)) (stripParameter (a i.succ n)),
        ∀ t : ChordInterval, dist ((w (σ n)).map (s, t)) ((chords i.castSucc.succ).val t) < ε := by
    simpa only [hChR, Function.comp_apply] using hPhysM i ε hε
  have hClass := Strip.eventually_polygonClass_eq_sum_of_finite_physical_necks_on_compact
    retracts hK' hC₀ hC₁ (w ∘ σ) hwK' chords hChOut hChIn u huK'
    center R hR hRtop (fun i n ↦ (hGap i n).le) hBody' hPhysL hPhysR hPhysM'
  refine ⟨σ, hσ, ?_⟩
  have hC (i : Fin (N + 1)) : (u i).polygonClass = (p i).strip.polygonClass := rfl
  simpa only [hC, Function.comp_apply] using hClass

/-- The original selected sequence eventually has exactly the sum of its
same filled profile classes.  No further subsequence, changed profiles,
class conservation, or energy equality remains in the conclusion or input. -/
theorem selected_finite_polygonClass
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) (hDisc : IsDiscrete (L₀ ∩ L₁))
    (retracts : SquareNeighborhoodRetracts M F L₀ L₁)
    {K : Set M} (hK : IsCompact K)
    {input output : HamiltonianChord P L₀ L₁}
    {w : ℕ → Strip P input output} {A : ℝ} (hA : ∀ n, (w n).energy ≤ A)
    (hwK : ∀ n, range (w n).map ⊆ K)
    {N : ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ConfinedSelectedStripProfile e w (c i) χ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - c i n|) → (w n).longitudinalWindowMass s 2 < ε)
    (hZ : ∀ i, (p i).concentration = ∅) :
    ∀ᶠ n in atTop, (w n).polygonClass = ∑ i, (p i).strip.polygonClass := by
  by_contra hb
  obtain ⟨ν, hν, hv⟩ := extraction_of_frequently_atTop (not_eventually.1 hb)
  let pp (i : Fin (N + 1)) := (p i).subsequence hν.tendsto_atTop
  have hSm : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - (c i ∘ ν) n|) → ((w ∘ ν) n).longitudinalWindowMass s 2 < ε := by
    intro ε hε
    obtain ⟨R, hR, hNear⟩ := hSmall ε hε
    exact ⟨R, hR, hν.tendsto_atTop.eventually hNear⟩
  obtain ⟨σ, _, hClass⟩ := exists_selected_finite_class_subsequence he he' hω hj₀ hj₁
    hL₀ hL₁ hC₀ hC₁ hH hDisc retracts hK (w := w ∘ ν) (fun n ↦ hA (ν n))
    (fun n ↦ hwK (ν n)) pp (fun i j hij ↦ (hOrder i j hij).comp hν.tendsto_atTop) hSm hZ
  obtain ⟨n, hn⟩ := hClass.exists
  exact hv (σ n) hn

end JainFirst.Pairwise.NativeCylindricalBroken

/-- info: 'JainFirst.Pairwise.NativeCylindricalBroken.exists_selected_finite_class_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalBroken.exists_selected_finite_class_subsequence

/-- info: 'JainFirst.Pairwise.NativeCylindricalBroken.selected_finite_polygonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalBroken.selected_finite_polygonClass
