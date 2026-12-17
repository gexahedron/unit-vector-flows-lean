module

public import JainFirst.Floer.NativeStripFiniteNeckEnergy
public import JainFirst.NativeStripAnalyticEnergyGap
public import JainFirst.Floer.HamiltonianStationaryClassCore
import all JainFirst.Floer.V4.PairExistence.StripChordDecay
import all JainFirst.Floer.CompactStripShift
import all JainFirst.Floer.HamiltonianStationaryClassCore

/-!
# The empty selected family consists eventually of genuine stationary strips

The full original source is one neck if no profiles are selected. Its
vanishing local mass forces matching external chords and zero limiting
energy, using finite genuine exterior cuts and discarded-energy tails.
The native nonstationary energy gap then makes the eventual class zero exact.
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


/-- The no-profile case holds for actual native strips, not just for an
empty formal product. All sufficiently late maps are stationary. -/
theorem nativeStrip_selected_empty_stationary
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      P hω.isNondegenerate j₀ j₁ (chordFlow P 0))
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hDisc : IsDiscrete (L₀ ∩ chordFlow P 0 1 ⁻¹' L₁))
    {input output : HamiltonianChord P L₀ L₁} (w : ℕ → Strip P input output)
    {A : ℝ} (hA : ∀ n, (w n).energy ≤ A)
    (hSmall : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (w n).longitudinalWindowMass s 2 < ε) :
    output = input ∧ Tendsto (fun n ↦ (w n).energy) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, SplitProduct.StationaryStrip P (w n) := by
  subst L₀
  subst L₁
  obtain ⟨l, r, hBounds, hOut, hIn, hTailL, hTailR⟩ :=
    exists_hamiltonianStrip_exterior_cuts hω w (fun _ ↦ 0) (fun _ ↦ 0)
  have hlr (n : ℕ) : l n < r n := (hBounds n).1.trans (hBounds n).2
  obtain ⟨hEq, hNeck⟩ := hamiltonianStrip_neck_at_chord P he he' hω hnd hDisc
    output input w hA l r (Eventually.of_forall hlr)
    (fun ε hε ↦ (hSmall ε hε).mono fun _ hn s _ ↦ hn s) hOut hIn
  have hTotal : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 0) := by
    have H := (hTailL.add hNeck).add hTailR
    simp only [add_zero] at H
    refine H.congr fun n ↦ ?_
    have heq := (w n).energy_eq_finite_body_gap_sum (N := 0) (fun _ ↦ l n) (fun _ ↦ r n)
      (fun _ ↦ (hlr n).le) (fun i ↦ i.elim0)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.zero_add, one_nsmul,
      zero_nsmul, add_zero] using heq.symm
  obtain ⟨η, hη, hgap⟩ := exists_hamiltonianStrip_analytic_energyGap_at_chords
    P he he' hω hnd hDisc input output
  refine ⟨hEq, hTotal, ?_⟩
  filter_upwards [hTotal.eventually (gt_mem_nhds hη)] with n hn
  have hNot : ¬ (w n).Nonstationary := fun hw ↦ (hgap (w n) hw).not_gt hn
  have hm : (w n).map = chordStationaryMap P input := by
    apply compactStripMap_ext
    intro s t
    have H := (w n).stripMap_eq_chord_of_not_nonstationary hNot false (s, (t : ℝ))
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    change (w n).map (stripParameter s, chordParameter (t : ℝ)) = input.val (chordParameter (t : ℝ)) at H
    change (w n).map (stripParameter s, t) = input.val t
    simpa only [ht] using H
  intro z
  rw [hm]
  rfl

end JainFirst.Floer.V4
