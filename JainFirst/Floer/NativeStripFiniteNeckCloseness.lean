module

public import JainFirst.Floer.NativeStripFiniteNeckEnergy
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.StripLevelsMatching
public import JainFirst.Floer.HamiltonianBreakNeckCloseness
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.HamiltonianBreakNeckCloseness

/-!
# Physical comparison on every gap of finite ordered profiles

For every connected complementary gap, original local-density control
gives short inverse-flow slices. The genuine chord anchor fixes the whole
physical neck uniformly, including both unbounded exterior regions.
-/

@[expose] public noncomputable section

open Complex Filter Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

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


local notation "CI" => ChordInterval

omit [I.Boundaryless] in
/-- A real-source inverse-flow estimate also holds in the compact source,
including at either endpoint, where the complete Hamiltonian chord appears. -/
theorem inverse_flow_width_on_compact_neck
    (hω : form.IsNondegenerate) {input output : HamiltonianChord P L₀ L₁}
    (w : ℕ → Strip P input output) (core : ℕ → Set ℝ) (S : ℕ → Set CI)
    (hS : ∀ n s, stripParameter s ∈ S n → s ∈ core n)
    (hWidth : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ core n, ∀ t : CI,
      dist (chordFlow P t.val 0 ((w n).map (stripParameter s, t)))
        ((w n).map (stripParameter s, chordStart)) < ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ S n, ∀ t : CI,
      dist (chordFlow P t.val 0 ((w n).map (s, t))) ((w n).map (s, chordStart)) < ε := by
  intro ε hε
  filter_upwards [hWidth ε hε] with n hn s hs t
  rcases param_cases s with rfl | rfl | ⟨x, rfl⟩
  · change dist (chordFlow P t.val 0 ((w n).map (chordStart, t)))
      ((w n).map (chordStart, chordStart)) < ε
    rw [(w n).atOutput, (w n).atOutput, ← chord_eq_flow P hω output t,
      chordFlow_trans P hω, chordFlow_self, dist_self]
    exact hε
  · change dist (chordFlow P t.val 0 ((w n).map (chordFinish, t)))
      ((w n).map (chordFinish, chordStart)) < ε
    rw [(w n).atInput, (w n).atInput, ← chord_eq_flow P hω input t,
      chordFlow_trans P hω, chordFlow_self, dist_self]
    exact hε
  · exact hn x (hS n x hs) t

/-- The selected original local mass and the actual moving-frame anchor
slices give physical uniform convergence to the whole Hamiltonian chord
on every complementary neck. No compactified map convergence is assumed. -/
theorem nativeStrip_selected_finite_neck_close
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic)
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
      P hω.isNondegenerate j₀ j₁ (chordFlow P 0))
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hDisc : IsDiscrete (L₀ ∩ chordFlow P 0 1 ⁻¹' L₁))
    {input output : HamiltonianChord P L₀ L₁} (w : ℕ → Strip P input output)
    {A : ℝ} (hA : ∀ n, (w n).energy ≤ A) {N : ℕ}
    (a b : Fin (N + 1) → ℕ → ℝ)
    (hGap : ∀ (i : Fin N) n, b i.castSucc n ≤ a i.succ n)
    (hMassL : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≤ a 0 n, massAt w n s < ε)
    (hMassR : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≥ b (Fin.last N) n, massAt w n s < ε)
    (hMassM : ∀ (i : Fin N) ε, 0 < ε → ∀ᶠ n in atTop,
      ∀ s ∈ Icc (b i.castSucc n) (a i.succ n), massAt w n s < ε)
    (g : Fin (N + 1) → HamiltonianChord P L₀ L₁)
    (hR : ∀ i, Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (w n)).slice (b i n))
      atTop (𝓝 (Point ((g i).val chordStart)))) :
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≤ stripParameter (a 0 n), ∀ t : CI,
      dist ((w n).map (s, t)) (output.val t) < ε) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≥ stripParameter (b (Fin.last N) n), ∀ t : CI,
      dist ((w n).map (s, t)) (input.val t) < ε) ∧
    ∀ (i : Fin N) ε, 0 < ε → ∀ᶠ n in atTop,
      ∀ s ∈ Icc (stripParameter (b i.castSucc n)) (stripParameter (a i.succ n)),
        ∀ t : CI, dist ((w n).map (s, t)) ((g i.castSucc).val t) < ε := by
  have hC₀ : IsCompact L₀ := hL₀ ▸ isCompact_range hnd.1.isEmbedding.continuous
  have hC₁ : IsClosed L₁ := (hL₁ ▸ isCompact_range hnd.2.1.isEmbedding.continuous).isClosed
  have hWidth (core : ℕ → Set ℝ) (S : ℕ → Set CI)
      (hS : ∀ n s, stripParameter s ∈ S n → s ∈ core n)
      (hm : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ core n, massAt w n s < ε) :=
    inverse_flow_width_on_compact_neck hω.isNondegenerate w core S hS
      (hamiltonianStrip_inverse_flow_width_of_local_mass he he' hω hnd.1 hnd.2.1 hL₀ hL₁ w hA hm)
  obtain ⟨hLeft, hRight⟩ := hamiltonianStrip_eventually_exterior_close_of_inverse_flow_width
    hω.isNondegenerate hC₀ hC₁ hDisc w (fun n ↦ stripParameter (a 0 n))
    (fun n ↦ stripParameter (b (Fin.last N) n))
    (hWidth (fun n ↦ Iic (a 0 n)) (fun n ↦ Iic (stripParameter (a 0 n)))
      (fun _ _ h ↦ stripParameter_strictMono.le_iff_le.mp h) hMassL)
    (hWidth (fun n ↦ Ici (b (Fin.last N) n)) (fun n ↦ Ici (stripParameter (b (Fin.last N) n)))
      (fun _ _ h ↦ stripParameter_strictMono.le_iff_le.mp h) hMassR)
  refine ⟨hLeft, hRight, fun i ↦ ?_⟩
  let A (n : ℕ) := stripParameter (b i.castSucc n)
  let B (n : ℕ) := stripParameter (a i.succ n)
  have hAnchor : Tendsto (fun n ↦ (w n).map (A n, chordStart)) atTop
      (𝓝 ((g i.castSucc).val chordStart)) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.1 (hR i.castSucc) ε hε] with n hn
    have H := (ContinuousMap.dist_apply_le_dist (f := (chordFlowStraightenedStrip hω (w n)).slice (b i.castSucc n))
      (g := Point ((g i.castSucc).val chordStart)) (chordStart : CI)).trans_lt hn
    change dist (chordFlow P 0 0 ((w n).map (A n, chordStart))) ((g i.castSucc).val chordStart) < ε at H
    rwa [chordFlow_self] at H
  exact hamiltonianStrip_eventually_connectedNeck_close_of_inverse_flow_width
    hω.isNondegenerate hC₀ hC₁ hDisc (g i.castSucc) w (fun n ↦ Icc (A n) (B n)) A
    (Eventually.of_forall fun n ↦ ⟨isPreconnected_Icc,
      left_mem_Icc.2 (stripParameter_strictMono.monotone (hGap i n))⟩) hAnchor
    (hWidth (fun n ↦ Icc (b i.castSucc n) (a i.succ n)) (fun n ↦ Icc (A n) (B n))
      (fun _ _ h ↦ ⟨stripParameter_strictMono.le_iff_le.mp h.1,
        stripParameter_strictMono.le_iff_le.mp h.2⟩) (hMassM i))

end JainFirst.Floer.V4
