module

public import JainFirst.Unconditional.CrossBlock.Compactness.Necks
public import JainFirst.Pairwise.NativeCylindricalRigidNecks
public import JainFirst.StripLevelsMatching
public import JainFirst.Floer.StripNeckConnectedConfinement
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripBreakPhysicalCuts

/-!
# Whole physical necks of the original confined cylindrical strips

The target and the two branes may be noncompact.  Only the given sequence
is confined to one compact set.  The compact lower boundary used in the
connected-neck argument is the intersection of its original lower label
with that set.  The original labels and complete chord paths are unchanged.

The exterior intervals include their compactified ends.  Their estimates
are the already proved rigid-lane exterior-neck theorem, now applied to
the finite selected cut system.  The new connected-neck application also
controls every internal interval.  No discarded-tail or class premise is used.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalBroken

open JainFirst.Floer JainFirst.StripCompactness
open JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option maxErrors 1
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "CI" => ChordInterval
local notation "Point" => ContinuousMap.const ChordInterval

section Physical

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- The literal compactified neck is confined to its actual complete chord.
Only the original source images, not the target or branes, are compact. -/
theorem connected_neck_close
    (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁) (hDisc : IsDiscrete (L₀ ∩ L₁))
    {K : Set M} (hK : IsCompact K) (g : HamiltonianChord P L₀ L₁)
    (u : ℕ → Strip P input output) (huK : ∀ n, range (u n).map ⊆ K)
    (S : ℕ → Set CI) (a : ℕ → CI)
    (hS : ∀ᶠ n in atTop, IsPreconnected (S n) ∧ a n ∈ S n)
    (ha : Tendsto (fun n ↦ (u n).map (a n, 0)) atTop (𝓝 (g.val chordStart)))
    (hWidth : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ S n, ∀ t : CI,
      dist ((u n).map (s, t)) ((u n).map (s, 0)) < ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ S n, ∀ t : CI,
      dist ((u n).map (s, t)) (g.val t) < ε := by
  have hgK : g.val chordStart ∈ K := hK.isClosed.mem_of_tendsto ha
    (Eventually.of_forall fun n ↦ huK n ⟨(a n, 0), rfl⟩)
  have hg₁ : g.val chordStart ∈ L₁ := by
    rw [← Native.Gluing.chord_constant_of_zeroHamiltonian P hH g chordFinish]
    exact g.property.2.1
  let x : ↥((L₀ ∩ K) ∩ L₁) := ⟨g.val chordStart, ⟨g.property.1, hgK⟩, hg₁⟩
  have hc := eventually_connectedNeck_close_of_slice_width
    (hK.inter_left hC₀) hC₁ (hDisc.mono fun _ hx ↦ ⟨hx.1.1, hx.2⟩)
    x (fun n ↦ (u n).map) S a hS
    (Eventually.of_forall fun n s _ ↦
      ⟨⟨(u n).atLower s, huK n ⟨(s, 0), rfl⟩⟩, (u n).atUpper s⟩) ha hWidth
  intro ε hε
  filter_upwards [hc ε hε] with n hn s hs t
  rw [Native.Gluing.chord_constant_of_zeroHamiltonian P hH g t]
  exact hn s hs t

end Physical

section SelectedNecks

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- All complementary physical necks of the same selected windows converge
to their original chords.  The first and last estimates cover the entire
exterior half-strips, including both compactified ends. -/
theorem selected_finite_neck_close
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) (hDisc : IsDiscrete (L₀ ∩ L₁))
    {K : Set M} (hK : IsCompact K)
    {input output : HamiltonianChord P L₀ L₁} (u : ℕ → Strip P input output)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) (huK : ∀ n, range (u n).map ⊆ K) {N : ℕ}
    (a b : Fin (N + 1) → ℕ → ℝ)
    (hGap : ∀ (i : Fin N) n, b i.castSucc n ≤ a i.succ n)
    (hMassL : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≤ a 0 n,
      (u n).longitudinalWindowMass s 2 < ε)
    (hMassR : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≥ b (Fin.last N) n,
      (u n).longitudinalWindowMass s 2 < ε)
    (hMassM : ∀ (i : Fin N) ε, 0 < ε → ∀ᶠ n in atTop,
      ∀ s ∈ Icc (b i.castSucc n) (a i.succ n), (u n).longitudinalWindowMass s 2 < ε)
    (g : Fin (N + 1) → HamiltonianChord P L₀ L₁)
    (hR : ∀ i, Tendsto (fun n ↦ (u n).slice (b i n)) atTop
      (𝓝 (Point ((g i).val chordStart)))) :
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≤ stripParameter (a 0 n), ∀ t : CI,
      dist ((u n).map (s, t)) (output.val t) < ε) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≥ stripParameter (b (Fin.last N) n), ∀ t : CI,
      dist ((u n).map (s, t)) (input.val t) < ε) ∧
    ∀ (i : Fin N) ε, 0 < ε → ∀ᶠ n in atTop,
      ∀ s ∈ Icc (stripParameter (b i.castSucc n)) (stripParameter (a i.succ n)),
      ∀ t : CI, dist ((u n).map (s, t)) ((g i.castSucc).val t) < ε := by
  have hWidth (core : ℕ → Set ℝ) (S : ℕ → Set CI)
      (hS : ∀ n s, stripParameter s ∈ S n → s ∈ core n)
      (hm : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ core n,
        (u n).longitudinalWindowMass s 2 < ε) :=
    NativeCylindricalRigid.confined_compact_slice_width hH u core S hS
      (nativeStrip_locallySmallNeck_controls_confined he he' hω hj₀ hj₁ hL₀ hL₁
        hC₀ hC₁ hK u hH huK hA hm).1
  obtain ⟨hLeft, hRight⟩ := NativeCylindricalRigid.confined_exterior_neck_close
    he he' hω hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hDisc hK u hA huK
    (a 0) (b (Fin.last N)) hMassL hMassR
  refine ⟨hLeft, hRight, fun i ↦ ?_⟩
  let A (n : ℕ) := stripParameter (b i.castSucc n)
  let B (n : ℕ) := stripParameter (a i.succ n)
  have hAnchor : Tendsto (fun n ↦ (u n).map (A n, chordStart)) atTop
      (𝓝 ((g i.castSucc).val chordStart)) :=
    (continuous_eval_const chordStart).continuousAt.tendsto.comp (hR i.castSucc)
  exact connected_neck_close hH hC₀ hC₁ hDisc hK (g i.castSucc) u huK
    (fun n ↦ Icc (A n) (B n)) A
    (Eventually.of_forall fun n ↦ ⟨isPreconnected_Icc,
      left_mem_Icc.2 (stripParameter_strictMono.monotone (hGap i n))⟩) hAnchor
    (hWidth (fun n ↦ Icc (b i.castSucc n) (a i.succ n)) (fun n ↦ Icc (A n) (B n))
      (fun _ _ h ↦ ⟨stripParameter_strictMono.le_iff_le.mp h.1,
        stripParameter_strictMono.le_iff_le.mp h.2⟩) (hMassM i))

end SelectedNecks

end JainFirst.Pairwise.NativeCylindricalBroken

/-- info: 'JainFirst.Pairwise.NativeCylindricalBroken.connected_neck_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalBroken.connected_neck_close

/-- info: 'JainFirst.Pairwise.NativeCylindricalBroken.selected_finite_neck_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalBroken.selected_finite_neck_close
