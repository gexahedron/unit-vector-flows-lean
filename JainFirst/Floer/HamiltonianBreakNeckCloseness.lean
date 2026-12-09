module

public import JainFirst.Floer.HamiltonianBreakPhysicalCuts
public import JainFirst.NativeStripLocallySmallNeck
public import JainFirst.ChordFlowConcentrationDensity
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting

/-!
# Physical two-level cuts from the original local neck masses

Uniformly vanishing mass on the radius-two native windows gives shrinking
slice width in the exact inverse Hamiltonian frame. The actual asymptotic
chords anchor all three necks. No no-neck estimate, physical chord closeness,
class-conservation identity or coefficient identity is assumed.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "CI" => ChordInterval

/-- The three complementary real-source necks of two ordered body windows. -/
def twoLevelRealNeckSet (a b R : ℝ) : Set ℝ :=
  Iic (a - R) ∪ Icc (a + R) (b - R) ∪ Ici (b + R)

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {input middle output : HamiltonianChord D L₀ L₁}

/-- Uniform local mass decay on an arbitrary moving real neck core gives
uniformly small inverse-flow slice widths in the original coordinates. -/
theorem hamiltonianStrip_inverse_flow_width_of_local_mass
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (u : ℕ → Strip D input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    {core : ℕ → Set ℝ}
    (hMass : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ core n,
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (u n).complexDensity z) < ε) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ s ∈ core n, ∀ t : CI,
      dist (chordFlow D t.val 0 ((u n).map (stripParameter s, t)))
        ((u n).map (stripParameter s, chordStart)) < δ := by
  let v (n : ℕ) := chordFlowStraightenedStrip hω (u n)
  have hL₁' : chordFlow D 0 1 ⁻¹' L₁ = range (chordFlow D 1 0 ∘ j₁) := by
    rw [hL₁, chordFlowReverse_range D hω j₁]
  have hj₁' := chordFlowReverse_lagrangianEmbedding D hω hj₁ 1
  have hA' (n : ℕ) : (v n).energy ≤ A :=
    (chordFlowStraightenedStrip_energy hω (u n)).trans_le (hA n)
  have hMass' : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ core n,
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (v n).complexDensity z) < ε := by
    simpa only [v, chordFlowStraightenedStrip_complexDensity] using hMass
  obtain ⟨hwidth, _⟩ := nativeStrip_locallySmallNeck_controls he he' hω
    hj₀ hj₁' hL₀ hL₁' v (fun _ _ ↦ rfl) hA' hMass'
  have hread (n : ℕ) (s : ℝ) (t : CI) :
      (v n).complexMap ((s : ℂ) + (t : ℝ) • Complex.I) =
        chordFlow D t.val 0 ((u n).map (stripParameter s, t)) := by
    have hz : Complex.equivRealProdCLM ((s : ℂ) + (t : ℝ) • Complex.I) = (s, (t : ℝ)) := by
      change (((s : ℂ) + (t : ℝ) • Complex.I).re,
        ((s : ℂ) + (t : ℝ) • Complex.I).im) = (s, (t : ℝ))
      ext <;> simp
    change chordFlow D _ 0 ((u n).map _) = _
    rw [hz]
    change chordFlow D (chordParameter t.val).val 0
      ((u n).map (stripParameter s, chordParameter t.val)) = _
    rw [show chordParameter t.val = t from projIcc_of_mem zero_le_one t.property]
  have hread₀ (n : ℕ) (s : ℝ) :
      (v n).complexMap (s : ℂ) = (u n).map (stripParameter s, chordStart) := by
    have H := hread n s chordStart
    change (v n).complexMap ((s : ℂ) + (0 : ℝ) • Complex.I) =
      chordFlow D 0 0 ((u n).map (stripParameter s, chordStart)) at H
    simpa only [zero_smul, add_zero, chordFlow_self] using H
  intro δ hδ
  filter_upwards [hwidth δ hδ] with n hn s hs t
  have H := hn s hs t.val t.property
  rw [hread n s t, hread₀] at H
  exact H

/-- The analytic local-mass criterion gives all physical two-level cut
controls, including the two unbounded exterior regions. Its body comparisons
are on real growing windows; the compact-square comparison is a conclusion. -/
theorem Strip.eventually_twoLevelCutControl_of_local_mass
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hDisc : IsDiscrete (L₀ ∩ chordFlow D 0 1 ⁻¹' L₁))
    (w : ℕ → Strip D input output) (u : Strip D middle output) (v : Strip D input middle)
    {A : ℝ} (hA : ∀ n, (w n).energy ≤ A)
    (a b R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (horder : ∀ᶠ n in atTop, a n + R n ≤ b n - R n)
    (hBodyL : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ Icc (-R n) (R n), ∀ t : CI,
      dist ((w n).map (stripParameter (s + a n), t)) (u.map (stripParameter s, t)) < ε)
    (hBodyR : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ Icc (-R n) (R n), ∀ t : CI,
      dist ((w n).map (stripParameter (s + b n), t)) (v.map (stripParameter s, t)) < ε)
    (hMass : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ∈ twoLevelRealNeckSet (a n) (b n) (R n),
        (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
          (w n).complexDensity z) < ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, Nonempty (TwoLevelCutControl (w n) u v ε) := by
  have hwidth := hamiltonianStrip_inverse_flow_width_of_local_mass he he' hω
    hj₀ hj₁ hL₀ hL₁ w hA hMass
  have hc₀ : IsCompact L₀ := hL₀ ▸ isCompact_range hj₀.isEmbedding.continuous
  have hc₁ : IsClosed L₁ :=
    (hL₁ ▸ isCompact_range hj₁.isEmbedding.continuous).isClosed
  apply Strip.eventually_twoLevelCutControl_of_inverse_flow_width hω.isNondegenerate hc₀ hc₁ hDisc
    w u v a b R hR horder hBodyL hBodyR
  intro δ hδ
  filter_upwards [hwidth δ hδ] with n hn s hs t
  rcases param_cases s with rfl | rfl | ⟨x, rfl⟩
  · change dist (chordFlow D t.val 0 ((w n).map (chordStart, t)))
      ((w n).map (chordStart, chordStart)) < δ
    rw [(w n).atOutput, (w n).atOutput, ← chord_eq_flow D hω.isNondegenerate output t,
      chordFlow_trans D hω.isNondegenerate, chordFlow_self, dist_self]
    exact hδ
  · change dist (chordFlow D t.val 0 ((w n).map (chordFinish, t)))
      ((w n).map (chordFinish, chordStart)) < δ
    rw [(w n).atInput, (w n).atInput, ← chord_eq_flow D hω.isNondegenerate input t,
      chordFlow_trans D hω.isNondegenerate, chordFlow_self, dist_self]
    exact hδ
  apply hn x ?_ t
  rcases hs with (hs | hs) | hs
  · exact Or.inl (Or.inl (stripParameter_strictMono.le_iff_le.mp hs))
  · exact Or.inl (Or.inr ⟨stripParameter_strictMono.le_iff_le.mp hs.1,
      stripParameter_strictMono.le_iff_le.mp hs.2⟩)
  · exact Or.inr (stripParameter_strictMono.le_iff_le.mp hs)

end JainFirst.Floer.V4
