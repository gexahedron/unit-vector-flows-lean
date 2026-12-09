module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.Radial
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.HomogeneousShell
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.AnnularGradient
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.AreaFromCapture
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckCoordinates
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary

/-! No independent no-neck or mean-value input is assumed. The actual
captured energy supplies both the radial confinement and gradient bounds
for the literal two lagrangian boundaries of the retained datum. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {E H M F₀ H₀ N₀ F₁ H₁ N₁ W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form} {j₀ : N₀ → M} {j₁ : N₁ → M}

theorem nativeDiscAnnulusClose_from_originalCapture
    (hω : form.IsSymplectic) {e : M → W} (he : Isometry e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (x : HamiltonianChord D (range j₀) (range j₁))
    (u : ℕ → Strip D x x) (upper : Bool) (s : ℝ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hBody : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap)
      (chordStationaryStrip D x).complexMap atTop (complexStrip \ {boundaryAffine upper s 1 0}))
    (hCapture : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ S : Set ℂ,
      S ⊆ (closedBall (boundaryAffine upper s 1 0) (ε n * R))ᶜ →
      (∫ z in S,(u n).complexDensity z) < η) :
    ∀ η > (0 : ℝ), ∃ b > (0 : ℝ), b ≤ 1 / 2 ∧ ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * ε n * R ≤ ‖z‖ ∧ ‖z‖ ≤ b},
        dist ((chordFlowStraightenedStrip hω (u n)).complexMap
          (boundaryAffine upper s 1 z)) (x.val chordStart) < η := by
  have he₁ : ContMDiff I 𝓘(ℝ,W) 1 e := he'.contMDiff.of_le (by simp)
  obtain ⟨δ,hδ,C,hC,hMV⟩ := Pairwise.NativeSelectedStageFirstDisc.PhysicalCoordinates.exists_strip_smallEnergy_complex_independent_boundaries
    hω.isNondegenerate he₁ he.isEmbedding hj₀ hj₁ D
  let C' := max C 1
  have hC' : 0 < C' := zero_lt_one.trans_le (le_max_right _ _)
  have hGrad := fun (κ : ℝ) (hκ : 0 < κ) ↦ discAnnularGradientSmall_of_capturedMass u e
    (boundaryAffine upper s 1 0) hε hCapture hδ hC'
    (fun n z hz r hr hrBound hMass ↦ by
      have h := hMV x x (u n) hz hr hrBound hMass
      have hR : 0 < r ^ 2 := sq_pos_of_pos hr
      rw [div_mul_eq_mul_div, le_div_iff₀ hR, mul_comm _ (r ^ 2)]
      have hN : 0 ≤ ∫ w in ball z r ∩ complexStrip, (u n).complexDensity w :=
        integral_nonneg (u n).complexDensity_nonneg
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (add_nonneg (sq_nonneg r) hN))) hκ
  have hS := discAnnularShellSmall_of_gradient u he he₁ upper s hε hGrad
  have hHS := discHomogeneousShellSmall_of_originalShell hω u upper s hS
  have hArea := annularAreaSmall_of_originalCapture hω u upper s hε hCapture
  cases upper with
  | false =>
      obtain ⟨p,hp⟩ := x.property.1
      obtain ⟨X⟩ := exists_actualBoundaryNeckChart (chordFlowStraightenedData D hω) false
        hω.isNondegenerate hj₀ p
      exact discAnnularRadialClose_in_originalChart hω x u false s hε hε₀ X hp rfl
        he he'.contMDiff hBody hHS hArea
  | true =>
      let i := chordFlow D 1 0 ∘ j₁
      have hi : range i = chordFlow D 0 1 ⁻¹' range j₁ := chordFlowReverse_range D hω j₁
      have hX : x.val chordStart ∈ chordFlow D 0 1 ⁻¹' range j₁ := by
        change chordFlow D 0 1 (x.val chordStart) ∈ range j₁
        exact chord_eq_flow D hω.isNondegenerate x chordFinish ▸ x.property.2.1
      obtain ⟨p,hp⟩ : x.val chordStart ∈ range i := hi.symm ▸ hX
      obtain ⟨X⟩ := exists_actualBoundaryNeckChart (chordFlowStraightenedData D hω) true
        hω.isNondegenerate (chordFlowReverse_lagrangianEmbedding D hω hj₁ 1) p
      exact discAnnularRadialClose_in_originalChart hω x u true s hε hε₀ X hp hi
        he he'.contMDiff hBody hHS hArea

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeDiscAnnulusClose_from_originalCapture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeDiscAnnulusClose_from_originalCapture
