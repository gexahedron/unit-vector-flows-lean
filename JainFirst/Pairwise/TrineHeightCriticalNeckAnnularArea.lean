module

public import JainFirst.Pairwise.TrineHeightCriticalChartTransportHamiltonian
public import JainFirst.Pairwise.TrineHeightCriticalClassShellSource

/-!
# Small homogeneous annular area on the original first-disc sequence

The original fixed-footprint mass estimate controls every exterior
half-annulus in unit boundary coordinates. The area is that of the
actual inverse-flow strip and is integrated with the literal half-plane
derivatives. The same physical bubble, centre, scale and subsequence
are retained throughout.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness.PhysicalFirstBubbleWitness

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}
  {u : ℕ → Strip D input output} {e : M → W}
  {upper : Bool} {z₀ : ℂ} {A : ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [BoundarylessManifold I M] [CompactSpace M] in
/-- Every closed half-annulus exterior to twice the retained bubble
radius avoids its fixed original footprint. -/
theorem disc_unit_annulus_subset_fixedFootprint_compl
    (w : PhysicalFirstBubbleWitness u e upper z₀ A)
    (d : HolomorphicDisc I (if upper then L₁ else L₀)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) {R : ℝ} (hR : 0 < R) (n : ℕ)
    {a b : ℝ} (ha : 2 * w.scale n * R ≤ a) :
    boundaryAffine upper (w.center n).re 1 ''
      {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z‖ ∧ ‖z‖ ≤ b} ⊆ (w.fixedFootprint R n)ᶜ := by
  rintro y ⟨z, hz, rfl⟩ hy
  have hrad := w.fixedFootprint_dist_center_le R n hy
  rw [w.disc_unit_boundaryAffine_dist_center d hd n z] at hrad
  have hpos := mul_pos (w.scale_pos n) hR
  nlinarith only [hrad, hz.2.1, ha, hpos]

/-- Actual complementary energy gives uniformly small homogeneous area
on every exterior half-annulus, with no supplied annular-area premise. -/
theorem exists_homogeneous_annulus_area_small
    (w : PhysicalFirstBubbleWitness u e upper z₀ A) (hω : form.IsSymplectic)
    (d : HolomorphicDisc I (if upper then L₁ else L₀)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d)
    (hFull : ∀ n, (u (w.sub n)).energy ≤ w.component.area form)
    {η : ℝ} (hη : 0 < η) :
    ∃ R > 0, ∀ᶠ n in atTop, ∀ a b : ℝ,
      2 * w.scale n * R ≤ a → b < 1 →
      IntegrableOn (boundaryAreaDensity form
        ((chordFlowStraightenedStrip hω (u (w.sub n))).complexMap ∘
          boundaryAffine upper (w.center n).re 1) boundaryHalfPlane)
        {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z‖ ∧ ‖z‖ ≤ b} ∧
      (∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z‖ ∧ ‖z‖ ≤ b},
        boundaryAreaDensity form
          ((chordFlowStraightenedStrip hω (u (w.sub n))).complexMap ∘
            boundaryAffine upper (w.center n).re 1) boundaryHalfPlane z) < η := by
  obtain ⟨R, hR, hmass⟩ := w.exists_fixedFootprint_uniform_small_complement hFull hη
  refine ⟨R, hR, hmass.mono fun n hn a b ha hb ↦ ?_⟩
  let S := {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z‖ ∧ ‖z‖ ≤ b}
  have hSc : IsClosed S :=
    (isClosed_le continuous_const continuous_im).inter
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  have hSball : S ⊆ boundaryHalfPlane ∩ closedBall 0 b :=
    fun z hz ↦ ⟨hz.1, mem_closedBall_zero_iff.2 hz.2.2⟩
  have hSk : IsCompact S := (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset hSc
    (hSball.trans inter_subset_right)
  refine ⟨chordFlowStraightened_boundaryAffine_unit_area_integrableOn hω
    (u (w.sub n)) upper (w.center n).re hSk
      (fun z hz ↦ ⟨hz.1, mem_ball_zero_iff.2 (hz.2.2.trans_lt hb)⟩), ?_⟩
  rw [chordFlowStraightened_boundaryAffine_unit_area_integral hω (u (w.sub n))
    upper (w.center n).re hb hSc.measurableSet hSball]
  exact hn _ (w.disc_unit_annulus_subset_fixedFootprint_compl d hd hR n ha)

end JainFirst.StripCompactness.PhysicalFirstBubbleWitness
