module

public import JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryGrowingOverlap

/-!
# Ambient comparison on the complete ordinary half-strip

SOURCE CANDIDATE: not compiler accepted.

The growing overlap and the region of literal ordinary equality cover
the whole ordinary half-strip used by the auxiliary cutoff. One rate
above the original weight and one bound control both the closed-strip
value and the full interior first derivative. Outside the overlap the
derivative vanishes by a strict source germ of the original preglue
formula, not merely by equality at one point. No derivative trace or
boundary-plane attachment is inferred here.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationPreglueResidual

open JainFirst.Floer JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}

private theorem halfstrip_stripMap_continuous (m : C(Square, M)) :
    Continuous (stripMap m) :=
  m.continuous.comp ((continuous_stripParameter.comp continuous_fst).prodMk
    (continuous_projIcc.comp continuous_snd))

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
private theorem halfstrip_norm_bound_on_closedStrip
    {e : Point → A} (he : Continuous e) {S : Set ℝ} {B : ℝ}
    (hInterior : ∀ z ∈ openStrip, z.1 ∈ S → ‖e z‖ ≤ B) :
    ∀ z ∈ closedStrip, z.1 ∈ S → ‖e z‖ ≤ B := by
  intro z hz hS
  have ht : z.2 ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact hz
  have hBound : ∀ t ∈ Ioo (0 : ℝ) 1, ‖e (z.1, t)‖ ≤ B :=
    fun t h ↦ hInterior (z.1, t) h hS
  have hContinuous : Continuous (fun t : ℝ ↦ ‖e (z.1, t)‖) :=
    (he.comp (continuous_const.prodMk continuous_id)).norm
  exact le_on_closure hBound hContinuous.continuousOn continuousOn_const ht

section Negative

variable {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)

/-- One original-weight rate and constant bound the actual negative
ambient difference on the entire ordinary half-strip, including both
boundary values and the complete interior first jet. The source shift
is the original +R and the preglue is unchanged. -/
theorem exists_negative_ordinaryAmbientDifference_halfStrip
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {R₀ δ : ℝ} (hgood : NegativeBreakingPreglueAt C w u R₀)
    (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : NegativeExactCollar K lower upper P L₀ L₁) :
    ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop,
        (∀ z ∈ closedStrip, z.1 ≤ -(R / 4) →
          ‖negativeOrdinaryAmbientDifference C w u i R z‖ ≤
            B * Real.exp (-(rate * (R / 4)))) ∧
        (∀ z ∈ openStrip, z.1 ≤ -(R / 4) →
          ‖negativeOrdinaryAmbientDifference C w u i R z‖ +
            ‖fderiv ℝ (negativeOrdinaryAmbientDifference C w u i R) z‖ ≤
              B * Real.exp (-(rate * (R / 4)))) := by
  obtain ⟨rate, hrate, hgap, B, hB, hOverlap⟩ :=
    exists_negative_ordinaryAmbientDifference_growingOverlap C w u i hgood hRate hcol
  refine ⟨rate, hrate, hgap, B, hB, ?_⟩
  filter_upwards [hOverlap, eventually_ge_atTop R₀, eventually_ge_atTop (4 : ℝ)]
    with R hOverlapR hR hRfour
  have hLength := hgood.at_length R hR
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hInterior : ∀ z ∈ openStrip, z.1 ≤ -(R / 4) →
      ‖negativeOrdinaryAmbientDifference C w u i R z‖ +
        ‖fderiv ℝ (negativeOrdinaryAmbientDifference C w u i R) z‖ ≤
          B * Real.exp (-(rate * (R / 4))) := by
    intro z hz hSide
    by_cases hWindow : |z.1 + R / 2| ≤ R / 4
    · exact hOverlapR z hz hWindow
    have hLeft : z.1 < -(3 * R / 4) := by
      by_contra hNot
      have hLower : -(3 * R / 4) ≤ z.1 := le_of_not_gt hNot
      apply hWindow
      apply abs_le.mpr
      constructor <;> linarith
    have hStrict : z.1 < -(R / 2) - 1 := by linarith
    have hGerm : negativeOrdinaryAmbientDifference C w u i R =ᶠ[𝓝 z]
        (fun _ : Point ↦ (0 : A)) := by
      filter_upwards [hOpen.mem_nhds hz,
        continuous_fst.continuousAt.eventually_lt continuousAt_const hStrict]
        with q hqOpen hqStrict
      change i (stripMap (negativeBreakingPreglue C w u R) q) -
        i (stripMap u.map (q + (R, 0))) = 0
      rw [hLength.beyond q (Ioo_subset_Icc_self hqOpen) hqStrict.le, sub_self]
    rw [hGerm.eq_of_nhds, hGerm.fderiv_eq (𝕜 := ℝ)]
    simp only [fderiv_const_apply, norm_zero, zero_add]
    exact mul_nonneg hB.le (Real.exp_pos _).le
  refine ⟨?_, hInterior⟩
  have hPre : Continuous (stripMap (negativeBreakingPreglue C w u R)) :=
    halfstrip_stripMap_continuous _
  have hOrd : Continuous (stripMap u.map) := halfstrip_stripMap_continuous _
  have hDifference : Continuous (negativeOrdinaryAmbientDifference C w u i R) :=
    (i.contMDiff.continuous.comp hPre).sub
      ((i.contMDiff.continuous.comp hOrd).comp (continuous_id.add continuous_const))
  apply halfstrip_norm_bound_on_closedStrip hDifference (S := {s : ℝ | s ≤ -(R / 4)})
  intro z hz hSide
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hInterior z hz hSide)

end Negative

section Positive

variable {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)

/-- The original positive ambient difference has the corresponding
closed value and interior first-jet bounds on s ≥ R/4, with one common
rate above the unchanged weight, one constant and the original -R shift. -/
theorem exists_positive_ordinaryAmbientDifference_halfStrip
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {R₀ δ : ℝ} (hgood : PositiveBreakingPreglueAt C w u R₀)
    (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : PositiveExactCollar K lower upper P L₀ L₁) :
    ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop,
        (∀ z ∈ closedStrip, R / 4 ≤ z.1 →
          ‖positiveOrdinaryAmbientDifference C w u i R z‖ ≤
            B * Real.exp (-(rate * (R / 4)))) ∧
        (∀ z ∈ openStrip, R / 4 ≤ z.1 →
          ‖positiveOrdinaryAmbientDifference C w u i R z‖ +
            ‖fderiv ℝ (positiveOrdinaryAmbientDifference C w u i R) z‖ ≤
              B * Real.exp (-(rate * (R / 4)))) := by
  obtain ⟨rate, hrate, hgap, B, hB, hOverlap⟩ :=
    exists_positive_ordinaryAmbientDifference_growingOverlap C w u i hgood hRate hcol
  refine ⟨rate, hrate, hgap, B, hB, ?_⟩
  filter_upwards [hOverlap, eventually_ge_atTop R₀, eventually_ge_atTop (4 : ℝ)]
    with R hOverlapR hR hRfour
  have hLength := hgood.at_length R hR
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hInterior : ∀ z ∈ openStrip, R / 4 ≤ z.1 →
      ‖positiveOrdinaryAmbientDifference C w u i R z‖ +
        ‖fderiv ℝ (positiveOrdinaryAmbientDifference C w u i R) z‖ ≤
          B * Real.exp (-(rate * (R / 4))) := by
    intro z hz hSide
    by_cases hWindow : |z.1 - R / 2| ≤ R / 4
    · exact hOverlapR z hz hWindow
    have hRight : 3 * R / 4 < z.1 := by
      by_contra hNot
      have hUpper : z.1 ≤ 3 * R / 4 := le_of_not_gt hNot
      apply hWindow
      apply abs_le.mpr
      constructor <;> linarith
    have hStrict : R / 2 + 1 < z.1 := by linarith
    have hGerm : positiveOrdinaryAmbientDifference C w u i R =ᶠ[𝓝 z]
        (fun _ : Point ↦ (0 : A)) := by
      filter_upwards [hOpen.mem_nhds hz,
        continuousAt_const.eventually_lt continuous_fst.continuousAt hStrict]
        with q hqOpen hqStrict
      change i (stripMap (positiveBreakingPreglue C w u R) q) -
        i (stripMap u.map (q - (R, 0))) = 0
      rw [hLength.beyond q (Ioo_subset_Icc_self hqOpen) hqStrict.le, sub_self]
    rw [hGerm.eq_of_nhds, hGerm.fderiv_eq (𝕜 := ℝ)]
    simp only [fderiv_const_apply, norm_zero, zero_add]
    exact mul_nonneg hB.le (Real.exp_pos _).le
  refine ⟨?_, hInterior⟩
  have hPre : Continuous (stripMap (positiveBreakingPreglue C w u R)) :=
    halfstrip_stripMap_continuous _
  have hOrd : Continuous (stripMap u.map) := halfstrip_stripMap_continuous _
  have hDifference : Continuous (positiveOrdinaryAmbientDifference C w u i R) :=
    (i.contMDiff.continuous.comp hPre).sub
      ((i.contMDiff.continuous.comp hOrd).comp (continuous_id.sub continuous_const))
  apply halfstrip_norm_bound_on_closedStrip hDifference (S := {s : ℝ | R / 4 ≤ s})
  intro z hz hSide
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hInterior z hz hSide)

end Positive

end JainFirst.Unconditional.ContinuationPreglueResidual
