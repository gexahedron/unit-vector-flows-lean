module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassGeometry
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentSmallGradient
public import JainFirst.StableExtraction2Area

/-! A genuine isolated corridor in the interior lens has a small-area
matching criterion. The protected holes may contain any amount of area:
only the finite-width compact bypass is tested. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ,ℂ)

/-- Small true area on the positive thickening of a compact connected
corridor gives matching of its endpoints. No area is assumed small
outside that thickening. -/
theorem tendsto_dist_zero_of_small_area_on_neck_corridor
    (hJ : form.Tames J) {e : M → W} (he : IsEmbedding e) (heS : ContMDiff I 𝓘(ℝ,W) ∞ e)
    {K : Set M} (hK : IsCompact K)
    {S : Set ℂ} (hS : IsCompact S) (hSc : IsConnected S)
    {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) {r : ℝ} (hr : 0 < r)
    {u : ℕ → ℂ → M} {O : ℕ → Set ℂ} (hO : ∀ n, IsOpen (O n))
    (hSmooth : ∀ n, ContMDiffOn IC I 3 (u n) (O n))
    (hConf : ∀ n, MapsTo (u n) (O n) K)
    (hCR : ∀ n z, z ∈ O n →
      mfderiv IC I (u n) z Complex.I = J (u n z) (mfderiv IC I (u n) z (1 : ℂ)))
    (hInside : ∀ᶠ n in atTop, cthickening r S ⊆ O n)
    (hArea : Tendsto (fun n ↦ ∫ z in cthickening r S, boundaryAreaDensity form (u n) univ z)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ dist (e (u n x)) (e (u n y))) atTop (𝓝 0) := by
  let T := cthickening r S
  let T' := cthickening (r/2) S
  have hTT : T' ⊆ T := cthickening_mono (half_le_self hr.le) S
  have hTC : IsCompact T := hS.cthickening
  have hBalls (z : ℂ) (hz : z ∈ T') : closedBall z (r/2) ⊆ T := by
    have hz' : z ∈ ⋃ a ∈ S, closedBall a (r/2) :=
      (hS.cthickening_eq_biUnion_closedBall (half_pos hr).le) ▸ hz
    obtain ⟨a,ha,hza⟩ := mem_iUnion₂.1 hz'
    intro w hw
    apply closedBall_subset_cthickening ha r
    rw [mem_closedBall] at hza hw ⊢
    linarith [dist_triangle w z a]
  apply tendsto_dist_zero_of_small_derivative_on_neck_corridor hSc hx hy (half_pos hr)
  · filter_upwards [hInside] with n hn z hz
    have hSm := contMDiffOn_iff_contDiffOn.1
      ((heS.of_le (by simp)).comp_contMDiffOn (hSmooth n))
    exact (hSm.contDiffAt ((hO n).mem_nhds (hn (hTT hz)))).differentiableAt (by norm_num)
  · intro η hη
    obtain ⟨δ,hδ,hSmall⟩ := exists_interior_small_scaled_gradient hJ he heS hK
      (show 0 < (r/2)*η by positivity)
    filter_upwards [hInside,hArea.eventually (gt_mem_nhds hδ)] with n hn hMass z hz
    have hInt : IntegrableOn (boundaryAreaDensity form (u n) univ) T := by
      refine ContinuousOn.integrableOn_compact hTC ?_
      refine ((StableExtraction.continuousOn_boundaryAreaDensity form (hO n).uniqueDiffOn
        ((hSmooth n).of_le (by norm_num))).mono hn).congr ?_
      intro v hv
      rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,
        mfderivWithin_of_mem_nhds ((hO n).mem_nhds (hn hv))]
    have hPos (v : ℂ) (hv : v ∈ T) : 0 ≤ boundaryAreaDensity form (u n) univ v := by
      rw [boundaryAreaDensity,mfderivWithin_univ,hCR n v (hn hv)]
      by_cases h : mfderiv IC I (u n) v (1:ℂ) = 0
      · simp [h]
      · exact ((SmoothTwoForm.tames_iff.1 hJ) _ _ h).le
    have hBall := hBalls z hz
    have hBall' := ball_subset_closedBall.trans hBall
    have hLess :=
      (setIntegral_mono_set hInt (ae_restrict_of_forall_mem hTC.measurableSet hPos) hBall'.eventuallySubset).trans_lt hMass
    have h := hSmall (hO n) (hSmooth n) (hCR n) (hConf n) (half_pos hr) (hBall.trans hn)
      (hInt.mono_set hBall') hLess
    exact (lt_of_mul_lt_mul_left h (half_pos hr).le).le

/-- On a lens with finitely many occupied points, matching of any two clean
samples requires small area only on one fixed compact test footprint
avoiding all those occupied points. -/
theorem exists_interior_neck_matching_test_avoiding_old_points
    (hJ : form.Tames J) {e : M → W} (he : IsEmbedding e) (heS : ContMDiff I 𝓘(ℝ,W) ∞ e)
    {K : Set M} (hK : IsCompact K) (F : Finset ℂ)
    {x y : ℂ} (hx : x ∉ F) (hy : y ∉ F) :
    ∃ T : Set ℂ, IsCompact T ∧ T ⊆ (↑F : Set ℂ)ᶜ ∧ x ∈ T ∧ y ∈ T ∧
      ∀ {u : ℕ → ℂ → M} {O : ℕ → Set ℂ},
        (∀ n, IsOpen (O n)) →
        (∀ n, ContMDiffOn IC I 3 (u n) (O n)) →
        (∀ n, MapsTo (u n) (O n) K) →
        (∀ n z, z ∈ O n →
          mfderiv IC I (u n) z Complex.I = J (u n z) (mfderiv IC I (u n) z (1 : ℂ))) →
        (∀ᶠ n in atTop, T ⊆ O n) →
        Tendsto (fun n ↦ ∫ z in T, boundaryAreaDensity form (u n) univ z) atTop (𝓝 0) →
        Tendsto (fun n ↦ dist (e (u n x)) (e (u n y))) atTop (𝓝 0) := by
  obtain ⟨S,hS,hSc,hxS,hyS,r,hr,hT⟩ := exists_compact_interior_neck_bypass F hx hy
  have hSub : S ⊆ cthickening r S := self_subset_cthickening S
  refine ⟨cthickening r S,hS.cthickening,hT,hSub hxS,hSub hyS,?_⟩
  intro u O hO hSmooth hConf hCR hInside hArea
  exact tendsto_dist_zero_of_small_area_on_neck_corridor hJ he heS hK hS hSc hxS hyS hr
    hO hSmooth hConf hCR hInside hArea

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_neck_matching_test_avoiding_old_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_neck_matching_test_avoiding_old_points
