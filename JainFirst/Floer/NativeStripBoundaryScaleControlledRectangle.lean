module

public import JainFirst.Floer.NativeStripBoundaryScaleRectangularSeam
public import JainFirst.Floer.BoundaryScaleProtectedSeam
public import JainFirst.Floer.BoundaryScaleExteriorPreserved
import all JainFirst.Floer.NativeStripBoundaryScaleComplement
import all JainFirst.Floer.NativeStripBoundaryScaleDiscClass
import all JainFirst.Floer.NativeStripBoundaryScaleRectangularSeam
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.StripBreakPhysicalCuts

/-!
# A true rectangular seam with controlled bubble core and annulus

The same actual rescaled strip determines the protected half-disc and the
three outer cut traces. The positive scale makes the compact affine
readback injective before clamping. The local seam contraction therefore
does not touch the actual core and produces the needed uniform closeness
to the explicit finite cap, from compact-window convergence alone.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {IN : ModelWithCorners ℝ F H'} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold IN ∞ N]
  {form : SmoothTwoForm IM M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- Construct the seamed square with a genuine protected core and
uniform cap comparison on the whole finite normalized window. -/
theorem exists_eventually_actualStrip_lowerRectSeam_controlled
    (hω : form.IsSymplectic) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j) (hL : L₀ = range j)
    (u : ℕ → Strip P input output)
    (d : HolomorphicDisc IM L₀ (P.complexStructure.freezeSmooth 0))
    (s a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ha₀ : Tendsto a atTop (𝓝 0))
    (hConv : TendstoLocallyUniformlyOn
      (fun n ↦ (u n).complexMap ∘ boundaryAffine false (s n) (a n))
      (fun z ↦ d.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (hr : 0 < r) (R : ℝ) (hrR : r < R), ∀ᶠ n in atTop,
      a n*R ≤ 1 ∧ ∃ (g : C(Square,M))
        (hg₀ : ∀ x, g (x,0) ∈ L₀) (hg₁ : ∀ x, g (x,1) ∈ L₁),
        (∀ z ∈ lowerBoundaryRectSeam R, g (lowerSeamSquareRead (s n) (a n) z) = d.val 1) ∧
        (∀ t, g (0,t) = output.val t ∧ g (1,t) = input.val t) ∧
        (∀ x, g (x,1) = (u n).map (x,1)) ∧
        (∀ z ∈ boundaryHalfPlane, ‖z‖ ≤ r →
          g (lowerSeamSquareRead (s n) (a n) z) = (u n).map (lowerSeamSquareRead (s n) (a n) z)) ∧
        (∀ z : ℂ, ∀ hz : z ∈ boundaryHalfPlane, ‖z‖ ≤ 2*R →
          dist (g (lowerSeamSquareRead (s n) (a n) z))
            (d.val.closedMap (boundaryScaleDeformation hr.le hrR (1, boundaryScaleCayley z hz))) < ε) ∧
        (u n).polygonClass = signedSquareClass (stripLabels L₀ L₁) false true g hg₀ hg₁ := by
  let q := d.val (1 : ℂ)
  have hq : q ∈ L₀ := d.val.boundary (by simp)
  let η := ε / 3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ, hδη, T, hT₀, hT₁, hTL, hTnear⟩ := exists_lagrangianBoundary_node_contraction
    hω.isNondegenerate (P.freezeSmooth_tames 0) hj (hL ▸ hq) hη
  have hTLabel (τ : CI) (x : ball q δ) (hx : x.val ∈ L₀) : T (τ,x) ∈ L₀ :=
    hL.symm ▸ hTL τ x (hL ▸ hx)
  obtain ⟨r, hr, hTail⟩ := eventually_small_disc_exterior d.val.closedMap (half_pos hδ)
  let R := r + 1
  have hrR : r < R := lt_add_one _
  have hR : 0 < R := hr.trans hrR
  let core := boundaryHalfPlane ∩ closedBall (0 : ℂ) r
  let K := boundaryHalfPlane ∩ closedBall (0 : ℂ) (2*R)
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const Complex.continuous_im)
  have hCore : IsCompact core := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const Complex.continuous_im)
  have hCoreK : core ⊆ K := inter_subset_inter_right _ (closedBall_subset_closedBall (by
    linarith only [hrR, hR]))
  let S := lowerBoundaryRectSeam R
  have hS : IsCompact S := isCompact_lowerBoundaryRectSeam R
  have hSn : S.Nonempty := lowerBoundaryRectSeam_nonempty hR.le
  have hSK : S ⊆ K := fun _ hz ↦ ⟨hz.2.1.1, mem_closedBall_zero_iff.2 (lowerBoundaryRectSeam_radius_le hz)⟩
  have hUniform := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (hConv.mono (inter_subset_left : K ⊆ boundaryHalfPlane))
  have hA : ∀ᶠ n in atTop, a n * (2*R) < 1 := by
    have H : Tendsto (fun n ↦ a n * (2*R)) atTop (𝓝 0) := by
      simpa only [zero_mul] using ha₀.mul_const (2*R)
    exact H.eventually (gt_mem_nhds zero_lt_one)
  refine ⟨r, hr, R, hrR, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hUniform (δ/2) (half_pos hδ), hA] with n hn hsn
  let F := (u n).map
  let γ := lowerSeamSquareRead (s n) (a n)
  let seam := γ '' S
  let Z := γ '' core
  have hSeam : IsCompact seam := hS.image (continuous_lowerSeamSquareRead _ _)
  have hSeamn : seam.Nonempty := hSn.image _
  have hZ : IsClosed Z := (hCore.image (continuous_lowerSeamSquareRead _ _)).isClosed
  have hδclose (z : ℂ) (hz : z ∈ K) :
      dist (F (γ z)) (d.val ((z - Complex.I) / (z + Complex.I))) < δ/2 := by
    have H := hn z hz
    change dist (d.val ((z - Complex.I) / (z + Complex.I))) (F (γ z)) < δ/2 at H
    simpa only [dist_comm] using H
  have hExt (z : ℂ) (hz : z ∈ boundaryHalfPlane) (hzr : r ≤ ‖z‖) :
      boundaryScaleCayley z hz ∈ boundaryScaleExterior r := by
    change r * ‖1 - (boundaryScaleCayley z hz).val‖ ≤ ‖1 + (boundaryScaleCayley z hz).val‖
    rw [boundaryScaleCayley_radius]
    exact mul_le_mul_of_nonneg_right hzr (norm_nonneg _)
  have hNear (z : ℂ) (hz : z ∈ K) (hzr : r ≤ ‖z‖) : dist (F (γ z)) q < δ := by
    have ht := hTail _ (hExt z hz.1 hzr)
    change dist (d.val (boundaryScaleCayley z hz.1).val) q < δ/2 at ht
    rw [boundaryScaleCayley_coe] at ht
    exact (dist_triangle _ _ _).trans_lt (by linarith only [hδclose z hz, ht])
  have hRead (z : ℂ) : γ z = (stripParameter (s n + a n * z.re), chordParameter (a n * z.im)) :=
    lowerSeamSquareRead_pair (s n) (a n) z.re z.im
  have hTime (z : ℂ) (hz : z ∈ K) : a n*z.im ∈ Icc (0 : ℝ) 1 := by
    have H := boundaryAffine_mem_strip false (s n) (ha n).le hsn.le hz
    simpa only [complexStrip, mem_ofPred_eq, boundaryAffine, Bool.false_eq_true, ite_false,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
      zero_add, add_zero] using H
  have hγinj : InjOn γ K := by
    intro z hz w hw h
    rw [hRead, hRead] at h
    have hre : s n+a n*z.re = s n+a n*w.re :=
      stripParameter_strictMono.injective (congrArg Prod.fst h)
    have him : (chordParameter (a n*z.im)).val = (chordParameter (a n*w.im)).val :=
      congrArg Subtype.val (congrArg Prod.snd h)
    rw [show (chordParameter (a n*z.im)).val = a n*z.im from
        congrArg Subtype.val (projIcc_of_mem zero_le_one (hTime z hz)),
      show (chordParameter (a n*w.im)).val = a n*w.im from
        congrArg Subtype.val (projIcc_of_mem zero_le_one (hTime w hw))] at him
    have hx : a n*z.re = a n*w.re := by linarith only [hre]
    exact Complex.ext (mul_left_cancel₀ (ha n).ne' hx) (mul_left_cancel₀ (ha n).ne' him)
  have hUse : seam ⊆ lowerPatchChartRegion F q δ ∩ Zᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, ?_⟩
    · have hp : a n*z.im < 1 := (mul_le_mul_of_nonneg_left
          (hz.2.1.2.trans (by linarith only [hR])) (ha n).le).trans_lt hsn
      rw [show γ z = (stripParameter (s n + a n * z.re), chordParameter (a n*z.im)) from hRead z]
      refine ⟨(stripParameter_val_mem_Ioo _).1, (stripParameter_val_mem_Ioo _).2, ?_, ?_⟩
      · change (chordParameter (a n*z.im)).val < 1
        rwa [show (chordParameter (a n*z.im)).val = a n*z.im from
          congrArg Subtype.val (projIcc_of_mem zero_le_one (hTime z (hSK hz)))]
      · simpa only [hRead, mem_ball] using
          hNear z (hSK hz) (hrR.le.trans (lowerBoundaryRectSeam_le_radius hz))
    · rintro ⟨w, hw, he⟩
      have hwz := hγinj (hCoreK hw) (hSK hz) he
      apply hrR.not_ge
      exact (lowerBoundaryRectSeam_le_radius hz).trans (hwz ▸ mem_closedBall_zero_iff.1 hw.2)
  obtain ⟨g, hg₀, hg₁, hOutside, hNode, hSmallChange, hClass⟩ :=
    exists_signedSquare_lower_compactSeam_controlled
      F (u n).atLower (u n).atUpper T hT₀ hT₁ hTLabel (fun τ x ↦ hTnear (τ,x))
      seam Z hSeam hSeamn hZ hUse
  have hRtwo : R ≤ 2*R := by linarith only [hR]
  have haR : a n*R ≤ 1 := ((mul_le_mul_of_nonneg_left hRtwo (ha n).le).trans_lt hsn).le
  have hKeep (z : ℂ) (hz : z ∈ boundaryHalfPlane) (hzr : ‖z‖ ≤ r) : g (γ z) = F (γ z) := by
    apply hOutside
    exact fun H ↦ H.2 (mem_image_of_mem _ ⟨hz, mem_closedBall_zero_iff.2 hzr⟩)
  refine ⟨haR, g, hg₀, hg₁, fun z hz ↦ hNode (γ z) (mem_image_of_mem _ hz), ?_, ?_,
    hKeep, ?_, (u n).polygonClass_eq_signedSquareClass.trans hClass⟩
  · intro t
    constructor
    · refine (hOutside (0,t) (fun H ↦ ?_)).trans ((u n).atOutput t)
      have h : (0 : ℝ) < (((0 : CI) : ℝ)) := H.1.1
      simp at h
    · refine (hOutside (1,t) (fun H ↦ ?_)).trans ((u n).atInput t)
      have h : (((1 : CI) : ℝ)) < (1 : ℝ) := H.1.2.1
      simp at h
  · intro x
    apply hOutside
    intro H
    have h : (((1 : CI) : ℝ)) < (1 : ℝ) := H.1.2.2.1
    simp at h
  · intro z hz hzR
    have hzk : z ∈ K := ⟨hz, mem_closedBall_zero_iff.2 hzR⟩
    by_cases hzr : ‖z‖ ≤ r
    · rw [hKeep z hz hzr, d.val.boundaryScaleCap_read_inside hr.le hrR hz hzr]
      exact (hδclose z hzk).trans (by dsimp [η] at hδη; linarith only [hδη, hε])
    · let v := boundaryScaleDeformation hr.le hrR (1,boundaryScaleCayley z hz)
      have hTail' : dist (d.val.closedMap v) q < δ/2 :=
        hTail v (boundaryScaleDeformation_maps_exterior hr.le hrR 1 _
          (hExt z hz (le_of_not_ge hzr)))
      have hgSmall : dist (g (γ z)) q < η := by
        rcases hSmallChange (γ z) with he | h
        · rw [he]
          exact (hNear z hzk (le_of_not_ge hzr)).trans_le hδη
        · exact h
      refine (dist_triangle _ q _).trans_lt ?_
      change dist (g (γ z)) q + dist q (d.val.closedMap v) < ε
      rw [dist_comm q]
      dsimp [η] at hδη hgSmall
      linarith only [hδη, hgSmall, hTail', hε]

end JainFirst.Floer.V4
