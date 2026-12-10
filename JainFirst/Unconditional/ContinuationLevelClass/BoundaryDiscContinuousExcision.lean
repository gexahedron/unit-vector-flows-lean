module

public import JainFirst.Floer.NativeStripBoundaryScaleControlledComplementLargeRadius
public import JainFirst.Unconditional.ContinuationLevelClass.CompactReferenceSquareHomotopy
import all JainFirst.Floer.NativeStripBoundaryScaleControlledComplementLargeRadius
import all JainFirst.Floer.BoundaryScaleProtectedSeam
import all JainFirst.Floer.BoundaryScaleRectanglePhysicalClock
import all JainFirst.Floer.BoundaryScaleRectangleCircleHomotopy
import all JainFirst.Floer.NativeStripBoundaryScaleComplement
import all JainFirst.Floer.NativeStripBoundaryScaleDiscClass
import all JainFirst.Floer.NativeStripBoundaryScaleRectangularSeam
import all JainFirst.Floer.SignedSquareHomotopy
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.StripClassCore

/-!
# Boundary-disc excision for the actual continuous complementary squares

The geometric surgery only needs the original continuous square, its true
boundary labels, and local uniform convergence in the actual affine source
chart. No Floer equation for the square is used. This allows the operation
to be applied after an earlier bubble has been removed. The disc retains
its actual frozen almost complex structure and oriented integral class.

The protected core, exterior control, full end paths, and exact class
identity belong to the same constructed seam and complementary square.
This is one local excision step; it does not assert conservation for an
entire extracted bubble tree or convergence across unfilled attachments.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer Floer.V4 Floer.StripCompactness StripPrism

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
  {form : SmoothTwoForm IM M} {J : SmoothAlmostComplexStructure IM M} {L₀ L₁ : Set M}

/-- Construct the protected seam on arbitrary continuous labelled squares.
In particular, no equation is imposed on a square obtained by earlier surgery. -/
theorem signed_square_lower_rect_seam_controlled
    (hω : form.IsSymplectic) (hJ : form.Tames J) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j) (hL : L₀ = range j)
    (u : ℕ → C(Square,M))
    (hu₀ : ∀ n x, u n (x,0) ∈ L₀) (hu₁ : ∀ n x, u n (x,1) ∈ L₁)
    (d : HolomorphicDisc IM L₀ J)
    (s a : ℕ → ℝ) (ha : ∀ᶠ n in atTop, 0 < a n) (ha₀ : Tendsto a atTop (𝓝 0))
    (hConv : TendstoLocallyUniformlyOn
      (fun n z ↦ u n (lowerSeamSquareRead (s n) (a n) z))
      (fun z ↦ d.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane)
    (Rmin : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (hr : 0 < r) (_hRmin : Rmin ≤ r) (R : ℝ) (hrR : r < R), ∀ᶠ n in atTop,
      a n*R ≤ 1 ∧ ∃ (g : C(Square,M))
        (hg₀ : ∀ x, g (x,0) ∈ L₀) (hg₁ : ∀ x, g (x,1) ∈ L₁),
        (∀ z ∈ lowerBoundaryRectSeam R, g (lowerSeamSquareRead (s n) (a n) z) = d.val 1) ∧
        (∀ t, g (0,t) = (u n) (0,t) ∧ g (1,t) = (u n) (1,t)) ∧
        (∀ x, g (x,1) = (u n) (x,1)) ∧
        (∀ z ∈ boundaryHalfPlane, ‖z‖ ≤ r →
          g (lowerSeamSquareRead (s n) (a n) z) = (u n) (lowerSeamSquareRead (s n) (a n) z)) ∧
        (∀ z : ℂ, ∀ hz : z ∈ boundaryHalfPlane, ‖z‖ ≤ 2*R →
          dist (g (lowerSeamSquareRead (s n) (a n) z))
            (d.val.closedMap (boundaryScaleDeformation hr.le hrR (1, boundaryScaleCayley z hz))) < ε) ∧
        signedSquareClass (stripLabels L₀ L₁) false true (u n) (hu₀ n) (hu₁ n) = signedSquareClass (stripLabels L₀ L₁) false true g hg₀ hg₁ ∧
        (∀ z : Square, dist (g z) ((u n) z) < ε) := by
  let q := d.val (1 : ℂ)
  have hq : q ∈ L₀ := d.val.boundary (by simp)
  let η := ε / 3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ, hδη, T, hT₀, hT₁, hTL, hTnear⟩ := exists_lagrangianBoundary_node_contraction
    hω.isNondegenerate hJ hj (hL ▸ hq) hη
  have hTLabel (τ : CI) (x : ball q δ) (hx : x.val ∈ L₀) : T (τ,x) ∈ L₀ :=
    hL.symm ▸ hTL τ x (hL ▸ hx)
  obtain ⟨r₀, hr₀, hTail₀⟩ := eventually_small_disc_exterior d.val.closedMap (half_pos hδ)
  let r := max r₀ Rmin
  have hr : 0 < r := hr₀.trans_le (le_max_left r₀ Rmin)
  have hRmin : Rmin ≤ r := le_max_right r₀ Rmin
  have hTail (w : closedDisc) (hw : w ∈ boundaryScaleExterior r) :
      dist (d.val.closedMap w) q < δ/2 :=
    hTail₀ w (boundaryScaleExterior_subset_of_le (le_max_left r₀ Rmin) hw)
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
  refine ⟨r, hr, hRmin, R, hrR, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hUniform (δ/2) (half_pos hδ), hA, ha] with n hn hsn han
  let F := (u n)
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
    have H := boundaryAffine_mem_strip false (s n) han.le hsn.le hz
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
    exact Complex.ext (mul_left_cancel₀ han.ne' hx) (mul_left_cancel₀ han.ne' him)
  have hUse : seam ⊆ lowerPatchChartRegion F q δ ∩ Zᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, ?_⟩
    · have hp : a n*z.im < 1 := (mul_le_mul_of_nonneg_left
          (hz.2.1.2.trans (by linarith only [hR])) han.le).trans_lt hsn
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
      F (hu₀ n) (hu₁ n) T hT₀ hT₁ hTLabel (fun τ x ↦ hTnear (τ,x))
      seam Z hSeam hSeamn hZ hUse
  have hPerturb (z : Square) : dist (g z) ((u n) z) < ε := by
    have h := controlled_lowerPatchSeam_dist_lt F g Z hδ hη hOutside hSmallChange z
    change dist (g z) (F z) < ε
    exact h.trans (by dsimp [η] at hδη ⊢; linarith only [hδη, hε])
  have hRtwo : R ≤ 2*R := by linarith only [hR]
  have haR : a n*R ≤ 1 := ((mul_le_mul_of_nonneg_left hRtwo han.le).trans_lt hsn).le
  have hKeep (z : ℂ) (hz : z ∈ boundaryHalfPlane) (hzr : ‖z‖ ≤ r) : g (γ z) = F (γ z) := by
    apply hOutside
    exact fun H ↦ H.2 (mem_image_of_mem _ ⟨hz, mem_closedBall_zero_iff.2 hzr⟩)
  refine ⟨haR, g, hg₀, hg₁, fun z hz ↦ hNode (γ z) (mem_image_of_mem _ hz), ?_, ?_,
    hKeep, ?_, hClass, hPerturb⟩
  · intro t
    constructor
    · refine hOutside (0,t) (fun H ↦ ?_)
      have h : (0 : ℝ) < (((0 : CI) : ℝ)) := H.1.1
      simp at h
    · refine hOutside (1,t) (fun H ↦ ?_)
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


/-- For every positive target tolerance and prescribed minimum core radius,
retain the same actual seam and excised complement with exact class split,
protected core and whole original chords. The exterior perturbation is
within the requested tolerance and the normalized core exceeds the minimum. -/
theorem signed_square_lower_disc_class_excision
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ret : SquareNeighborhoodRetracts M F' L₀ L₁) (hClosed : IsClosed L₀)
    (hω : form.IsSymplectic) (hJ : form.Tames J) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j) (hL : L₀ = range j)
    (u : ℕ → C(Square,M))
    (hu₀ : ∀ n x, u n (x,0) ∈ L₀) (hu₁ : ∀ n x, u n (x,1) ∈ L₁)
    (d : HolomorphicDisc IM L₀ J)
    (s a : ℕ → ℝ) (ha : ∀ᶠ n in atTop, 0 < a n) (ha₀ : Tendsto a atTop (𝓝 0))
    (hConv : TendstoLocallyUniformlyOn
      (fun n z ↦ u n (lowerSeamSquareRead (s n) (a n) z))
      (fun z ↦ d.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane)
    (Rmin : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (r : ℝ) (_hr : 0 < r) (_hRmin : Rmin ≤ r) (R : ℝ) (_hrR : r < R), ∀ᶠ n in atTop,
      ∃ (g k : C(Square,M)) (hk₀ : ∀ x, k (x,0) ∈ L₀) (hk₁ : ∀ x, k (x,1) ∈ L₁),
        let l := stripParameter (s n-a n*R)
        let b := stripParameter (s n+a n*R)
        let m := chordParameter (a n*R)
        (∀ z ∈ Icc l b ×ˢ Iic m, k z = d.val 1) ∧
        (∀ z ∈ lowerRectangleExterior l b m, k z = g z) ∧
        (∀ z ∈ boundaryHalfPlane, ‖z‖ ≤ r →
          g (lowerSeamSquareRead (s n) (a n) z) = (u n) (lowerSeamSquareRead (s n) (a n) z)) ∧
        (∀ t, k (0,t) = (u n) (0,t) ∧ k (1,t) = (u n) (1,t)) ∧
        (∀ x, k (x,1) = (u n) (x,1)) ∧
        signedSquareClass (stripLabels L₀ L₁) false true (u n) (hu₀ n) (hu₁ n) - signedSquareClass (stripLabels L₀ L₁) false true k hk₀ hk₁ =
          lowerNativeDiscLabelClass L₀ L₁ (d.val.relClass : DiscClass L₀) ∧
        (∀ z : Square, dist (g z) ((u n) z) < κ) ∧
        (∀ z ∈ lowerRectangleExterior l b m, dist (k z) ((u n) z) < κ) := by
  letI : LocallyCompactSpace M := by
    letI := IM.locallyCompactSpace
    exact ChartedSpace.locallyCompactSpace H M
  obtain ⟨ε,hε,hCompare⟩ := (lowerRectangleRetracts ret).exists_pos_fixed_end_homotopy_near_compact
    (isCompact_range d.val.closedMap.continuous) hClosed hClosed
  have hMin : 0 < min ε κ := lt_min hε hκ
  obtain ⟨r,hr,hRmin,R,hrR,hS⟩ := signed_square_lower_rect_seam_controlled
    hω hJ hj hL u hu₀ hu₁ d s a ha ha₀ hConv Rmin hMin
  have hR : 0 < R := hr.trans hrR
  have hq : d.val 1 ∈ L₀ := d.val.boundary (by simp)
  let L := stripLabels L₀ L₁
  refine ⟨r,hr,hRmin,R,hrR,?_⟩
  filter_upwards [hS, ha] with n hn han
  obtain ⟨ht,g,hg₀,hg₁,hSeam,hEnds,hOpposite,hCore,hClose,hClass,hPerturb⟩ := hn
  let l := stripParameter (s n-a n*R)
  let b := stripParameter (s n+a n*R)
  let m := chordParameter (a n*R)
  have hlb : l ≤ b := (physical_strip_cut_lt (s n) han hR).le
  have hSide (t : CI) (h : t ≤ m) : g (l,t) = d.val 1 ∧ g (b,t) = d.val 1 := by
    obtain ⟨z₀,z₁,hz₀,hz₁,h₀,h₁⟩ := lowerRectSeam_left_right_read (s n) hR han ht t h
    exact ⟨(congrArg g h₀).symm.trans (hSeam z₀ hz₀), (congrArg g h₁).symm.trans (hSeam z₁ hz₁)⟩
  have hTop (x : CI) (hx : x ∈ Icc l b) : g (x,m) = d.val 1 := by
    obtain ⟨z,hz,hz'⟩ := lowerRectSeam_top_read (s n) hR han x hx
    exact (congrArg g hz').symm.trans (hSeam z hz)
  obtain ⟨k,hkIn,hkOut,hk₀,hk₁,hkEnds⟩ := exists_lowerRectangle_complement
    g hg₀ hg₁ hq l b m (fun t h ↦ (hSide t h).1) (fun t h ↦ (hSide t h).2) hTop
  have hkUpper (x : CI) : k (x,1) = (u n) (x,1) :=
    (hkOut (x,1) (Or.inr ⟨mem_univ _,m.property.2⟩)).trans (hOpposite x)
  obtain ⟨hp₀,hp₁,hDiff⟩ := signedSquareClass_diff_eq_lowerPatchRectangle
    g k hg₀ hg₁ hk₀ hk₁ l b m hlb hq hkOut hkIn hTop
  let G := lowerPhysicalRectangle g (s n) (a n) R
  let D := d.val.boundaryRectangleCap hr.le hrR
  obtain ⟨hLeftPhys,hRightPhys,hTopPhys⟩ := normalizedRectangle_artificial_seam hR
  have hG₀ (x : CI) : G (x,0) ∈ L₀ := by
    change lowerPhysicalRectangle g (s n) (a n) R (x,0) ∈ L₀
    rw [lowerPhysicalRectangle_apply]
    change g (lowerSeamSquareRead (s n) (a n) (⟨rectangleBottom R x, R*((0 : CI) : ℝ)⟩ : ℂ)) ∈ L₀
    rw [lowerSeamSquareRead_pair, Set.Icc.coe_zero, mul_zero, mul_zero,
      show chordParameter 0 = 0 from projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)]
    exact hg₀ _
  have hG₁ (x : CI) : G (x,1) ∈ L₀ := by
    change lowerPhysicalRectangle g (s n) (a n) R (x,1) ∈ L₀
    rw [lowerPhysicalRectangle_apply, hSeam _ (hTopPhys x)]
    exact hq
  have hGL (t : CI) : G (0,t) = d.val 1 := hSeam _ (hLeftPhys t)
  have hGR (t : CI) : G (1,t) = d.val 1 := hSeam _ (hRightPhys t)
  obtain ⟨hD₀,hDupper,hDends⟩ := d.val.boundaryRectangleCap_traces hr.le hrR
  have hD₁ (s' : CI) : D (s',1) ∈ L₀ := (hDupper s').symm ▸ hq
  have hdist (p : Square) : dist (G p) (D p) < ε := by
    change dist (lowerPhysicalRectangle g (s n) (a n) R p) (d.val.boundaryRectangleCap hr.le hrR p) < ε
    rw [lowerPhysicalRectangle_apply]
    change dist (g (lowerSeamSquareRead (s n) (a n) (normalizedBoundaryRectangle R p)))
      (d.val.closedMap (boundaryRectangleTerminal hr.le hrR p)) < ε
    rw [boundaryRectangleTerminal_apply]
    exact (hClose _ (normalizedBoundaryRectangle_mem hR.le p)
      (lowerRectangle_norm_le hR.le p)).trans_le (min_le_left ε κ)
  have hDRange : range D ⊆ range d.val.closedMap := by
    rintro _ ⟨z,rfl⟩
    exact ⟨boundaryRectangleTerminal hr.le hrR z,rfl⟩
  obtain ⟨H,hLower,hUpper,hFixed⟩ := hCompare D G hDRange hD₀ hD₁ hG₀ hG₁
    (fun z ↦ by simpa only [dist_comm] using hdist z)
  have hCompareClass : signedSquareClass L false false G hG₀ hG₁ =
      signedSquareClass L false false D hD₀ hD₁ :=
    (signedSquareClass_eq_of_fixed_end_homotopy L false false D G hD₀ hD₁ hG₀ hG₁ H
      (signedSquareEnd D 0) (signedSquareEnd D 1) hLower hUpper
      (hFixed 0 fun t ↦ (hDends t).1.trans (hGL t).symm)
      (hFixed 1 fun t ↦ (hDends t).2.trans (hGR t).symm)).symm
  have hPhysical := patchRectangleClass_eq_lowerPhysicalRectangle L false false g (s n)
    han hR ht hlb hp₀ hp₁ hG₀ hG₁
  have hCap : signedSquareClass L false false D hD₀ hD₁ =
      lowerNativeDiscLabelClass L₀ L₁ (d.val.relClass : DiscClass L₀) := by
    exact d.val.boundaryRectangleCap_signedClass L false hr.le hrR hD₀ hD₁
  refine ⟨g,k,hk₀,hk₁,hkIn,hkOut,hCore,?_,hkUpper,?_,?_,?_⟩
  · intro t
    exact ⟨(hkEnds t).1.trans (hEnds t).1, (hkEnds t).2.trans (hEnds t).2⟩
  · rw [hClass]
    exact hDiff.trans (hPhysical.trans (hCompareClass.trans hCap))

  · intro z
    exact (hPerturb z).trans_le (min_le_right ε κ)
  · intro z hz
    rw [hkOut z hz]
    exact (hPerturb z).trans_le (min_le_right ε κ)


end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.signed_square_lower_rect_seam_controlled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.signed_square_lower_rect_seam_controlled

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.signed_square_lower_disc_class_excision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.signed_square_lower_disc_class_excision
