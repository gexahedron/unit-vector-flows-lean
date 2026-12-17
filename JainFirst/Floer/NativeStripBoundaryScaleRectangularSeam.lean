module

public import JainFirst.Floer.BoundaryScaleCompactSeam
public import JainFirst.Floer.NativeStripBoundaryScaleDiscClass
public import JainFirst.Floer.StripQuotientClass
import JainFirst.Floer.StripParameterTopology
import all JainFirst.Floer.NativeStripBoundaryScaleDiscClass
import all JainFirst.Floer.StripDomain

/-!
# The actual normalized lower rectangular seam can be made the node

The three nonphysical sides of a shrinking rectangle are in one fixed
compact annular window of the real boundary-bubble rescaling. On that
window convergence to the actual filled disc puts all three sides inside
a genuine small boundary chart. The compact-strip deformation collapses
that very seam, preserves the original labelled class, and fixes the
whole external chords. This proves an actual topological seam, not a
solution gluing construction and not yet the global class splitting.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

/-- The nonphysical top and two side edges of the normalized lower rectangle
`[-r,r] × [0,r]`. The physical bottom edge is not cut. -/
def lowerBoundaryRectSeam (r : ℝ) : Set ℂ :=
  {z | |z.re| ≤ r ∧ z.im ∈ Icc 0 r ∧ (|z.re| = r ∨ z.im = r)}

private theorem isClosed_lowerBoundaryRectSeam (r : ℝ) : IsClosed (lowerBoundaryRectSeam r) :=
  (isClosed_le Complex.continuous_re.abs continuous_const).inter
    ((isClosed_Icc.preimage Complex.continuous_im).inter
      ((isClosed_eq Complex.continuous_re.abs continuous_const).union
        (isClosed_eq Complex.continuous_im continuous_const)))

private theorem lowerBoundaryRectSeam_radius_le {r : ℝ} {z : ℂ}
    (hz : z ∈ lowerBoundaryRectSeam r) : ‖z‖ ≤ 2 * r := by
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_nonneg hz.2.1.1]
  linarith only [hz.1, hz.2.1.2]

private theorem lowerBoundaryRectSeam_le_radius {r : ℝ} {z : ℂ}
    (hz : z ∈ lowerBoundaryRectSeam r) : r ≤ ‖z‖ := by
  rcases hz.2.2 with he | he
  · rw [← he]
    exact Complex.abs_re_le_norm z
  · rw [← he]
    exact (le_abs_self z.im).trans (Complex.abs_im_le_norm z)

private theorem isCompact_lowerBoundaryRectSeam (r : ℝ) : IsCompact (lowerBoundaryRectSeam r) :=
  (isCompact_closedBall (0 : ℂ) (2*r)).of_isClosed_subset (isClosed_lowerBoundaryRectSeam r)
    (fun _ hz ↦ mem_closedBall_zero_iff.2 (lowerBoundaryRectSeam_radius_le hz))

private theorem lowerBoundaryRectSeam_nonempty {r : ℝ} (hr : 0 ≤ r) : (lowerBoundaryRectSeam r).Nonempty :=
  ⟨(r : ℂ), by simp [lowerBoundaryRectSeam, abs_of_nonneg hr, hr]⟩

/-- Actual normalized points read in the original compact strip square. -/
def lowerSeamSquareRead (s a : ℝ) (z : ℂ) : Square :=
  (stripParameter (boundaryAffine false s a z).re, chordParameter (boundaryAffine false s a z).im)

private theorem continuous_lowerSeamSquareRead (s a : ℝ) : Continuous (lowerSeamSquareRead s a) := by
  have hAffine : Continuous (boundaryAffine false s a) := by
    change Continuous (fun z : ℂ ↦ (s : ℂ) + (a : ℂ) * z)
    fun_prop
  have hTime : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  exact ((continuous_stripParameter.comp Complex.continuous_re).comp hAffine).prodMk
    ((hTime.comp Complex.continuous_im).comp hAffine)

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {IN : ModelWithCorners ℝ F H'} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold IN ∞ N]
  {form : SmoothTwoForm IM M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- On an actual normalized lower boundary disc branch, the three physical
rectangle cut traces can be collapsed simultaneously to the extracted
marked value on every sufficiently late original compactified strip.
The resulting labelled map has the exact original signed integral class. -/
theorem exists_eventually_actualStrip_lowerRectSeam_contraction
    (hω : form.IsSymplectic) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j) (hL : L₀ = range j)
    (u : ℕ → Strip P input output)
    (d : HolomorphicDisc IM L₀ (P.complexStructure.freezeSmooth 0))
    (s a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (ha₀ : Tendsto a atTop (𝓝 0))
    (hConv : TendstoLocallyUniformlyOn
      (fun n ↦ (u n).complexMap ∘ boundaryAffine false (s n) (a n))
      (fun z ↦ d.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane) :
    ∃ r > (0 : ℝ), ∀ᶠ n in atTop,
      ∃ (g : C(Square,M)) (hg₀ : ∀ x, g (x,0) ∈ L₀) (hg₁ : ∀ x, g (x,1) ∈ L₁),
        (∀ z ∈ lowerBoundaryRectSeam r, g (lowerSeamSquareRead (s n) (a n) z) = d.val 1) ∧
        (∀ t, g (0,t) = output.val t ∧ g (1,t) = input.val t) ∧
        (∀ x, g (x,1) = (u n).map (x,1)) ∧
        (u n).polygonClass = signedSquareClass (stripLabels L₀ L₁) false true g hg₀ hg₁ := by
  let q := d.val (1 : ℂ)
  have hq : q ∈ L₀ := d.val.boundary (by simp)
  obtain ⟨δ, hδ, _, T, hT₀, hT₁, hTL, _⟩ := exists_lagrangianBoundary_node_contraction
    hω.isNondegenerate (P.freezeSmooth_tames 0) hj (hL ▸ hq) zero_lt_one
  have hTLabel (τ : CI) (x : ball q δ) (hx : x.val ∈ L₀) : T (τ,x) ∈ L₀ :=
    hL.symm ▸ hTL τ x (hL ▸ hx)
  obtain ⟨r, hr, hTail⟩ := eventually_small_disc_exterior d.val.closedMap (half_pos hδ)
  let K := lowerBoundaryRectSeam r
  have hK := isCompact_lowerBoundaryRectSeam r
  have hKn := lowerBoundaryRectSeam_nonempty hr.le
  have hHalf : K ⊆ boundaryHalfPlane := fun _ hz ↦ hz.2.1.1
  have hUniform := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (hConv.mono hHalf)
  have hA : ∀ᶠ n in atTop, a n * (2*r) < 1 := by
    have H : Tendsto (fun n ↦ a n * (2*r)) atTop (𝓝 0) := by
      simpa only [zero_mul] using ha₀.mul_const (2*r)
    exact H.eventually (gt_mem_nhds zero_lt_one)
  refine ⟨r, hr, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hUniform (δ/2) (half_pos hδ), hA] with n hn hsn
  let F := (u n).map
  let γ := lowerSeamSquareRead (s n) (a n)
  let seam := γ '' K
  have hSeam : IsCompact seam := hK.image (continuous_lowerSeamSquareRead _ _)
  have hSeamn : seam.Nonempty := hKn.image _
  have hUse : seam ⊆ lowerPatchChartRegion F q δ := by
    rintro _ ⟨z, hz, rfl⟩
    let p := boundaryAffine false (s n) (a n) z
    have hInto : p ∈ complexStrip := boundaryAffine_mem_strip false (s n) (ha n) hsn.le
      ⟨hHalf hz, mem_closedBall_zero_iff.2 (lowerBoundaryRectSeam_radius_le hz)⟩
    have hp : p.im < 1 := by
      change (boundaryAffine false (s n) (a n) z).im < 1
      simp only [boundaryAffine, Bool.false_eq_true, ite_false, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, zero_mul, zero_add, add_zero]
      have H : a n * z.im ≤ a n * (2*r) :=
        mul_le_mul_of_nonneg_left (hz.2.1.2.trans (by linarith only [hr])) (ha n)
      exact H.trans_lt hsn
    have hTread : chordParameter p.im = (⟨p.im, hInto⟩ : CI) :=
      projIcc_of_mem zero_le_one hInto
    have hSmall : dist (F (γ z)) q < δ := by
      have he : boundaryScaleCayley z (hHalf hz) ∈ boundaryScaleExterior r := by
        change r * ‖1 - (boundaryScaleCayley z (hHalf hz)).val‖ ≤
          ‖1 + (boundaryScaleCayley z (hHalf hz)).val‖
        rw [boundaryScaleCayley_radius z (hHalf hz)]
        exact mul_le_mul_of_nonneg_right (lowerBoundaryRectSeam_le_radius hz) (norm_nonneg _)
      have ht := hTail _ he
      change dist (d.val (boundaryScaleCayley z (hHalf hz)).val) q < δ/2 at ht
      rw [boundaryScaleCayley_coe] at ht
      have hb := hn z hz
      change dist (d.val ((z - Complex.I) / (z + Complex.I))) (F (γ z)) < δ/2 at hb
      rw [dist_comm] at hb
      exact (dist_triangle _ _ _).trans_lt (by linarith only [hb, ht])
    refine ⟨(stripParameter_val_mem_Ioo p.re).1, (stripParameter_val_mem_Ioo p.re).2, ?_, hSmall⟩
    change (chordParameter p.im).val < 1
    rwa [hTread]
  obtain ⟨g, hg₀, hg₁, hOutside, hNode, hClass⟩ := exists_signedSquare_lower_compactSeam_contraction
    F (u n).atLower (u n).atUpper T hT₀ hT₁ hTLabel seam hSeam hSeamn hUse
  refine ⟨g, hg₀, hg₁, fun z hz ↦ hNode (γ z) (mem_image_of_mem _ hz), ?_, ?_,
    (u n).polygonClass_eq_signedSquareClass.trans hClass⟩
  · intro t
    constructor
    · refine (hOutside (0,t) (fun H ↦ ?_)).trans ((u n).atOutput t)
      have h : (0 : ℝ) < (((0 : CI) : ℝ)) := H.1
      simp at h
    · refine (hOutside (1,t) (fun H ↦ ?_)).trans ((u n).atInput t)
      have h : (((1 : CI) : ℝ)) < (1 : ℝ) := H.2.1
      simp at h
  · intro x
    apply hOutside
    intro H
    have h : (((1 : CI) : ℝ)) < (1 : ℝ) := H.2.2.1
    simp at h

end JainFirst.Floer.V4
