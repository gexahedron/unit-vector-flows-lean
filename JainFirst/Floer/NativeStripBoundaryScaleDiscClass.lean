module

public import JainFirst.Floer.BoundaryScalePatchFilling
public import JainFirst.Floer.ScaledStripData
import all JainFirst.Floer.StripClassCore
import all JainFirst.StripBubble3Boundary

/-!
# The actual normalized strip patch carries the extracted labelled disc class

A real locally uniform boundary-bubble limit of a Hamiltonian strip is
compared to the cap of the same original affine patch. The patch survives
literally on one common finite normalized radius, and the added annulus is
filled inside a centered Lagrangian chart on the correct original label.
The resulting exact integral class is that of the extracted holomorphic
disc. This is a local class attachment, not a global gluing collar or a
comparison with the class of the rest of the original strip.
-/

public noncomputable section

open CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

private theorem eventually_small_disc_exterior {M : Type} [MetricSpace M]
    (g : C(closedDisc, M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ w ∈ boundaryScaleExterior r, dist (g w) (g ⟨1, by simp⟩) < ε := by
  let p : closedDisc := ⟨1, by simp⟩
  have he : ∀ᶠ w in 𝓝 p, g w ∈ ball (g p) ε :=
    g.continuous.continuousAt.tendsto (ball_mem_nhds _ hε)
  obtain ⟨a, ha, hA⟩ := Metric.mem_nhds_iff.1 he
  let r := 2 / a + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : 2 / a < r := lt_add_one _
  refine ⟨r, hr, fun w hw ↦ hA ?_⟩
  have hB : ‖1 + w.val‖ ≤ (2 : ℝ) := by
    have H := norm_add_le (1 : ℂ) w.val
    rw [norm_one] at H
    have hW := mem_closedBall_zero_iff.1 w.property
    linarith only [H, hW]
  change r * ‖1 - w.val‖ ≤ ‖1 + w.val‖ at hw
  have hP : r * ‖1 - w.val‖ ≤ 2 := hw.trans hB
  have hQ : 2 < r * a := by
    have := (div_lt_iff₀ ha).1 hr'
    linarith only [this]
  have hm : ‖1 - w.val‖ < a := by
    by_contra! hBad
    exact (mul_le_mul_of_nonneg_left hBad hr.le).not_gt (hP.trans_lt hQ)
  change dist w.val (1 : ℂ) < a
  rwa [dist_comm, dist_eq_norm]

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {IN : ModelWithCorners ℝ F H'} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold IN ∞ N] [CompactSpace N]
  {form : SmoothTwoForm IM M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

omit [FiniteDimensional ℝ E] [IM.Boundaryless] [CompactSpace M] in
private theorem actualStrip_boundaryScaleLens (upper : Bool)
    (u : Strip P input output) (s : ℝ) {a R : ℝ} (ha : 0 ≤ a) (hR : a * R ≤ 1) :
    ∃ p : C(boundaryScaleLens R, M),
      (∀ w : boundaryScaleLens R,
        p w = u.complexMap (boundaryAffine upper s a (boundaryScaleLensRead R w))) ∧
      ∀ w : boundaryScaleLens R, w.val.val ∈ discBoundary → p w ∈ if upper then L₁ else L₀ := by
  let z := boundaryScaleLensRead R
  let f := boundaryAffine upper s a ∘ z
  have hAffine : Continuous (boundaryAffine upper s a) := by
    cases upper
    · change Continuous (fun z : ℂ ↦ (s : ℂ) + (a : ℂ) * z)
      fun_prop
    · change Continuous (fun z : ℂ ↦ (s : ℂ) + Complex.I - (a : ℂ) * z)
      fun_prop
  have hf : Continuous f := hAffine.comp z.continuous
  have hIn (w : boundaryScaleLens R) : f w ∈ complexStrip :=
    boundaryAffine_mem_strip upper s ha hR ⟨boundaryScaleLensRead_halfPlane R w,
      mem_closedBall_zero_iff.2 (boundaryScaleLensRead_norm_le R w)⟩
  let p : C(boundaryScaleLens R, M) :=
    ⟨u.complexMap ∘ f, u.complexMap_smooth.continuousOn.comp_continuous hf hIn⟩
  refine ⟨p, fun _ ↦ rfl, ?_⟩
  intro w hw
  have him := boundaryScaleLensRead_im_zero R w hw
  have he : z w = (((z w).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using him)
  change u.complexMap (boundaryAffine upper s a (z w)) ∈ if upper then L₁ else L₀
  rw [he]
  cases upper
  · have hh : boundaryAffine false s a (((z w).re : ℝ) : ℂ) = ((s + a * (z w).re : ℝ) : ℂ) := by
      simp [boundaryAffine]
    rw [hh]
    exact u.complexMap_lower _
  · have hh : boundaryAffine true s a (((z w).re : ℝ) : ℂ) =
        ((s - a * (z w).re : ℝ) : ℂ) + Complex.I := by
      simp [boundaryAffine]; ring
    rw [hh]
    exact u.complexMap_upper _

/-- The selected physical boundary-scale patch can be capped on its actual
label, and its exact capped class is that of the genuine analytic limit.
The only convergence input is locally uniform convergence on compact
rescaled sources. No cut, class-conservation, or gluing hypothesis appears. -/
theorem exists_eventually_actualStrip_boundaryScale_discClass
    (hω : form.IsSymplectic) (upper : Bool) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j)
    (hLabel : (if upper then L₁ else L₀) = range j)
    (u : ℕ → Strip P input output)
    (d : HolomorphicDisc IM (if upper then L₁ else L₀)
      (P.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (s a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (ha₀ : Tendsto a atTop (𝓝 0))
    (hConv : TendstoLocallyUniformlyOn
      (fun n ↦ (u n).complexMap ∘ boundaryAffine upper (s n) (a n))
      (fun z ↦ d.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane) :
    ∃ r > (0 : ℝ), ∃ R > r, ∀ᶠ n in atTop,
      ∃ f : LabelledContinuousDisc (if upper then L₁ else L₀),
        (∀ z : ℂ, ∀ hz : z ∈ boundaryHalfPlane, ‖z‖ ≤ r →
          f.map (boundaryScaleCayley z hz) = (u n).complexMap (boundaryAffine upper (s n) (a n) z)) ∧
        (∀ w ∈ boundaryScaleExterior R, f.map w = d.val 1) ∧
        f.relClass = d.val.relClass := by
  let L : Set M := if upper then L₁ else L₀
  let g : LabelledContinuousDisc L := d.val.toLabelledContinuousDisc
  let q := d.val (1 : ℂ)
  have hq : q ∈ L := d.val.boundary (by simp)
  have hRead (w : closedDisc) : g.map w = d.val w.val := d.val.toLabelledContinuousDisc_apply w
  have hNode : g.map (⟨1, by simp⟩ : closedDisc) = q := hRead _
  have hqRange : q ∈ range j := by rw [← hLabel]; exact hq
  have hCompare : ∃ ε > (0 : ℝ), ∀ (f g : LabelledContinuousDisc L),
      (∀ w : closedDisc, dist (f.map w) (g.map w) < ε) → f.relClass = g.relClass := by
    change ∃ ε > (0 : ℝ), ∀ (f g : LabelledContinuousDisc (if upper then L₁ else L₀)),
      (∀ w : closedDisc, dist (f.map w) (g.map w) < ε) → f.relClass = g.relClass
    rw [hLabel]
    exact LabelledContinuousDisc.exists_pos_relClass_eq_of_dist_lt hj.isSmoothEmbedding
  obtain ⟨ε, hε, hCompare⟩ := hCompare
  let η := ε / 3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ, hδη, T, hT₀, hT₁, hTL, hTnear⟩ := exists_lagrangianBoundary_node_contraction
    hω.isNondegenerate (P.freezeSmooth_tames (if upper then 1 else 0)) hj hqRange hη
  have hTlabel (τ : ChordInterval) (x : ball q δ) (hx : x.val ∈ L) : T (τ, x) ∈ L := by
    change T (τ, x) ∈ if upper then L₁ else L₀
    rw [hLabel]
    exact hTL τ x (by rw [← hLabel]; exact hx)
  obtain ⟨r, hr, hTail⟩ := eventually_small_disc_exterior g.map (half_pos hδ)
  have hTail' (w : closedDisc) (hw : w ∈ boundaryScaleExterior r) :
      dist (g.map w) q < δ / 2 := by
    rw [← hNode]
    exact hTail w hw
  let R := r + 1
  have hrr : r < R := lt_add_one _
  let K := boundaryHalfPlane ∩ closedBall (0 : ℂ) R
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const Complex.continuous_im)
  have hUniform := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (hConv.mono (inter_subset_left : K ⊆ boundaryHalfPlane))
  have hScale : ∀ᶠ n in atTop, a n * R ≤ 1 := by
    have H : Tendsto (fun n ↦ a n * R) atTop (𝓝 0) := by simpa only [zero_mul] using ha₀.mul_const R
    exact (H.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
  refine ⟨r, hr, R, hrr, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hUniform (δ / 2) (half_pos hδ), hScale] with n hn hsn
  obtain ⟨p, hp, hpL⟩ := actualStrip_boundaryScaleLens upper (u n) (s n) (ha n) hsn
  have hClose (w : boundaryScaleLens R) : dist (p w) (g.map w.val) < δ / 2 := by
    have hPlane := boundaryScaleLensRead_halfPlane R w
    have H := hn (boundaryScaleLensRead R w) ⟨hPlane,
      mem_closedBall_zero_iff.2 (boundaryScaleLensRead_norm_le R w)⟩
    have he := congrArg Subtype.val (boundaryScaleLensRead_cayley R w)
    rw [boundaryScaleCayley_coe] at he
    rw [dist_comm, hp, hRead]
    simpa only [Function.comp_apply, he] using H
  have hNear (w : boundaryScaleLens R) (hw : w.val ∈ boundaryScaleExterior r) :
      p w ∈ ball q δ := by
    have H := (dist_triangle (p w) (g.map w.val) q).trans_lt
      (add_lt_add (hClose w) (hTail' w.val hw))
    rwa [add_halves] at H
  obtain ⟨f, hI, hO, hFtail⟩ := exists_labelledBoundaryScaleFill hq hη hrr p hpL hNear T hT₀ hT₁ hTlabel hTnear
  have hFg (w : closedDisc) : dist (f.map w) (g.map w) < ε := by
    by_cases hw : w ∈ boundaryScaleLens r
    · rw [hI ⟨w, hw⟩]
      exact (hClose _).trans (by dsimp [η] at hδη; linarith only [hδη, hε])
    have hw' : w ∈ boundaryScaleExterior r := by
      change ¬ ‖1 + w.val‖ ≤ r * ‖1 - w.val‖ at hw
      exact le_of_not_ge hw
    refine (dist_triangle (f.map w) q (g.map w)).trans_lt ?_
    rw [dist_comm q (g.map w)]
    have hf := hFtail w hw'
    have hg := hTail' w hw'
    dsimp [η] at hδη hf
    linarith only [hf, hg, hδη, hε]
  refine ⟨f, ?_, hO, (hCompare f g hFg).trans d.val.toLabelledContinuousDisc_relClass⟩
  intro z hz hzr
  let w := boundaryScaleCayley z hz
  have hw : w ∈ boundaryScaleLens r := by
    change ‖1 + (boundaryScaleCayley z hz).val‖ ≤ r * ‖1 - (boundaryScaleCayley z hz).val‖
    rw [boundaryScaleCayley_radius z hz]
    exact mul_le_mul_of_nonneg_right hzr (norm_nonneg _)
  rw [hI ⟨w, hw⟩, hp, boundaryScaleLensRead_cayley_inv R hz (hzr.trans hrr.le)]

end JainFirst.Floer.V4
