module

public import JainFirst.Floer.BoundaryScaleRectangleComplement
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.NativeStripBoundaryScaleRectangularSeam

/-!
# The actual complementary strip of one lower physical disc patch

The exact contracted rectangular seam in a normalized lower bubble branch
is read in both coordinate systems. Filling in the enclosed rectangle gives
a continuous complement with the same two exterior paths and opposite
label. The seam's values are calculated from the original affine source,
not introduced as assumed boundary data for the cap.
-/

public noncomputable section

open CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

private theorem lowerSeamSquareRead_pair (s a x y : ℝ) :
    lowerSeamSquareRead s a (⟨x,y⟩ : ℂ) = (stripParameter (s+a*x), chordParameter (a*y)) := by
  simp [lowerSeamSquareRead, boundaryAffine, Complex.mul_re, Complex.mul_im]

private theorem lowerRectSeam_left_right_read {r a : ℝ} (s : ℝ) (hr : 0 < r) (ha : 0 < a)
    (hTop : a*r ≤ 1) (t : CI) (ht : t ≤ chordParameter (a*r)) :
    ∃ z₀ z₁ : ℂ,
      z₀ ∈ lowerBoundaryRectSeam r ∧ z₁ ∈ lowerBoundaryRectSeam r ∧
      lowerSeamSquareRead s a z₀ = (stripParameter (s-a*r),t) ∧
      lowerSeamSquareRead s a z₁ = (stripParameter (s+a*r),t) := by
  let y := (t : ℝ) / a
  have hM : chordParameter (a*r) = ⟨a*r, mul_nonneg ha.le hr.le, hTop⟩ :=
    projIcc_of_mem zero_le_one ⟨mul_nonneg ha.le hr.le, hTop⟩
  have ht' : (t : ℝ) ≤ a*r := by rw [hM] at ht; exact ht
  have hy : y ∈ Icc (0 : ℝ) r :=
    ⟨div_nonneg t.property.1 ha.le, (div_le_iff₀ ha).2 (by simpa only [mul_comm] using ht')⟩
  have hTime : chordParameter (a*y) = t := by
    change chordParameter (a * ((t : ℝ) / a)) = t
    rw [mul_div_cancel₀ _ ha.ne']
    exact projIcc_of_mem zero_le_one t.property
  refine ⟨⟨-r,y⟩, ⟨r,y⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨by simp [abs_of_pos hr], hy, Or.inl (by simp [abs_of_pos hr])⟩
  · exact ⟨by simp [abs_of_pos hr], hy, Or.inl (abs_of_pos hr)⟩
  · rw [lowerSeamSquareRead_pair, hTime, mul_neg, sub_eq_add_neg]
  · rw [lowerSeamSquareRead_pair, hTime]

private theorem lowerRectSeam_top_read {r a : ℝ} (s : ℝ) (hr : 0 < r) (ha : 0 < a)
    (w : CI) (hw : w ∈ Icc (stripParameter (s-a*r)) (stripParameter (s+a*r))) :
    ∃ z ∈ lowerBoundaryRectSeam r, lowerSeamSquareRead s a z = (w, chordParameter (a*r)) := by
  rcases param_cases w with rfl | rfl | ⟨x,rfl⟩
  · exact ((stripParameter_val_mem_Ioo (s-a*r)).1.not_ge hw.1).elim
  · exact ((stripParameter_val_mem_Ioo (s+a*r)).2.not_ge hw.2).elim
  have hl := stripParameter_strictMono.le_iff_le.1 hw.1
  have hu := stripParameter_strictMono.le_iff_le.1 hw.2
  let ξ := (x-s)/a
  have hξ : |ξ| ≤ r := abs_le.2
    ⟨(le_div_iff₀ ha).2 (by linarith only [hl]), (div_le_iff₀ ha).2 (by linarith only [hu])⟩
  refine ⟨⟨ξ,r⟩, ⟨hξ, ⟨hr.le, le_rfl⟩, Or.inr rfl⟩, ?_⟩
  rw [lowerSeamSquareRead_pair]
  have hX : s + a*ξ = x := by dsimp [ξ]; rw [mul_div_cancel₀ _ ha.ne']; ring
  rw [hX]

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {IN : ModelWithCorners ℝ F H'} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold IN ∞ N]
  {form : SmoothTwoForm IM M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- The selected original lower bubble branch produces both a class-preserving
seamed square and its literal complementary square on the same sequence.
The complement is geometric; its limiting class is not assumed or asserted. -/
theorem exists_eventually_actualStrip_lowerDiscComplement
    (hω : form.IsSymplectic) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j) (hL : L₀ = range j)
    (u : ℕ → Strip P input output)
    (d : HolomorphicDisc IM L₀ (P.complexStructure.freezeSmooth 0))
    (s a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ha₀ : Tendsto a atTop (𝓝 0))
    (hConv : TendstoLocallyUniformlyOn
      (fun n ↦ (u n).complexMap ∘ boundaryAffine false (s n) (a n))
      (fun z ↦ d.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane) :
    ∃ r > (0 : ℝ), ∀ᶠ n in atTop,
      ∃ (g k : C(Square,M)) (hg₀ : ∀ x, g (x,0) ∈ L₀) (hg₁ : ∀ x, g (x,1) ∈ L₁),
        let l := stripParameter (s n-a n*r)
        let b := stripParameter (s n+a n*r)
        let m := chordParameter (a n*r)
        (∀ z ∈ Icc l b ×ˢ Iic m, k z = d.val 1) ∧
        (∀ z ∈ lowerRectangleExterior l b m, k z = g z) ∧
        (∀ x, k (x,0) ∈ L₀ ∧ k (x,1) ∈ L₁) ∧
        (∀ t, k (0,t) = output.val t ∧ k (1,t) = input.val t) ∧
        (∀ x, k (x,1) = (u n).map (x,1)) ∧
        (u n).polygonClass = signedSquareClass (stripLabels L₀ L₁) false true g hg₀ hg₁ := by
  obtain ⟨r, hr, hS⟩ := exists_eventually_actualStrip_lowerRectSeam_contraction
    hω hj hL u d s a (fun n ↦ (ha n).le) ha₀ hConv
  have hM : ∀ᶠ n in atTop, a n * r ≤ 1 := by
    have H : Tendsto (fun n ↦ a n * r) atTop (𝓝 0) := by
      simpa only [zero_mul] using ha₀.mul_const r
    exact (H.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hn ↦ hn.le
  refine ⟨r, hr, ?_⟩
  filter_upwards [hS, hM] with n hn hm
  obtain ⟨g, hg₀, hg₁, hSeam, hEnds, hOpposite, hClass⟩ := hn
  let l := stripParameter (s n-a n*r)
  let b := stripParameter (s n+a n*r)
  let m := chordParameter (a n*r)
  have hSide (t : CI) (ht : t ≤ m) : g (l,t) = d.val 1 ∧ g (b,t) = d.val 1 := by
    obtain ⟨z₀,z₁,hz₀,hz₁,h₀,h₁⟩ := lowerRectSeam_left_right_read (s n) hr (ha n) hm t ht
    exact ⟨(congrArg g h₀).symm.trans (hSeam z₀ hz₀), (congrArg g h₁).symm.trans (hSeam z₁ hz₁)⟩
  have hTop (x : CI) (hx : x ∈ Icc l b) : g (x,m) = d.val 1 := by
    obtain ⟨z,hz,hz'⟩ := lowerRectSeam_top_read (s n) hr (ha n) x hx
    exact (congrArg g hz').symm.trans (hSeam z hz)
  have hq : d.val 1 ∈ L₀ := d.val.boundary (by simp)
  obtain ⟨k, hkIn, hkOut, hkL, hkU, hkEnds⟩ := exists_lowerRectangle_complement
    g hg₀ hg₁ hq l b m (fun t ht ↦ (hSide t ht).1) (fun t ht ↦ (hSide t ht).2) hTop
  refine ⟨g, k, hg₀, hg₁, hkIn, hkOut, fun x ↦ ⟨hkL x,hkU x⟩,
    fun t ↦ ⟨(hkEnds t).1.trans (hEnds t).1, (hkEnds t).2.trans (hEnds t).2⟩, ?_, hClass⟩
  exact fun x ↦ (hkOut (x,1) (Or.inr ⟨mem_univ _, m.property.2⟩)).trans (hOpposite x)

end JainFirst.Floer.V4
