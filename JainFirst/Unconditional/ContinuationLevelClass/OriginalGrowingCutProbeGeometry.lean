module

public import JainFirst.Floer.NativeStripBoundaryDiscMainComponent
public import JainFirst.Floer.NativeStripUpperDiscMainComponent
public import JainFirst.Unconditional.ContinuationLevelClass.ActualForestSlowRadiusDiagonal
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximal
import JainFirst.Unconditional.ContinuationBreakingPreglue.Coordinates

/-! Literal full cut exteriors give the radial endpoint inequalities used
by original parent-junction probes. The seam is included. These statements
do not concern trimmed bubble domains with deleted attachment holes. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer Floer.V4 StripCompactness StripPrism ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "R2" => (ℝ × ℝ)
local notation "CI" => ChordInterval

/-- The actual closed lower exterior, including its seam, lies outside
the open physical ball of radius aR. The height bound is explicit because
the compact-square vertical coordinate is clamped. -/
theorem native_lower_exterior_radius_le {s a R : ℝ} {z : ℂ}
    (hCut : a*R ∈ Icc (0:ℝ) 1) (hz : z.im ∈ Icc (0:ℝ) 1)
    (hOutside : (stripParameter z.re,chordParameter z.im) ∈ nativeLowerDiscExterior s a R) :
    a*R ≤ dist z (s:ℂ) := by
  have hre : |z.re-s| ≤ dist z (s:ℂ) := by
    simpa only [dist_eq_norm,Complex.sub_re,Complex.ofReal_re] using
      Complex.abs_re_le_norm (z-(s:ℂ))
  have him : z.im ≤ dist z (s:ℂ) := by
    simpa only [dist_eq_norm,Complex.sub_im,Complex.ofReal_im,sub_zero] using
      Complex.im_le_norm (z-(s:ℂ))
  rcases hOutside with (hl | hr) | ht
  · have hleft := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.1 hl.1
    have habs := (neg_le_abs (z.re-s)).trans hre
    linarith only [hleft,habs]
  · have hright := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.1 hr.1
    have habs := (le_abs_self (z.re-s)).trans hre
    linarith only [hright,habs]
  · have hv : (chordParameter (a*R)).val ≤ (chordParameter z.im).val := ht.2
    rw [congrArg Subtype.val (projIcc_of_mem zero_le_one hCut),
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)] at hv
    exact hv.trans him

/-- The upper exterior uses the literal center s+i. Its nonphysical
bottom edge and both vertical sides satisfy the same radial lower bound. -/
theorem native_upper_exterior_radius_le {s a R : ℝ} {z : ℂ}
    (hCut : a*R ∈ Icc (0:ℝ) 1) (hz : z.im ∈ Icc (0:ℝ) 1)
    (hOutside : (stripParameter z.re,chordParameter z.im) ∈ nativeUpperDiscExterior s a R) :
    a*R ≤ dist z ((s:ℂ)+Complex.I) := by
  have hre : |z.re-s| ≤ dist z ((s:ℂ)+Complex.I) := by
    simpa only [dist_eq_norm,Complex.sub_re,Complex.add_re,Complex.ofReal_re,
      Complex.I_re,add_zero] using Complex.abs_re_le_norm (z-((s:ℂ)+Complex.I))
  have him : -(z.im-1) ≤ dist z ((s:ℂ)+Complex.I) := by
    have h := (neg_le_abs (z-((s:ℂ)+Complex.I)).im).trans
      (Complex.abs_im_le_norm (z-((s:ℂ)+Complex.I)))
    simpa only [dist_eq_norm,Complex.sub_im,Complex.add_im,Complex.ofReal_im,
      Complex.I_im,zero_add] using h
  rcases hOutside with (hl | hr) | hb
  · have hleft := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.1 hl.1
    have habs := (neg_le_abs (z.re-s)).trans hre
    linarith only [hleft,habs]
  · have hright := ContinuationBreakingPreglue.stripParameter_strictMono.le_iff_le.1 hr.1
    have habs := (le_abs_self (z.re-s)).trans hre
    linarith only [hright,habs]
  · have hm : 1-a*R ∈ Icc (0:ℝ) 1 := ⟨by linarith [hCut.2],by linarith [hCut.1]⟩
    have hv : (chordParameter z.im).val ≤ (chordParameter (1-a*R)).val := hb.2
    rw [congrArg Subtype.val (projIcc_of_mem zero_le_one hz),
      congrArg Subtype.val (projIcc_of_mem zero_le_one hm)] at hv
    linarith only [hv,him]

private theorem positive_and_ratio_zero_of_growing_lower_bound
    {a R d : ℕ → ℝ} (ha : ∀ᶠ n in atTop,0 < a n)
    (hR : Tendsto R atTop atTop)
    (hBound : ∀ᶠ n in atTop,a n*R n ≤ d n) :
    (∀ᶠ n in atTop,0 < d n) ∧ Tendsto (fun n ↦ a n/d n) atTop (𝓝 0) := by
  have hRp : ∀ᶠ n in atTop,0 < R n := hR.eventually_gt_atTop 0
  have hdp : ∀ᶠ n in atTop,0 < d n := by
    filter_upwards [ha,hRp,hBound] with n han hRn hn
    exact (mul_pos han hRn).trans_le hn
  have hNonneg : ∀ᶠ n in atTop,0 ≤ a n/d n := by
    filter_upwards [ha,hdp] with n han hdn
    exact div_nonneg han.le hdn.le
  have hUpper : ∀ᶠ n in atTop,a n/d n ≤ 1/R n := by
    filter_upwards [hdp,hRp,hBound] with n hdn hRn hn
    exact (div_le_div_iff₀ hdn hRn).2 (by simpa only [one_mul] using hn)
  refine ⟨hdp,squeeze_zero' hNonneg hUpper ?_⟩
  simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hR

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(CI,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {δ₀ δ : ℝ} {N₀ N L₀ : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀} {P : PhysicalAffinePacking u δ N}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}
  {Q : FrozenPayloadPackingTrimmed D' p lo hi K P}
  {ret : FrozenPayloadTrimmedPackingRetains Q₀ Q}
  {level : ι → Fin L₀} {shift : Fin L₀ → ℕ → ℝ}
  {β : Type} {roots : β → NativeBubbleRootDatum form}

/-- A probe tending to the actual parent mark and staying in a full
growing child-cut exterior lies strictly between child and parent scales.
The cut-height bound is derived from the exact relative-width limit
returned by original_forest_exists_strict_cut_diagonal and the actual
parent anchor. No additional image, mass or regularity premise is used. -/
theorem original_boundary_probe_endpoint_ratios_from_slow_cuts
    (hActual : FrozenPayloadPackingActualMaps level shift ret)
    (forest : MatchedNativeBubbleForest P roots)
    {child parent : Fin N} {q : ℂ}
    (hParent : forest.parent child = some (parent,q))
    {top : Bool} (hEdge : (hActual.shapes.shape child).edge = some top)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (R : ℕ → ℝ)
    (hR : Tendsto R atTop atTop)
    (hSlow : Tendsto (fun n ↦
      (R n * |P.scale child (τ n)|) / |P.scale parent (τ n)|) atTop (𝓝 0))
    (x : ℕ → ℂ)
    (hProbe : Tendsto (fun n ↦
      (x n-P.center parent (τ n))/(P.scale parent (τ n):ℂ)) atTop (𝓝 q))
    (hStrip : ∀ᶠ n in atTop,(x n).im ∈ Icc (0:ℝ) 1)
    (hOutside : ∀ᶠ n in atTop,
      (stripParameter (x n).re,chordParameter (x n).im) ∈
        if top then nativeUpperDiscExterior (P.center child (τ n)).re |P.scale child (τ n)| (R n)
        else nativeLowerDiscExterior (P.center child (τ n)).re |P.scale child (τ n)| (R n)) :
    (∀ᶠ n in atTop,0 < dist (x n) (P.center child (τ n))) ∧
      Tendsto (fun n ↦ |P.scale child (τ n)|/dist (x n) (P.center child (τ n)))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dist (x n) (P.center child (τ n))/|P.scale parent (τ n)|)
        atTop (𝓝 0) := by
  have hParentAbs : Tendsto (fun n ↦ |P.scale parent (τ n)|) atTop (𝓝 0) := by
    simpa only [abs_zero,Function.comp_def] using
      ((hActual.shapes.anchors.anchor parent).2.comp hτ.tendsto_atTop).abs
  have hWidth : Tendsto (fun n ↦ |P.scale child (τ n)| *R n) atTop (𝓝 0) := by
    have h := hSlow.mul hParentAbs
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hτ.tendsto_atTop.eventually (P.scale_nonzero parent)] with n hn
    rw [div_mul_cancel₀ _ (abs_ne_zero.mpr hn),mul_comm]
  have hChildPos : ∀ᶠ n in atTop,0 < |P.scale child (τ n)| := by
    filter_upwards [hτ.tendsto_atTop.eventually (P.scale_nonzero child)] with n hn
    exact abs_pos.2 hn
  have hLiteral : ∀ᶠ n in atTop,(P.center child (τ n)).im = if top then 1 else 0 :=
    hτ.tendsto_atTop.eventually ((hActual.shapes.shape child).literalEdge top hEdge)
  have hBound : ∀ᶠ n in atTop,
      |P.scale child (τ n)| *R n ≤ dist (x n) (P.center child (τ n)) := by
    filter_upwards [hWidth.eventually (Iio_mem_nhds zero_lt_one),
      hR.eventually_gt_atTop 0,hChildPos,hLiteral,hStrip,hOutside] with n hn hRn hcn he hx ho
    have hCut : |P.scale child (τ n)| *R n ∈ Icc (0:ℝ) 1 :=
      ⟨(mul_pos hcn hRn).le,hn.le⟩
    cases top
    · have hCenter : ((P.center child (τ n)).re:ℂ) = P.center child (τ n) := by
        apply Complex.ext
        · rfl
        · simpa only [Complex.ofReal_im,Bool.false_eq_true,ite_false] using he.symm
      have h := native_lower_exterior_radius_le hCut hx ho
      rwa [hCenter] at h
    · have hCenter : ((P.center child (τ n)).re:ℂ)+Complex.I = P.center child (τ n) := by
        apply Complex.ext
        · simp only [Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero]
        · simpa only [Complex.add_im,Complex.ofReal_im,Complex.I_im,zero_add,ite_true] using he.symm
      have h := native_upper_exterior_radius_le hCut hx ho
      rwa [hCenter] at h
  obtain ⟨hPositive,hInner⟩ := positive_and_ratio_zero_of_growing_lower_bound hChildPos hR hBound
  refine ⟨hPositive,hInner,?_⟩
  have hCenterLimit := (forest.parent_site hParent).2.2.2.1.comp hτ.tendsto_atTop
  have hDifference : Tendsto (fun n ↦
      (x n-P.center child (τ n))/(P.scale parent (τ n):ℂ)) atTop (𝓝 (0:ℂ)) := by
    have h := hProbe.sub hCenterLimit
    rw [sub_self] at h
    refine h.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← sub_div]
    congr 1
    abel
  simpa only [norm_zero,norm_div,Complex.norm_real,Real.norm_eq_abs,dist_eq_norm] using
    hDifference.norm

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.native_lower_exterior_radius_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.native_lower_exterior_radius_le

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.native_upper_exterior_radius_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.native_upper_exterior_radius_le

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_boundary_probe_endpoint_ratios_from_slow_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_boundary_probe_endpoint_ratios_from_slow_cuts
