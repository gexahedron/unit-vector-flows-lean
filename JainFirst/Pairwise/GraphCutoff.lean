module

public import JainFirst.Pairwise.GraphTraceExactGraph
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace JainFirst.Pairwise.GraphTrace

noncomputable section

open Set Filter
open scoped Topology ContDiff

/-- A fixed explicit cutoff: zero on the half collar and one outside the collar. -/
def collarCutoff (δ q : ℝ) : ℝ :=
  Real.smoothTransition ((4 * q ^ 2 - δ ^ 2) / (3 * δ ^ 2))

theorem collarCutoff_nonneg (δ q : ℝ) : 0 ≤ collarCutoff δ q :=
  Real.smoothTransition.nonneg _

theorem collarCutoff_le_one (δ q : ℝ) : collarCutoff δ q ≤ 1 :=
  Real.smoothTransition.le_one _

theorem collarCutoff_even (δ q : ℝ) : collarCutoff δ (-q) = collarCutoff δ q := by
  simp [collarCutoff]

theorem contDiff_collarCutoff (δ : ℝ) : ContDiff ℝ ∞ (collarCutoff δ) := by
  unfold collarCutoff
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const).div_const _)

theorem collarCutoff_zero {δ q : ℝ} (hδ : 0 < δ) (hq : |q| ≤ δ / 2) :
    collarCutoff δ q = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have hs : |q| ^ 2 ≤ (δ / 2) ^ 2 := (sq_le_sq₀ (abs_nonneg q) (by positivity)).mpr hq
  nlinarith [sq_abs q]

theorem collarCutoff_one {δ q : ℝ} (hδ : 0 < δ) (hq : δ ≤ |q|) :
    collarCutoff δ q = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by positivity : 0 < 3 * δ ^ 2)).mpr
  have hs : δ ^ 2 ≤ |q| ^ 2 := (sq_le_sq₀ hδ.le (abs_nonneg q)).mpr hq
  nlinarith [sq_abs q]

/-- The interpolation used by the actual collar isotopy. -/
def collarFactor (δ v q : ℝ) : ℝ := 1 - v + v * collarCutoff δ q

theorem collarFactor_nonneg (δ : ℝ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (q : ℝ) :
    0 ≤ collarFactor δ v q := by
  unfold collarFactor
  nlinarith [mul_nonneg hv0 (collarCutoff_nonneg δ q)]

theorem collarFactor_le_one (δ : ℝ) {v : ℝ} (hv0 : 0 ≤ v) (q : ℝ) :
    collarFactor δ v q ≤ 1 := by
  unfold collarFactor
  nlinarith [mul_nonneg hv0 (sub_nonneg.mpr (collarCutoff_le_one δ q))]

theorem contDiff_collarFactor (δ v : ℝ) : ContDiff ℝ ∞ (collarFactor δ v) :=
  contDiff_const.add (contDiff_const.mul (contDiff_collarCutoff δ))

/-- The modified primitive; the cutoff depends only on the first base coordinate. -/
def flattenedPrimitive (f : TraceBase → ℝ) (δ v : ℝ) (z : TraceBase) : ℝ :=
  collarFactor δ v z.1 * f z

/-- A genuine cotangent graph of the derivative of an actual function. -/
def differentialGraph (f : TraceBase → ℝ) (z : TraceBase) : TraceCotangent :=
  (z, fderiv ℝ f z)

theorem differentialGraph_injective (f : TraceBase → ℝ) :
    Function.Injective (differentialGraph f) := by
  intro x y h
  exact congrArg Prod.fst h

theorem contDiffAt_differentialGraph {f : TraceBase → ℝ} {z : TraceBase}
    (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (differentialGraph f) z :=
  contDiffAt_id.prodMk (hf.fderiv_right (by simp))

theorem differentialGraph_hasFDerivAt {f : TraceBase → ℝ} {z : TraceBase}
    (hf : ContDiffAt ℝ ∞ f z) :
    HasFDerivAt (differentialGraph f)
      ((ContinuousLinearMap.id ℝ TraceBase).prod (fderiv ℝ (fderiv ℝ f) z)) z := by
  exact (hasFDerivAt_id z).prodMk
    ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt

theorem differentialGraph_fderiv_injective {f : TraceBase → ℝ} {z : TraceBase}
    (hf : ContDiffAt ℝ ∞ f z) : Function.Injective (fderiv ℝ (differentialGraph f) z) := by
  rw [(differentialGraph_hasFDerivAt hf).fderiv]
  intro x y h
  exact congrArg Prod.fst h

theorem differentialGraph_pullback_zero {f : TraceBase → ℝ} {z : TraceBase}
    (hf : ContDiffAt ℝ ∞ f z) (u w : TraceBase) :
    traceCotangentForm (fderiv ℝ (differentialGraph f) z u)
      (fderiv ℝ (differentialGraph f) z w) = 0 := by
  rw [(differentialGraph_hasFDerivAt hf).fderiv]
  exact sub_eq_zero.mpr ((hf.isSymmSndFDerivAt (by simp)) w u)

theorem differentialGraph_isEmbedding {f : TraceBase → ℝ} {U : Set TraceBase}
    (hf : ∀ z ∈ U, ContDiffAt ℝ ∞ f z) :
    Topology.IsEmbedding (fun z : U => differentialGraph f z) := by
  have hc : Continuous (fun z : U => differentialGraph f z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (contDiffAt_differentialGraph (hf z z.property)).continuousAt.comp
      continuous_subtype_val.continuousAt
  exact Topology.IsEmbedding.of_comp hc continuous_fst Topology.IsEmbedding.subtypeVal

theorem contDiffAt_flattenedPrimitive {f : TraceBase → ℝ} {z : TraceBase}
    (hf : ContDiffAt ℝ ∞ f z) (δ v : ℝ) :
    ContDiffAt ℝ ∞ (flattenedPrimitive f δ v) z :=
  ((contDiff_collarFactor δ v).contDiffAt.comp z contDiffAt_fst).mul hf

/-- The transverse covector slot is merely multiplied by the cutoff.
No derivative of the cutoff occurs in this slot. -/
theorem flattenedPrimitive_transverse {f : TraceBase → ℝ} {z : TraceBase}
    (hf : DifferentiableAt ℝ f z) (δ v : ℝ) :
    fderiv ℝ (flattenedPrimitive f δ v) z (0, 1) =
      collarFactor δ v z.1 * fderiv ℝ f z (0, 1) := by
  have hc := (contDiff_collarFactor δ v).differentiable (by simp) z.1
  have hd := (hc.hasDerivAt.hasFDerivAt.comp z hasFDerivAt_fst).mul hf.hasFDerivAt
  change fderiv ℝ (collarFactor δ v ∘ Prod.fst * f) z (0, 1) = _
  rw [hd.fderiv]
  simp

theorem flattenedPrimitive_fderiv {f : TraceBase → ℝ} {z : TraceBase}
    (hf : DifferentiableAt ℝ f z) (δ v : ℝ) :
    fderiv ℝ (flattenedPrimitive f δ v) z =
      collarFactor δ v z.1 • fderiv ℝ f z +
        (v * deriv (collarCutoff δ) z.1 * f z) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
  have hb := ((contDiff_collarCutoff δ).differentiable (by simp) z.1).hasDerivAt
  have hc : HasDerivAt (collarFactor δ v) (v * deriv (collarCutoff δ) z.1) z.1 :=
    (hb.const_mul v).const_add (1 - v)
  have hd := (hc.hasFDerivAt.comp z hasFDerivAt_fst).mul hf.hasFDerivAt
  change fderiv ℝ (collarFactor δ v ∘ Prod.fst * f) z = _
  rw [hd.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  simp
  ring

/-- The deformation is jointly smooth in its parameter and the base point. -/
theorem contDiffAt_flattenedGraph_family {f : TraceBase → ℝ} {z : TraceBase}
    (hf : ContDiffAt ℝ ∞ f z) (δ v : ℝ) :
    ContDiffAt ℝ ∞
      (fun w : ℝ × TraceBase => differentialGraph (flattenedPrimitive f δ w.1) w.2)
      (v, z) := by
  let e : (ℝ × TraceBase) → TraceCotangent := fun w =>
    (w.2, collarFactor δ w.1 w.2.1 • fderiv ℝ f w.2 +
      (w.1 * deriv (collarCutoff δ) w.2.1 * f w.2) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hdf := (hf.fderiv_right (m := ∞) (by simp)).comp (v, z) contDiffAt_snd
  have hval := hf.comp (v, z) contDiffAt_snd
  have hq : ContDiffAt ℝ ∞ (fun w : ℝ × TraceBase => w.2.1) (v, z) :=
    contDiffAt_fst.comp (v, z) contDiffAt_snd
  have hb := (contDiff_collarCutoff δ).contDiffAt.comp (v, z) hq
  have hdb := (contDiff_infty_iff_deriv.mp (contDiff_collarCutoff δ)).2.contDiffAt.comp (v, z) hq
  have he : ContDiffAt ℝ ∞ e (v, z) := by
    exact contDiffAt_snd.prodMk
      ((((contDiffAt_const.sub contDiffAt_fst).add (contDiffAt_fst.mul hb)).smul hdf).add
        (((contDiffAt_fst.mul hdb).mul hval).smul contDiffAt_const))
  apply he.congr_of_eventuallyEq
  have hfinite : ContDiffAt ℝ 1 f z := hf.of_le (by simp)
  have hd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
    (hfinite.eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)
  have hproj : ∀ᶠ w : ℝ × TraceBase in 𝓝 (v, z), DifferentiableAt ℝ f w.2 :=
    continuous_snd.continuousAt.eventually hd
  filter_upwards [hproj] with w hw
  exact congrArg (Prod.mk w.2) (flattenedPrimitive_fderiv hw δ w.1)

/-- A zero transverse derivative makes the primitive independent of the second
coordinate on each connected open tail; no explicit primitive value is needed. -/
theorem primitive_constant_on_tail {f : TraceBase → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hc : IsPreconnected J) (q : ℝ)
    (hf : ∀ t ∈ J, DifferentiableAt ℝ f (q, t))
    (hzero : ∀ t ∈ J, fderiv ℝ f (q, t) (0, 1) = 0)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) : f (q, a) = f (q, b) := by
  have hd (t : ℝ) (ht : t ∈ J) : HasDerivAt (fun s => f (q, s)) 0 t := by
    have h := (hf t ht).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t q).prodMk (hasDerivAt_id t))
    simpa [Function.comp_def, hzero t ht] using h
  exact hJ.is_const_of_deriv_eq_zero hc
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) ha hb

theorem flattenedPrimitive_constant_on_tail {f : TraceBase → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hc : IsPreconnected J) (q δ v : ℝ)
    (hf : ∀ t ∈ J, DifferentiableAt ℝ f (q, t))
    (hzero : ∀ t ∈ J, fderiv ℝ f (q, t) (0, 1) = 0)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    flattenedPrimitive f δ v (q, a) = flattenedPrimitive f δ v (q, b) := by
  unfold flattenedPrimitive
  rw [primitive_constant_on_tail hJ hc q hf hzero ha hb]

/-- The entire deformation stays in every transverse graph band containing the original.
This estimate needs no primitive-size bound and no bound on a cutoff derivative. -/
theorem flattenedPrimitive_transverse_bound {f : TraceBase → ℝ} {z : TraceBase}
    (hf : DifferentiableAt ℝ f z) (δ : ℝ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |fderiv ℝ (flattenedPrimitive f δ v) z (0, 1)| ≤
      |fderiv ℝ f z (0, 1)| := by
  rw [flattenedPrimitive_transverse hf, abs_mul,
    abs_of_nonneg (collarFactor_nonneg δ hv0 hv1 z.1)]
  exact (mul_le_mul_of_nonneg_right (collarFactor_le_one δ hv0 z.1)
    (abs_nonneg _)).trans_eq (one_mul _)

theorem flattenedPrimitive_at_start (f : TraceBase → ℝ) (δ : ℝ) :
    flattenedPrimitive f δ 0 = f := by
  funext z
  simp [flattenedPrimitive, collarFactor]

theorem flattenedPrimitive_zero_near {f : TraceBase → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {z : TraceBase} (hz : |z.1| < δ / 2) :
    flattenedPrimitive f δ 1 =ᶠ[𝓝 z] (fun _ => 0) := by
  have hband : ∀ᶠ w : TraceBase in 𝓝 z, |w.1| < δ / 2 :=
    (isOpen_lt continuous_fst.abs continuous_const).mem_nhds hz
  filter_upwards [hband] with w hw
  simp [flattenedPrimitive, collarFactor, collarCutoff_zero hδ hw.le]

theorem flattenedPrimitive_unchanged_near {f : TraceBase → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (v : ℝ) {z : TraceBase} (hz : δ < |z.1|) :
    flattenedPrimitive f δ v =ᶠ[𝓝 z] f := by
  have hband : ∀ᶠ w : TraceBase in 𝓝 z, δ < |w.1| :=
    (isOpen_lt continuous_const continuous_fst.abs).mem_nhds hz
  filter_upwards [hband] with w hw
  simp [flattenedPrimitive, collarFactor, collarCutoff_one hδ hw.le]

theorem flattenedGraph_zero_section {f : TraceBase → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {z : TraceBase} (hz : |z.1| < δ / 2) :
    differentialGraph (flattenedPrimitive f δ 1) z = (z, 0) := by
  have he := flattenedPrimitive_zero_near (f := f) hδ hz
  simp only [differentialGraph]
  rw [he.fderiv_eq]
  simp

theorem flattenedGraph_unchanged {f : TraceBase → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (v : ℝ) {z : TraceBase} (hz : δ < |z.1|) :
    differentialGraph (flattenedPrimitive f δ v) z = differentialGraph f z := by
  simp only [differentialGraph]
  rw [(flattenedPrimitive_unchanged_near (f := f) hδ v hz).fderiv_eq]

end
end JainFirst.Pairwise.GraphTrace
