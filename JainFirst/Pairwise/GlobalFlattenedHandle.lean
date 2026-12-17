module

public import JainFirst.Pairwise.RoundedHandleCollars
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

@[expose] public noncomputable section

open Set Topology Filter TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

/-- Which of the two outgoing collars contains a point. It is locally constant
where the outgoing coordinate is small. -/
def roundedHandleSign (p : ℝ × Circle) : ℝ := if (p.2 : ℂ).im < 0 then -1 else 1

theorem roundedHandleSign_sq (p : ℝ × Circle) : roundedHandleSign p ^ 2 = 1 := by
  unfold roundedHandleSign
  split <;> norm_num

theorem roundedHandleSign_spec (p : ℝ × Circle) :
    (p.2 : ℂ).im = roundedHandleSign p * radialRoot (p.2 : ℂ).re := by
  have hc : (p.2 : ℂ).re ^ 2 + (p.2 : ℂ).im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using Circle.normSq_coe p.2
  have hr : radialRoot (p.2 : ℂ).re = |(p.2 : ℂ).im| := by
    rw [radialRoot, show 1 - (p.2 : ℂ).re ^ 2 = (p.2 : ℂ).im ^ 2 by linarith,
      Real.sqrt_sq_eq_abs]
  unfold roundedHandleSign
  split_ifs with hs
  · rw [hr, abs_of_neg hs]
    ring
  · rw [hr, abs_of_nonneg (le_of_not_gt hs), one_mul]

theorem roundedHandle_small_coordinate_im_bound {R : ℝ} (hR : 0 < R)
    (p : ℝ × Circle) (hq : |(roundedHandleBase R p).1| < R / 4) :
    1 / 2 ≤ |(p.2 : ℂ).im| := by
  have hh := collar_root_lower_bound (by positivity : 0 < R / 2) (scaled_lower hR)
    (q := (roundedHandleBase R p).1) (by linarith) p.1
  have hs : |roundedHandleSign p| = 1 := by
    unfold roundedHandleSign
    split <;> norm_num
  rw [roundedHandleBase, mul_div_cancel_right₀ (p.2 : ℂ).re (scaled_pos hR p.1).ne'] at hh
  rw [roundedHandleSign_spec p, abs_mul, hs, one_mul, radialRoot, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact hh

private theorem roundedHandleSign_eventually {p : ℝ × Circle} (hp : (p.2 : ℂ).im ≠ 0) :
    roundedHandleSign =ᶠ[𝓝 p] fun _ => roundedHandleSign p := by
  have hc : Continuous (fun q : ℝ × Circle => (q.2 : ℂ).im) := by fun_prop
  by_cases hs : (p.2 : ℂ).im < 0
  · have hh := (isOpen_lt hc continuous_const).mem_nhds hs
    filter_upwards [hh] with q hq
    simp only [roundedHandleSign, ite_eq_left hs, ite_eq_left hq]
  · have hp' : 0 < (p.2 : ℂ).im := lt_of_le_of_ne (le_of_not_gt hs) (Ne.symm hp)
    have hh := (isOpen_lt continuous_const hc).mem_nhds hp'
    filter_upwards [hh] with q hq
    simp only [roundedHandleSign, ite_eq_right hs, ite_eq_right (not_lt_of_ge hq.le)]

theorem contMDiff_roundedHandleBase (R : ℝ) :
    ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, TraceBase) ∞ (roundedHandleBase R) := by
  have hc : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × Circle => (p.2 : ℂ)) := by
    let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
    exact (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).comp contMDiff_snd
  have hr := Complex.reCLM.contDiff.contMDiff.comp hc
  have hi := Complex.imCLM.contDiff.contMDiff.comp hc
  exact (hr.mul ((contDiff_scaled R).contMDiff.comp contMDiff_fst)).prodMk_space
    (hi.mul contMDiff_fst)

/-- A single actual map replaces both collars on the complete rounded handle.
The threshold lies strictly inside the already unchanged open overlap. -/
def globalFlattenedHandle (R v : ℝ) (ν : ℂ) (p : ℝ × Circle) : ℂ × ℂ :=
  if |(roundedHandleBase R p).1| < R / 6 then
    complexFlattenedGraph R (roundedHandleSign p) v ν (roundedHandleBase R p)
  else rotatedRoundedHandle R ν p

theorem globalFlattenedHandle_eq_original {R : ℝ} (hR : 0 < R)
    (v : ℝ) (ν : ℂ) (p : ℝ × Circle) (hq : R / 8 < |(roundedHandleBase R p).1|) :
    globalFlattenedHandle R v ν p = rotatedRoundedHandle R ν p := by
  unfold globalFlattenedHandle
  split_ifs with hp
  · exact nativeFlattenedCollar_eq_handle_on_overlap hR _ (roundedHandleSign_sq p) ν v p
      (roundedHandleSign_spec p) (by linarith) hq
  · rfl

theorem globalFlattenedHandle_at_start {R : ℝ} (hR : 0 < R) (ν : ℂ) :
    globalFlattenedHandle R 0 ν = rotatedRoundedHandle R ν := by
  funext p
  unfold globalFlattenedHandle
  split_ifs with hp
  · exact nativeFlattenedCollar_at_start_eq_handle hR _ (roundedHandleSign_sq p) ν p
      (roundedHandleSign_spec p) (by linarith)
  · rfl

private theorem globalFlattenedHandle_local_inner {R : ℝ} (hR : 0 < R)
    (v : ℝ) (ν : ℂ) (p : ℝ × Circle) (hq : |(roundedHandleBase R p).1| < R / 6) :
    globalFlattenedHandle R v ν =ᶠ[𝓝 p]
      complexFlattenedGraph R (roundedHandleSign p) v ν ∘ roundedHandleBase R := by
  have him : (p.2 : ℂ).im ≠ 0 := by
    have hb := roundedHandle_small_coordinate_im_bound hR p (by linarith)
    intro he
    simp [he] at hb
    linarith
  have hh : ∀ᶠ q in 𝓝 p, |(roundedHandleBase R q).1| < R / 6 :=
    (isOpen_lt (continuous_roundedHandleBase R).fst.abs continuous_const).mem_nhds hq
  filter_upwards [hh, roundedHandleSign_eventually him] with q hq hs
  simp only [globalFlattenedHandle, ite_eq_left hq, Function.comp_apply, hs]

private theorem globalFlattenedHandle_local_outer {R : ℝ} (hR : 0 < R)
    (v : ℝ) (ν : ℂ) (p : ℝ × Circle) (hq : ¬ |(roundedHandleBase R p).1| < R / 6) :
    globalFlattenedHandle R v ν =ᶠ[𝓝 p] rotatedRoundedHandle R ν := by
  have hh : ∀ᶠ q in 𝓝 p, R / 8 < |(roundedHandleBase R q).1| :=
    (isOpen_lt continuous_const (continuous_roundedHandleBase R).fst.abs).mem_nhds
      (by change R / 8 < |(roundedHandleBase R p).1|; have := le_of_not_gt hq; linarith)
  filter_upwards [hh] with q hq
  exact globalFlattenedHandle_eq_original hR v ν q hq

/-- The two collar replacements assemble into a smooth map on the original
global source. Smoothness across the splice is proved from literal agreement. -/
theorem contMDiff_globalFlattenedHandle {R : ℝ} (hR : 0 < R) (v : ℝ) (ν : ℂ) :
    ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (globalFlattenedHandle R v ν) := by
  intro p
  by_cases hq : |(roundedHandleBase R p).1| < R / 6
  · have hg := contDiffAt_complexFlattenedGraph hR (roundedHandleSign p) v ν
      (roundedHandleBase R p) (by linarith)
    have hb := (contMDiff_roundedHandleBase R).contMDiffAt (x := p)
    exact ((hg.fst.contMDiffAt.comp p hb).prodMk (hg.snd.contMDiffAt.comp p hb)).congr_of_eventuallyEq
      (globalFlattenedHandle_local_inner hR v ν p hq)
  · exact (contMDiff_rotatedRoundedHandle R ν).contMDiffAt.congr_of_eventuallyEq
      (globalFlattenedHandle_local_outer hR v ν p hq)

/-- Two ambient coordinates retained by both collar replacements. -/
def handleAmbientBase (ν : ℂ) (z : ℂ × ℂ) : TraceBase :=
  ((ν⁻¹ * z.1).re, -(ν⁻¹ * z.2).im)

theorem continuous_handleAmbientBase (ν : ℂ) : Continuous (handleAmbientBase ν) := by
  unfold handleAmbientBase
  fun_prop

theorem handleAmbientBase_complexFlattenedGraph (R σ v : ℝ)
    {ν : ℂ} (hν : ν ≠ 0) (z : TraceBase) :
    handleAmbientBase ν (complexFlattenedGraph R σ v ν z) = z := by
  have hh := congrArg Prod.fst
    (graphAreaChart_left_inv (scaled R) σ hν (canonicalFlattenedGraph R σ v z))
  exact hh

theorem handleAmbientBase_rotatedRoundedHandle (R : ℝ)
    {ν : ℂ} (hν : ν ≠ 0) (p : ℝ × Circle) :
    handleAmbientBase ν (rotatedRoundedHandle R ν p) = roundedHandleBase R p := by
  simp only [handleAmbientBase, rotatedRoundedHandle, ← mul_assoc, inv_mul_cancel₀ hν,
    one_mul, roundedHandle, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, roundedHandleBase]
  congr 1 <;> ring

/-- The complete deformation preserves the same two global coordinate functions. -/
theorem handleAmbientBase_globalFlattenedHandle (R v : ℝ)
    {ν : ℂ} (hν : ν ≠ 0) (p : ℝ × Circle) :
    handleAmbientBase ν (globalFlattenedHandle R v ν p) = roundedHandleBase R p := by
  unfold globalFlattenedHandle
  split_ifs
  · exact handleAmbientBase_complexFlattenedGraph R _ v hν _
  · exact handleAmbientBase_rotatedRoundedHandle R hν p

private theorem complexFlattenedGraph_signed_real_pos {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {ν : ℂ} (hν : ν ≠ 0) (z : TraceBase) (hz : |z.1| < R / 4) :
    0 < σ * (ν⁻¹ * (complexFlattenedGraph R σ v ν z).2).re := by
  have he : (ν⁻¹ * (complexFlattenedGraph R σ v ν z).2).re =
      σ * scaled R z.2 + (concreteFlattenedGraph R σ (R / 8) v z).2 (0, 1) := by
    simp only [complexFlattenedGraph, Function.comp_apply, graphAreaChart,
      ← mul_assoc, inv_mul_cancel₀ hν, one_mul, canonicalFlattenedGraph,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero]
    rfl
  rw [he]
  have hb := concreteFlattenedGraph_stays_in_band hR σ hσ (R / 8) hv0 hv1 z hz
  have hf := scaled_lower hR z.2
  rcases sq_eq_one_iff.mp hσ with hs | hs
  · rw [hs] at hb ⊢
    have := (abs_lt.mp hb).1
    nlinarith
  · rw [hs] at hb ⊢
    have := (abs_lt.mp hb).2
    nlinarith

/-- The assembled deformation has no self-intersections. The retained base
coordinates separate the modified region from the unchanged part; the two
opposite graph bands separate its two collars. -/
theorem globalFlattenedHandle_injective {R : ℝ} (hR : 0 < R)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {ν : ℂ} (hν : ν ≠ 0) :
    Function.Injective (globalFlattenedHandle R v ν) := by
  intro p q he
  have hb := congrArg (handleAmbientBase ν) he
  rw [handleAmbientBase_globalFlattenedHandle R v hν,
    handleAmbientBase_globalFlattenedHandle R v hν] at hb
  by_cases hp : |(roundedHandleBase R p).1| < R / 6
  · have hq : |(roundedHandleBase R q).1| < R / 6 := by simpa only [hb] using hp
    have hp' : |(roundedHandleBase R p).1| < R / 4 := by linarith
    have hq' : |(roundedHandleBase R q).1| < R / 4 := by linarith
    have hs : roundedHandleSign p = roundedHandleSign q := by
      have hpr := complexFlattenedGraph_signed_real_pos hR _ (roundedHandleSign_sq p)
        hv0 hv1 hν (roundedHandleBase R p) hp'
      have hqr := complexFlattenedGraph_signed_real_pos hR _ (roundedHandleSign_sq q)
        hv0 hv1 hν (roundedHandleBase R q) hq'
      have her := congrArg (fun z : ℂ × ℂ => (ν⁻¹ * z.2).re) he
      simp only [globalFlattenedHandle, ite_eq_left hp, ite_eq_left hq] at her
      rw [her] at hpr
      rcases sq_eq_one_iff.mp (roundedHandleSign_sq p) with hps | hps <;>
        rcases sq_eq_one_iff.mp (roundedHandleSign_sq q) with hqs | hqs
      · exact hps.trans hqs.symm
      · rw [hps, hqs] at hpr
        rw [hqs] at hqr
        linarith
      · rw [hps, hqs] at hpr
        rw [hqs] at hqr
        linarith
      · exact hps.trans hqs.symm
    apply (rotatedRoundedHandle_isClosedEmbedding hR hν).injective
    rw [← nativeFlattenedCollar_at_start_eq_handle hR _ (roundedHandleSign_sq p) ν p
      (roundedHandleSign_spec p) hp',
      ← nativeFlattenedCollar_at_start_eq_handle hR _ (roundedHandleSign_sq q) ν q
      (roundedHandleSign_spec q) hq']
    change complexFlattenedGraph R (roundedHandleSign p) 0 ν (roundedHandleBase R p) =
      complexFlattenedGraph R (roundedHandleSign q) 0 ν (roundedHandleBase R q)
    rw [hb, hs]
  · have hq : ¬ |(roundedHandleBase R q).1| < R / 6 := by simpa only [hb] using hp
    simp only [globalFlattenedHandle, ite_eq_right hp, ite_eq_right hq] at he
    exact (rotatedRoundedHandle_isClosedEmbedding hR hν).injective he

/-- The complete deformation is proper because it preserves the fixed proper
base map. No separate compactness or escape argument is needed for either collar. -/
theorem globalFlattenedHandle_isProperMap {R : ℝ} (hR : 0 < R)
    (v : ℝ) {ν : ℂ} (hν : ν ≠ 0) : IsProperMap (globalFlattenedHandle R v ν) := by
  apply isProperMap_of_comp_of_t2 (contMDiff_globalFlattenedHandle hR v ν).continuous
    (continuous_handleAmbientBase ν)
  have he : handleAmbientBase ν ∘ globalFlattenedHandle R v ν = roundedHandleBase R :=
    funext (handleAmbientBase_globalFlattenedHandle R v hν)
  rw [he]
  exact roundedHandleBase_isProperMap hR

theorem globalFlattenedHandle_isClosedEmbedding {R : ℝ} (hR : 0 < R)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {ν : ℂ} (hν : ν ≠ 0) :
    IsClosedEmbedding (globalFlattenedHandle R v ν) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (contMDiff_globalFlattenedHandle hR v ν).continuous
    (globalFlattenedHandle_injective hR hv0 hv1 hν)
    (globalFlattenedHandle_isProperMap hR v hν).isClosedMap

private theorem complexPair_mfderiv_congr {f g : ℝ × Circle → ℂ × ℂ}
    {p : ℝ × Circle} (he : f =ᶠ[𝓝 p] g)
    (u : TangentSpace (𝓘(ℝ).prod (𝓡 1)) p) :
    mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) f p u =
      mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) g p u := by
  have hh := he.mfderiv_eq (I := 𝓘(ℝ).prod (𝓡 1)) (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
  exact congrArg (fun L => L u) hh

private theorem complexPair_native_derivative {g : TraceBase → ℂ × ℂ}
    {p : TraceBase} (hg : DifferentiableAt ℝ g p)
    (u : TangentSpace 𝓘(ℝ, TraceBase) p) :
    mfderiv 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) g p u =
      nativeComplexPairTangent (g p) (fderiv ℝ g p u) := by
  have hl : MDifferentiableAt 𝓘(ℝ, TraceBase) 𝓘(ℝ, ℂ) (fun z => (g z).1) p :=
    hg.fst.mdifferentiableAt
  have hr : MDifferentiableAt 𝓘(ℝ, TraceBase) 𝓘(ℝ, ℂ) (fun z => (g z).2) p :=
    hg.snd.mdifferentiableAt
  change mfderiv _ _ (fun z => ((g z).1, (g z).2)) p u = _
  erw [mfderiv_prodMk hl hr]
  unfold nativeComplexPairTangent
  rw [Manifold.tangentSpaceProdEquiv_symm_apply]
  apply Prod.ext
  · change mfderiv 𝓘(ℝ, TraceBase) 𝓘(ℝ, ℂ) (fun z => (g z).1) p u = (fderiv ℝ g p u).1
    erw [mfderiv_eq_fderiv, fderiv.fst hg]
    rfl
  · change mfderiv 𝓘(ℝ, TraceBase) 𝓘(ℝ, ℂ) (fun z => (g z).2) p u = (fderiv ℝ g p u).2
    erw [mfderiv_eq_fderiv, fderiv.snd hg]
    rfl

private theorem graph_composed_base_derivative {R : ℝ} (hR : 0 < R)
    (σ v : ℝ) (ν : ℂ) (p : ℝ × Circle)
    (hp : |(roundedHandleBase R p).1| < R / 4)
    (u : TangentSpace (𝓘(ℝ).prod (𝓡 1)) p) :
    mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (complexFlattenedGraph R σ v ν ∘ roundedHandleBase R) p u =
      nativeComplexPairTangent (complexFlattenedGraph R σ v ν (roundedHandleBase R p))
        (fderiv ℝ (complexFlattenedGraph R σ v ν) (roundedHandleBase R p)
          (mfderiv (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, TraceBase) (roundedHandleBase R) p u)) := by
  have hg := contDiffAt_complexFlattenedGraph hR σ v ν (roundedHandleBase R p) hp
  have hgm : MDifferentiableAt 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (complexFlattenedGraph R σ v ν) (roundedHandleBase R p) :=
    (hg.fst.contMDiffAt.prodMk hg.snd.contMDiffAt).mdifferentiableAt (by simp)
  rw [mfderiv_comp_apply p hgm ((contMDiff_roundedHandleBase R).mdifferentiableAt (by simp))]
  exact complexPair_native_derivative (hg.differentiableAt (by simp)) _

/-- The retained base coordinates form an immersion on both actual collars.
This follows from the already proved global rounded embedding and the exact
time-zero factorization, without assuming a coordinate-rank condition. -/
theorem roundedHandleBase_mfderiv_injective {R : ℝ} (hR : 0 < R)
    (p : ℝ × Circle) (hp : |(roundedHandleBase R p).1| < R / 6) :
    Function.Injective (mfderiv (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, TraceBase)
      (roundedHandleBase R) p) := by
  have he := globalFlattenedHandle_local_inner hR 0 (1 : ℂ) p hp
  rw [globalFlattenedHandle_at_start hR] at he
  intro u w huv
  apply rotatedRoundedHandle_mfderiv_injective hR (one_ne_zero : (1 : ℂ) ≠ 0) p
  rw [complexPair_mfderiv_congr he u, complexPair_mfderiv_congr he w,
    graph_composed_base_derivative hR _ _ _ p (by linarith),
    graph_composed_base_derivative hR _ _ _ p (by linarith), huv]

theorem globalFlattenedHandle_mfderiv_injective {R : ℝ} (hR : 0 < R)
    (v : ℝ) {ν : ℂ} (hν : ν ≠ 0) (p : ℝ × Circle) :
    Function.Injective (mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (globalFlattenedHandle R v ν) p) := by
  intro u w he
  by_cases hp : |(roundedHandleBase R p).1| < R / 6
  · have hh := globalFlattenedHandle_local_inner hR v ν p hp
    rw [complexPair_mfderiv_congr hh u, complexPair_mfderiv_congr hh w,
      graph_composed_base_derivative hR _ _ _ p (by linarith),
      graph_composed_base_derivative hR _ _ _ p (by linarith)] at he
    have hd := (Manifold.tangentSpaceProdEquiv _).symm.injective he
    apply roundedHandleBase_mfderiv_injective hR p hp
    exact complexFlattenedGraph_fderiv_injective hR _ v hν _ (by linarith) hd
  · have hh := globalFlattenedHandle_local_outer hR v ν p hp
    rw [complexPair_mfderiv_congr hh u, complexPair_mfderiv_congr hh w] at he
    exact rotatedRoundedHandle_mfderiv_injective hR hν p he

theorem globalFlattenedHandle_area {R : ℝ} (hR : 0 < R) (v : ℝ)
    {ν : ℂ} (hν : Complex.normSq ν = 1) (p : ℝ × Circle)
    (u w : TangentSpace (𝓘(ℝ).prod (𝓡 1)) p) :
    (show ℝ from nativeComplexPairForm.eval₂ (globalFlattenedHandle R v ν p)
      (mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (globalFlattenedHandle R v ν) p u)
      (mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (globalFlattenedHandle R v ν) p w)) = 0 := by
  by_cases hp : |(roundedHandleBase R p).1| < R / 6
  · have hh := globalFlattenedHandle_local_inner hR v ν p hp
    have hv := hh.eq_of_nhds
    rw [complexPair_mfderiv_congr hh u, complexPair_mfderiv_congr hh w,
      graph_composed_base_derivative hR _ _ _ p (by linarith),
      graph_composed_base_derivative hR _ _ _ p (by linarith), hv]
    exact (nativeComplexPairForm_eval _ _ _).trans
      (complexFlattenedGraph_area hR _ v hν _ (by linarith) _ _)
  · have hh := globalFlattenedHandle_local_outer hR v ν p hp
    rw [complexPair_mfderiv_congr hh u, complexPair_mfderiv_congr hh w, hh.eq_of_nhds]
    exact rotatedRoundedHandle_area R hν p u w

/-- Both collar replacements are now assembled as one actual proper native
Lagrangian embedding of the complete rounded handle. -/
theorem globalFlattenedHandle_isLagrangianEmbedding {R : ℝ} (hR : 0 < R)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {ν : ℂ} (hν : Complex.normSq ν = 1) :
    nativeComplexPairNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod (𝓡 1))
      (globalFlattenedHandle R v ν) := by
  have hn : ν ≠ 0 := by intro h; simp [h] at hν
  have hiso : nativeComplexPairNondegenerate.IsIsotropicMap (𝓘(ℝ).prod (𝓡 1))
      (globalFlattenedHandle R v ν) :=
    SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mpr
      (fun p u w => globalFlattenedHandle_area hR v hν p u w)
  apply hiso.isLagrangianEmbedding_of_finrank
    ⟨(contMDiff_globalFlattenedHandle hR v ν).isImmersion_of_injective_mfderiv
      (by simp) (globalFlattenedHandle_mfderiv_injective hR v hn),
      (globalFlattenedHandle_isClosedEmbedding hR hv0 hv1 hn).isEmbedding⟩
  simp [Module.finrank_prod, Complex.finrank_real_complex]

/-- Joint smoothness in the deformation parameter and in the original global
source. The joining threshold introduces no additional smooth charts. -/
theorem contMDiff_globalFlattenedHandle_family {R : ℝ} (hR : 0 < R) (ν : ℂ) :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 1))) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : ℝ × (ℝ × Circle) => globalFlattenedHandle R p.1 ν p.2) := by
  intro p
  have hb : ContMDiffAt (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 1)))
      𝓘(ℝ, ℝ × TraceBase) ∞
      (fun q : ℝ × (ℝ × Circle) => (q.1, roundedHandleBase R q.2)) p :=
    contMDiffAt_fst.prodMk_space
      ((contMDiff_roundedHandleBase R).contMDiffAt.comp p contMDiffAt_snd)
  have hbc : Continuous (fun q : ℝ × (ℝ × Circle) => roundedHandleBase R q.2) :=
    (continuous_roundedHandleBase R).comp continuous_snd
  by_cases hp : |(roundedHandleBase R p.2).1| < R / 6
  · have him : (p.2.2 : ℂ).im ≠ 0 := by
      have hh := roundedHandle_small_coordinate_im_bound hR p.2 (by linarith)
      intro he
      simp [he] at hh
      linarith
    have hg := contDiffAt_concreteFlattenedGraph_family hR (roundedHandleSign p.2)
      (R / 8) p.1 (roundedHandleBase R p.2) (by linarith)
    have hf := (contDiff_graphAreaChart (contDiff_scaled R) (roundedHandleSign p.2) ν).contDiffAt.comp
      (p.1, roundedHandleBase R p.2) hg
    apply ((hf.fst.contMDiffAt.comp p hb).prodMk (hf.snd.contMDiffAt.comp p hb)).congr_of_eventuallyEq
    have hq : ∀ᶠ q : ℝ × (ℝ × Circle) in 𝓝 p,
        |(roundedHandleBase R q.2).1| < R / 6 :=
      (isOpen_lt hbc.fst.abs continuous_const).mem_nhds hp
    have hs := continuous_snd.continuousAt.eventually (roundedHandleSign_eventually him)
    filter_upwards [hq, hs] with q hq hs
    simp only [globalFlattenedHandle, ite_eq_left hq, hs]
    rfl
  · apply ((contMDiff_rotatedRoundedHandle R ν).comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq
    have hq : ∀ᶠ q : ℝ × (ℝ × Circle) in 𝓝 p,
        R / 8 < |(roundedHandleBase R q.2).1| :=
      (isOpen_lt continuous_const hbc.fst.abs).mem_nhds
        (by change R / 8 < |(roundedHandleBase R p.2).1|; have := le_of_not_gt hp; linarith)
    filter_upwards [hq] with q hq
    exact globalFlattenedHandle_eq_original hR q.1 ν q.2 hq

/-- The final outgoing collar is a literal product on the same global source. -/
theorem globalFlattenedHandle_product {R : ℝ} (hR : 0 < R) (ν : ℂ)
    (p : ℝ × Circle) (hp : |(roundedHandleBase R p).1| < R / 16) :
    globalFlattenedHandle R 1 ν p =
      (ν * ((roundedHandleBase R p).1 : ℂ),
       ν * (((roundedHandleSign p * scaled R (roundedHandleBase R p).2 : ℝ) : ℂ) -
         Complex.I * ((roundedHandleBase R p).2 : ℂ))) := by
  have hq : |(roundedHandleBase R p).1| < R / 6 := by linarith
  rw [globalFlattenedHandle, ite_eq_left hq]
  exact nativeFlattenedCollar_product hR _ ν ⟨roundedHandleBase R p, by change |(roundedHandleBase R p).1| < R / 4; linarith⟩ hp

/-- The actual closed-semicircle trace after assembling both collar replacements. -/
def globalFlattenedTrace (R v : ℝ) (ν : ℂ) (p : roundedTraceSource) : ℂ × ℂ :=
  globalFlattenedHandle R v ν p

theorem globalFlattenedTrace_isClosedEmbedding {R : ℝ} (hR : 0 < R)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {ν : ℂ} (hν : ν ≠ 0) :
    IsClosedEmbedding (globalFlattenedTrace R v ν) :=
  (globalFlattenedHandle_isClosedEmbedding hR hv0 hv1 hν).comp
    isClosed_roundedTraceSource.isClosedEmbedding_subtypeVal

theorem globalFlattenedTrace_isProperMap {R : ℝ} (hR : 0 < R)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {ν : ℂ} (hν : ν ≠ 0) :
    IsProperMap (globalFlattenedTrace R v ν) :=
  (globalFlattenedTrace_isClosedEmbedding hR hv0 hv1 hν).isProperMap

/-- The complete parameterized deformation is proper as well, by the same
retained proper base map together with the unchanged parameter coordinate. -/
theorem globalFlattenedHandle_family_isProperMap {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) :
    IsProperMap (fun p : ℝ × (ℝ × Circle) => (p.1, globalFlattenedHandle R p.1 ν p.2)) := by
  have hc : Continuous (fun p : ℝ × (ℝ × Circle) =>
      (p.1, globalFlattenedHandle R p.1 ν p.2)) :=
    continuous_fst.prodMk (contMDiff_globalFlattenedHandle_family hR ν).continuous
  apply isProperMap_of_comp_of_t2 hc
    (continuous_id.prodMap (continuous_handleAmbientBase ν))
  have he : Prod.map id (handleAmbientBase ν) ∘
      (fun p : ℝ × (ℝ × Circle) => (p.1, globalFlattenedHandle R p.1 ν p.2)) =
      Prod.map id (roundedHandleBase R) := by
    funext p
    apply Prod.ext
    · rfl
    · exact handleAmbientBase_globalFlattenedHandle R p.1 hν p.2
  rw [he]
  exact isProperMap_id.prodMap (roundedHandleBase_isProperMap hR)

end JainFirst.Pairwise.GraphTrace
