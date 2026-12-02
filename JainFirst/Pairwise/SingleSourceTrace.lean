module

public import JainFirst.Pairwise.OutgoingBase
public import JainFirst.Pairwise.HorizontalIncomingHandle
public import JainFirst.Pairwise.HorizontalOutgoingCollar

@[expose] public noncomputable section

open Set Topology Filter TauCeti TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

set_option backward.isDefEq.respectTransparency false

/-- The complete local trace uses an ordinary open subset of the original
smooth cylinder. The deleted generator is sent to the outgoing infinity. -/
def completedTraceDomain : Opens (ℝ × Circle) :=
  ⟨{p | -1 < (p.2 : ℂ).re}, isOpen_lt continuous_const (by fun_prop)⟩

/-- The retained base coordinates after stretching the negative semicircle. -/
def stretchedHandleBase (R : ℝ) (p : ℝ × Circle) : TraceBase :=
  (scaled R p.1 * outgoingStretch (p.2 : ℂ).re, p.1 * (p.2 : ℂ).im)

theorem stretchedHandleBase_unchanged (R : ℝ) (p : ℝ × Circle)
    (hp : -(1 : ℝ) / 4 ≤ (p.2 : ℂ).re) :
    stretchedHandleBase R p = roundedHandleBase R p := by
  simp only [stretchedHandleBase, outgoingStretch_eq_self hp, roundedHandleBase]
  exact Prod.ext (mul_comm _ _) (mul_comm _ _)

theorem stretchedHandleBase_first_neg {R : ℝ} (hR : 0 < R)
    (p : ℝ × Circle) (hp : (p.2 : ℂ).re ∈ Ioo (-1 : ℝ) 0) :
    (stretchedHandleBase R p).1 < 0 :=
  mul_neg_of_pos_of_neg (scaled_pos hR p.1) (outgoingStretch_neg hp)

theorem stretchedHandleBase_first_nonneg {R : ℝ} (hR : 0 < R)
    (p : ℝ × Circle) (hp : 0 ≤ (p.2 : ℂ).re) :
    0 ≤ (stretchedHandleBase R p).1 := by
  rw [stretchedHandleBase_unchanged R p (by linarith)]
  exact mul_nonneg hp (scaled_pos hR p.1).le

theorem stretchedHandleBase_branch_coordinates (R : ℝ) (p : ℝ × Circle) :
    outgoingBase R (p.1, (p.2 : ℂ).re) =
      ((stretchedHandleBase R p).1, roundedHandleSign p * (stretchedHandleBase R p).2) := by
  apply Prod.ext
  · rfl
  have hs := roundedHandleSign_sq p
  simp only [outgoingBase, stretchedHandleBase, roundedHandleSign_spec p, radialRoot]
  linear_combination -(p.1 * Real.sqrt (1 - (p.2 : ℂ).re ^ 2)) * hs

theorem stretchedHandleBase_branch_injective {R : ℝ} (hR : 0 < R)
    (p z : ℝ × Circle) (hp : (p.2 : ℂ).re ∈ Ioo (-1 : ℝ) 0)
    (hz : (z.2 : ℂ).re ∈ Ioo (-1 : ℝ) 0)
    (hs : roundedHandleSign p = roundedHandleSign z)
    (hb : stretchedHandleBase R p = stretchedHandleBase R z) : p = z := by
  have hbase : outgoingBase R (p.1, (p.2 : ℂ).re) =
      outgoingBase R (z.1, (z.2 : ℂ).re) := by
    rw [stretchedHandleBase_branch_coordinates, stretchedHandleBase_branch_coordinates,
      hb, hs]
  have he := outgoingBase_injOn hR hp hz hbase
  have ht : p.1 = z.1 := congrArg (fun w : TraceBase => w.1) he
  have hr : (p.2 : ℂ).re = (z.2 : ℂ).re := congrArg Prod.snd he
  apply Prod.ext ht
  apply Subtype.ext
  apply Complex.ext hr
  rw [roundedHandleSign_spec p, roundedHandleSign_spec z, hs, hr]

theorem continuous_stretchedHandleBase (R : ℝ) :
    Continuous (fun p : completedTraceDomain => stretchedHandleBase R p) := by
  have hr : Continuous (fun p : completedTraceDomain => (p.val.2 : ℂ).re) := by fun_prop
  have hi : Continuous (fun p : completedTraceDomain => (p.val.2 : ℂ).im) := by fun_prop
  have ht : Continuous (fun p : completedTraceDomain => p.val.1) := by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro p
  have hf : ContinuousAt (fun z : completedTraceDomain => outgoingStretch (z.val.2 : ℂ).re) p := by
    change ContinuousAt (outgoingStretch ∘ fun z : completedTraceDomain => (z.val.2 : ℂ).re) p
    exact (contDiffAt_outgoingStretch (r := (p.val.2 : ℂ).re) p.property).continuousAt.comp
      (x := p) hr.continuousAt
  exact (((contDiff_scaled R).continuous.comp ht).continuousAt.mul hf).prodMk
    (ht.continuousAt.mul hi.continuousAt)

theorem stretchedHandleBase_time_bound {R : ℝ} (hR : 0 < R)
    (p : completedTraceDomain) :
    |p.val.1| ≤ |(stretchedHandleBase R p).1| + |(stretchedHandleBase R p).2| := by
  have hc : (p.val.2 : ℂ).re ^ 2 + (p.val.2 : ℂ).im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using Circle.normSq_coe p.val.2
  have hF : p.val.1 ^ 2 ≤ scaled R p.val.1 ^ 2 := by
    have h := abs_le_scaled hR p.val.1
    nlinarith [sq_abs p.val.1, abs_nonneg p.val.1]
  have hf : (p.val.2 : ℂ).re ^ 2 ≤ outgoingStretch (p.val.2 : ℂ).re ^ 2 := by
    by_cases hr : 0 ≤ (p.val.2 : ℂ).re
    · rw [outgoingStretch_eq_self (by linarith : -(1 : ℝ) / 4 ≤ (p.val.2 : ℂ).re)]
    · have h := outgoingStretch_le_self p.property
      have hn : (p.val.2 : ℂ).re < 0 := lt_of_not_ge hr
      nlinarith
  have hm := mul_le_mul hF hf (sq_nonneg _) (sq_nonneg _)
  have hsq : p.val.1 ^ 2 ≤ (stretchedHandleBase R p).1 ^ 2 +
      (stretchedHandleBase R p).2 ^ 2 := by
    dsimp [stretchedHandleBase]
    have hh := congrArg (fun x : ℝ => p.val.1 ^ 2 * x) hc
    nlinarith
  nlinarith [sq_abs p.val.1, sq_abs (stretchedHandleBase R p).1,
    sq_abs (stretchedHandleBase R p).2, abs_nonneg p.val.1,
    abs_nonneg (stretchedHandleBase R p).1, abs_nonneg (stretchedHandleBase R p).2,
    mul_nonneg (abs_nonneg (stretchedHandleBase R p).1)
      (abs_nonneg (stretchedHandleBase R p).2)]

/-- Bounded outgoing coordinates keep the circle parameter away from the
deleted generator. This is the only new compactness estimate needed for
the single-source completion. -/
theorem stretchedHandleBase_circle_bound {R M : ℝ} (hR : 0 < R) (hM : 0 < M) :
    ∃ r₀ ∈ Ioo (-1 : ℝ) 0, ∀ p : completedTraceDomain,
      -M ≤ (stretchedHandleBase R p).1 → r₀ ≤ (p.val.2 : ℂ).re := by
  have hd : 0 < R / 2 := by positivity
  obtain ⟨r₀, hr₀, hf⟩ := outgoingStretch_small_value
    (div_neg_of_neg_of_pos (neg_neg_of_pos hM) hd)
  refine ⟨r₀, hr₀, fun p hq => ?_⟩
  by_contra hp
  have hr : (p.val.2 : ℂ).re < r₀ := lt_of_not_ge hp
  have hs := strictMonoOn_outgoingStretch p.property hr₀.1 hr
  have hneg : outgoingStretch (p.val.2 : ℂ).re < 0 :=
    outgoingStretch_neg ⟨p.property, hr.trans hr₀.2⟩
  have hmul := mul_le_mul_of_nonpos_right (scaled_lower hR p.val.1) hneg.le
  have hlast : R / 2 * outgoingStretch (p.val.2 : ℂ).re < -M := by
    have hlt := (lt_div_iff₀ hd).mp (hs.trans hf)
    simpa only [mul_comm] using hlt
  change -M ≤ scaled R p.val.1 * outgoingStretch (p.val.2 : ℂ).re at hq
  linarith

/-- The retained coordinates form a proper map on the slit cylinder. Its
proof uses compact intervals and the compact native circle only. -/
theorem stretchedHandleBase_isProperMap {R : ℝ} (hR : 0 < R) :
    IsProperMap (fun p : completedTraceDomain => stretchedHandleBase R p) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨continuous_stretchedHandleBase R, fun K hK => ?_⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (id : TraceBase → TraceBase) K)
  let M := max B 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hbound (z : TraceBase) (hz : z ∈ K) : |z.1| ≤ M ∧ |z.2| ≤ M := by
    have hh : ‖z‖ ≤ M := (hB z hz).trans (le_max_left B 1)
    exact ⟨(by simpa only [Real.norm_eq_abs] using (norm_fst_le z).trans hh),
      (by simpa only [Real.norm_eq_abs] using (norm_snd_le z).trans hh)⟩
  obtain ⟨r₀, hr₀, hcircle⟩ := stretchedHandleBase_circle_bound hR hM
  let S : Set (ℝ × Circle) :=
    (Icc (-2 * M) (2 * M) ×ˢ univ) ∩ {p | r₀ ≤ (p.2 : ℂ).re}
  have hS : IsCompact S := by
    exact (isCompact_Icc.prod isCompact_univ).inter_right
      (isClosed_le continuous_const (by fun_prop))
  let C : Set completedTraceDomain := Subtype.val ⁻¹' S
  have himage : (Subtype.val : completedTraceDomain → ℝ × Circle) '' C = S := by
    apply Set.Subset.antisymm
    · rintro p ⟨q, hq, rfl⟩
      exact hq
    · intro p hp
      exact ⟨⟨p, hr₀.1.trans_le hp.2⟩, hp, rfl⟩
  have hC : IsCompact C := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
    rw [himage]
    exact hS)
  apply hC.of_isClosed_subset (hK.isClosed.preimage (continuous_stretchedHandleBase R))
  intro p hp
  obtain ⟨hq, ht⟩ := hbound (stretchedHandleBase R p) hp
  have htime := stretchedHandleBase_time_bound hR p
  have htime' : |p.val.1| ≤ 2 * M := by linarith
  refine ⟨⟨?_, mem_univ _⟩, ?_⟩
  · exact ⟨by linarith [(abs_le.mp htime').1], (abs_le.mp htime').2⟩
  · exact hcircle p (by linarith [(abs_le.mp hq).1])

/-- Both completed incoming ends and both complete outgoing graphs are one
actual map. Its smooth source is fixed before any geometric property is
proved. -/
def completedHandle (R : ℝ) (ν : ℂ) (p : ℝ × Circle) : ℂ × ℂ :=
  if (p.2 : ℂ).re < 0 then
    horizontalOutgoingGraph R (roundedHandleSign p) ν (stretchedHandleBase R p)
  else horizontalIncomingHandle R ν p

def completedLocalTrace (R : ℝ) (ν : ℂ) (p : completedTraceDomain) : ℂ × ℂ :=
  completedHandle R ν p

theorem completedHandle_incoming (R : ℝ) (ν : ℂ) (p : ℝ × Circle)
    (hp : 0 ≤ (p.2 : ℂ).re) :
    completedHandle R ν p = horizontalIncomingHandle R ν p := by
  simp only [completedHandle, ite_eq_right (not_lt_of_ge hp)]

theorem completedHandle_outgoing (R : ℝ) (ν : ℂ) (p : ℝ × Circle)
    (hp : (p.2 : ℂ).re < 0) :
    completedHandle R ν p =
      horizontalOutgoingGraph R (roundedHandleSign p) ν (stretchedHandleBase R p) := by
  simp only [completedHandle, ite_eq_left hp]

/-- The two formulas coincide on a genuine open neighbourhood of either
attaching line. No smooth gluing theorem or boundary structure is used. -/
theorem completedHandle_unchanged_near_seam {R : ℝ} (hR : 0 < R)
    (ν : ℂ) (p : ℝ × Circle) (hr : -(1 : ℝ) / 4 ≤ (p.2 : ℂ).re)
    (hq : |(roundedHandleBase R p).1| < R / 32) :
    completedHandle R ν p = horizontalIncomingHandle R ν p := by
  by_cases hp : (p.2 : ℂ).re < 0
  · rw [completedHandle_outgoing R ν p hp, stretchedHandleBase_unchanged R p hr,
      horizontalIncomingHandle_unchanged hR ν p (by linarith [(abs_lt.mp hq).2]),
      horizontalOutgoingGraph_unchanged hR _ ν _
        (by linarith [(abs_lt.mp hq).1]) (by linarith [(abs_lt.mp hq).2]),
      outgoingGraph_product R _ ν _ (abs_lt.mp hq).2,
      globalFlattenedHandle_product hR ν p (by linarith)]
  · exact completedHandle_incoming R ν p (le_of_not_gt hp)

theorem handleAmbientBase_completedHandle (R : ℝ) {ν : ℂ} (hν : ν ≠ 0)
    (p : ℝ × Circle) :
    handleAmbientBase ν (completedHandle R ν p) = stretchedHandleBase R p := by
  by_cases hp : (p.2 : ℂ).re < 0
  · rw [completedHandle_outgoing R ν p hp, handleAmbientBase_horizontalOutgoingGraph R _ hν]
  · rw [completedHandle_incoming R ν p (le_of_not_gt hp),
      handleAmbientBase_horizontalIncomingHandle R hν,
      stretchedHandleBase_unchanged R p (by linarith [le_of_not_gt hp])]

private theorem outgoingGraph_label_injective {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) {σ σ' : ℝ} (hσ : σ ^ 2 = 1) (hσ' : σ' ^ 2 = 1)
    (p z : TraceBase) (hp : p.1 < 0) (hz : z.1 < 0)
    (he : horizontalOutgoingGraph R σ ν p = horizontalOutgoingGraph R σ' ν z) : σ = σ' := by
  have hleft := horizontalOutgoingGraph_signed_real_pos hR σ hσ hν p (by linarith)
  have hright := horizontalOutgoingGraph_signed_real_pos hR σ' hσ' hν z (by linarith)
  have hw := congrArg (fun w : ℂ × ℂ => (ν⁻¹ * w.2).re) he
  rw [hw] at hleft
  rcases sq_eq_one_iff.mp hσ with h | h <;>
    rcases sq_eq_one_iff.mp hσ' with h' | h'
  · exact h.trans h'.symm
  · rw [h, h'] at hleft
    rw [h'] at hright
    linarith
  · rw [h, h'] at hleft
    rw [h'] at hright
    linarith
  · exact h.trans h'.symm

/-- Global injectivity on the actual slit-cylinder source. Retained base
coordinates separate the incoming half from the outgoing charts; their
opposite graph bands separate the two outgoing branches. -/
theorem completedLocalTrace_injective {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) : Function.Injective (completedLocalTrace R ν) := by
  intro p z he
  apply Subtype.ext
  have hb := congrArg (handleAmbientBase ν) he
  change handleAmbientBase ν (completedHandle R ν p) =
    handleAmbientBase ν (completedHandle R ν z) at hb
  rw [handleAmbientBase_completedHandle R hν, handleAmbientBase_completedHandle R hν] at hb
  change completedHandle R ν p = completedHandle R ν z at he
  have hsame : (p.val.2 : ℂ).re < 0 ↔ (z.val.2 : ℂ).re < 0 := by
    constructor
    · intro hp
      by_contra hz
      have hpn := stretchedHandleBase_first_neg hR p ⟨p.property, hp⟩
      have hzp := stretchedHandleBase_first_nonneg hR z (le_of_not_gt hz)
      rw [hb] at hpn
      linarith
    · intro hz
      by_contra hp
      have hzn := stretchedHandleBase_first_neg hR z ⟨z.property, hz⟩
      have hpp := stretchedHandleBase_first_nonneg hR p (le_of_not_gt hp)
      rw [hb] at hpp
      linarith
  by_cases hp : (p.val.2 : ℂ).re < 0
  · have hz := hsame.mp hp
    rw [completedHandle_outgoing R ν p hp, completedHandle_outgoing R ν z hz] at he
    have hs := outgoingGraph_label_injective hR hν
      (roundedHandleSign_sq p) (roundedHandleSign_sq z) _ _
      (stretchedHandleBase_first_neg hR p ⟨p.property, hp⟩)
      (stretchedHandleBase_first_neg hR z ⟨z.property, hz⟩) he
    exact stretchedHandleBase_branch_injective hR p z ⟨p.property, hp⟩
      ⟨z.property, hz⟩ hs hb
  · have hz : ¬ (z.val.2 : ℂ).re < 0 := fun h => hp (hsame.mpr h)
    rw [completedHandle_incoming R ν p (le_of_not_gt hp),
      completedHandle_incoming R ν z (le_of_not_gt hz)] at he
    exact horizontalIncomingHandle_injective hR hν he

private theorem circle_im_ne_zero {p : ℝ × Circle}
    (hp : (p.2 : ℂ).re ∈ Ioo (-1 : ℝ) 0) : (p.2 : ℂ).im ≠ 0 := by
  have hc : (p.2 : ℂ).re ^ 2 + (p.2 : ℂ).im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using Circle.normSq_coe p.2
  intro he
  rw [he] at hc
  nlinarith [hp.1, hp.2]

private theorem handleSign_eventually {p : ℝ × Circle} (hp : (p.2 : ℂ).im ≠ 0) :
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

theorem completedHandle_local_outer (R : ℝ) (ν : ℂ) (p : ℝ × Circle)
    (hp : (p.2 : ℂ).re ∈ Ioo (-1 : ℝ) 0) :
    completedHandle R ν =ᶠ[𝓝 p]
      horizontalOutgoingGraph R (roundedHandleSign p) ν ∘ stretchedHandleBase R := by
  have hr : ∀ᶠ z : ℝ × Circle in 𝓝 p, (z.2 : ℂ).re < 0 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hp.2
  filter_upwards [hr, handleSign_eventually (circle_im_ne_zero hp)] with z hz hs
  simp only [completedHandle, ite_eq_left hz, hs, Function.comp_apply]

theorem completedHandle_local_inner {R : ℝ} (hR : 0 < R) (ν : ℂ)
    (p : ℝ × Circle) (hp : 0 ≤ (p.2 : ℂ).re) :
    completedHandle R ν =ᶠ[𝓝 p] horizontalIncomingHandle R ν := by
  by_cases hpos : 0 < (p.2 : ℂ).re
  · have hr : ∀ᶠ z : ℝ × Circle in 𝓝 p, 0 < (z.2 : ℂ).re :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hpos
    filter_upwards [hr] with z hz
    exact completedHandle_incoming R ν z hz.le
  · have hz : (p.2 : ℂ).re = 0 := le_antisymm (le_of_not_gt hpos) hp
    have hq : (roundedHandleBase R p).1 = 0 := by simp [roundedHandleBase, hz]
    have hr : ∀ᶠ z : ℝ × Circle in 𝓝 p, -(1 : ℝ) / 4 < (z.2 : ℂ).re :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds
        (by change -(1 : ℝ) / 4 < (p.2 : ℂ).re; rw [hz]; norm_num)
    have hb : ∀ᶠ z : ℝ × Circle in 𝓝 p, |(roundedHandleBase R z).1| < R / 32 :=
      (isOpen_lt (continuous_roundedHandleBase R).fst.abs continuous_const).mem_nhds
        (by change |(roundedHandleBase R p).1| < R / 32; rw [hq, abs_zero]; positivity)
    filter_upwards [hr, hb] with z hz hzb
    exact completedHandle_unchanged_near_seam hR ν z hz.le hzb

/-- Smooth real coordinates on the cylinder, without choosing an angle. -/
def handleRealCoordinates (p : ℝ × Circle) : TraceBase := (p.1, (p.2 : ℂ).re)

theorem contMDiff_handleRealCoordinates :
    ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, TraceBase) ∞ handleRealCoordinates := by
  have hc : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × Circle => (p.2 : ℂ)) := by
    let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
    exact (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).comp contMDiff_snd
  exact contMDiff_fst.prodMk_space (Complex.reCLM.contDiff.contMDiff.comp hc)

theorem contMDiffAt_stretchedHandleBase (R : ℝ) (p : ℝ × Circle)
    (hp : -1 < (p.2 : ℂ).re) :
    ContMDiffAt (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, TraceBase) ∞ (stretchedHandleBase R) p := by
  have hc : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun z : ℝ × Circle => (z.2 : ℂ)) := by
    let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
    exact (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).comp contMDiff_snd
  have hr := (Complex.reCLM.contDiff.contMDiff.comp hc).contMDiffAt (x := p)
  have hi := (Complex.imCLM.contDiff.contMDiff.comp hc).contMDiffAt (x := p)
  have hf := (contDiffAt_outgoingStretch hp).contMDiffAt.comp p hr
  have ht : ContMDiffAt (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ) ∞
      (Prod.fst : ℝ × Circle → ℝ) p := contMDiffAt_fst
  have hF := (contDiff_scaled R).contMDiff.contMDiffAt.comp p ht
  exact (hF.mul hf).prodMk_space (ht.mul hi)

theorem contDiffAt_horizontalOutgoingGraph {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (ν : ℂ) (z : TraceBase) (hz : z.1 < R / 4) :
    ContDiffAt ℝ ∞ (horizontalOutgoingGraph R σ ν) z :=
  contDiffAt_exactTraceGraph (contDiff_scaled R) σ ν
    (contDiffAt_horizontalOutgoingPrimitive hR σ z hz)

theorem contMDiffAt_completedHandle {R : ℝ} (hR : 0 < R) (ν : ℂ)
    (p : ℝ × Circle) (hp : -1 < (p.2 : ℂ).re) :
    ContMDiffAt (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (completedHandle R ν) p := by
  by_cases hr : (p.2 : ℂ).re < 0
  · have hq := stretchedHandleBase_first_neg hR p ⟨hp, hr⟩
    have hg := contDiffAt_horizontalOutgoingGraph hR (roundedHandleSign p) ν
      (stretchedHandleBase R p) (by linarith)
    have hb := contMDiffAt_stretchedHandleBase R p hp
    exact ((hg.fst.contMDiffAt.comp p hb).prodMk
      (hg.snd.contMDiffAt.comp p hb)).congr_of_eventuallyEq
        (completedHandle_local_outer R ν p ⟨hp, hr⟩)
  · exact (contMDiff_horizontalIncomingHandle hR ν).contMDiffAt.congr_of_eventuallyEq
      (completedHandle_local_inner hR ν p (le_of_not_gt hr))

/-- Smoothness across both attachments is ordinary smoothness on one open
subset of the cylinder, proved from the displayed local identities. -/
theorem contMDiff_completedLocalTrace {R : ℝ} (hR : 0 < R) (ν : ℂ) :
    ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (completedLocalTrace R ν) := by
  intro p
  exact (contMDiffAt_completedHandle hR ν p p.property).comp p
    contMDiff_subtype_val.contMDiffAt

theorem completedLocalTrace_isProperMap {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) : IsProperMap (completedLocalTrace R ν) := by
  apply isProperMap_of_comp_of_t2 (contMDiff_completedLocalTrace hR ν).continuous
    (continuous_handleAmbientBase ν)
  have he : handleAmbientBase ν ∘ completedLocalTrace R ν =
      fun p : completedTraceDomain => stretchedHandleBase R p :=
    funext fun p => handleAmbientBase_completedHandle R hν p
  rw [he]
  exact stretchedHandleBase_isProperMap hR

/-- The complete horizontally ended local trace is a proper topological
embedding of its explicit smooth source. -/
theorem completedLocalTrace_isClosedEmbedding {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) : IsClosedEmbedding (completedLocalTrace R ν) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (contMDiff_completedLocalTrace hR ν).continuous
    (completedLocalTrace_injective hR hν)
    (completedLocalTrace_isProperMap hR hν).isClosedMap

end JainFirst.Pairwise.GraphTrace
