module

public import JainFirst.Pairwise.HorizontalIncomingProducts

@[expose] public noncomputable section

open Set Topology Filter TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

/-- A single map on the original smooth handle source performs both incoming
horizontal completions. The cut is strictly inside a literal open overlap. -/
def horizontalIncomingHandle (R : ℝ) (ν : ℂ) (p : ℝ × Circle) : ℂ × ℂ :=
  if 2 * R < (roundedHandleBase R p).1 then
    horizontalIncomingProduct R (roundedHandleEndSign p) ν (roundedHandleBase R p)
  else globalFlattenedHandle R 1 ν p

theorem horizontalIncomingHandle_unchanged {R : ℝ} (hR : 0 < R)
    (ν : ℂ) (p : ℝ × Circle) (hq : (roundedHandleBase R p).1 ≤ 3 * R) :
    horizontalIncomingHandle R ν p = globalFlattenedHandle R 1 ν p := by
  unfold horizontalIncomingHandle
  split_ifs with h
  · exact horizontalIncomingProduct_handle_overlap hR ν p (by linarith) hq
  · rfl

theorem horizontalIncomingHandle_local_outer {R : ℝ} (hR : 0 < R)
    (ν : ℂ) (p : ℝ × Circle) (hq : 2 * R < (roundedHandleBase R p).1) :
    horizontalIncomingHandle R ν =ᶠ[𝓝 p]
      horizontalIncomingProduct R (roundedHandleEndSign p) ν ∘ roundedHandleBase R := by
  have ht := roundedHandle_time_large_of_positive_base hR p (by linarith)
  have hn : p.1 ≠ 0 := by intro he; simp [he] at ht; linarith
  have hb : ∀ᶠ q : ℝ × Circle in 𝓝 p, 2 * R < (roundedHandleBase R q).1 :=
    (isOpen_lt continuous_const (continuous_roundedHandleBase R).fst).mem_nhds hq
  filter_upwards [hb, roundedHandleEndSign_eventually hn] with q hq hs
  simp only [horizontalIncomingHandle, ite_eq_left hq, Function.comp_apply, hs]

theorem horizontalIncomingHandle_local_inner {R : ℝ} (hR : 0 < R)
    (ν : ℂ) (p : ℝ × Circle) (hq : ¬ 2 * R < (roundedHandleBase R p).1) :
    horizontalIncomingHandle R ν =ᶠ[𝓝 p] globalFlattenedHandle R 1 ν := by
  have hb : ∀ᶠ q : ℝ × Circle in 𝓝 p, (roundedHandleBase R q).1 < 3 * R :=
    (isOpen_lt (continuous_roundedHandleBase R).fst continuous_const).mem_nhds
      (by have := le_of_not_gt hq; change (roundedHandleBase R p).1 < 3 * R; linarith)
  filter_upwards [hb] with q hq
  exact horizontalIncomingHandle_unchanged hR ν q hq.le

theorem contMDiff_horizontalIncomingHandle {R : ℝ} (hR : 0 < R) (ν : ℂ) :
    ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (horizontalIncomingHandle R ν) := by
  intro p
  by_cases hq : 2 * R < (roundedHandleBase R p).1
  · have hg := (contDiff_horizontalIncomingProduct hR (roundedHandleEndSign p) ν).contDiffAt
      (x := roundedHandleBase R p)
    have hb := (contMDiff_roundedHandleBase R).contMDiffAt (x := p)
    exact ((hg.fst.contMDiffAt.comp p hb).prodMk (hg.snd.contMDiffAt.comp p hb)).congr_of_eventuallyEq
      (horizontalIncomingHandle_local_outer hR ν p hq)
  · exact (contMDiff_globalFlattenedHandle hR 1 ν).contMDiffAt.congr_of_eventuallyEq
      (horizontalIncomingHandle_local_inner hR ν p hq)

theorem handleAmbientBase_horizontalIncomingHandle (R : ℝ)
    {ν : ℂ} (hν : ν ≠ 0) (p : ℝ × Circle) :
    handleAmbientBase ν (horizontalIncomingHandle R ν p) = roundedHandleBase R p := by
  unfold horizontalIncomingHandle
  split_ifs
  · exact handleAmbientBase_horizontalIncomingProduct R _ hν _
  · exact handleAmbientBase_globalFlattenedHandle R 1 hν p

theorem horizontalIncomingHandle_isProperMap {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) : IsProperMap (horizontalIncomingHandle R ν) := by
  apply isProperMap_of_comp_of_t2 (contMDiff_horizontalIncomingHandle hR ν).continuous
    (continuous_handleAmbientBase ν)
  have he : handleAmbientBase ν ∘ horizontalIncomingHandle R ν = roundedHandleBase R :=
    funext (handleAmbientBase_horizontalIncomingHandle R hν)
  rw [he]
  exact roundedHandleBase_isProperMap hR

/-- The two incoming labels are still separated throughout the modified region. -/
theorem horizontalPlanarArc_end_sign_injective {R q : ℝ} (hR : 0 < R)
    (hq : 3 * R < q) {κ κ' : ℝ} (hκ : κ ^ 2 = 1) (hκ' : κ' ^ 2 = 1)
    {ν : ℂ} (hν : ν ≠ 0)
    (he : horizontalPlanarArc R κ ν q = horizontalPlanarArc R κ' ν q) : κ = κ' := by
  have hd := horizontalPlanarArc_incoming_extensions_disjoint hR hν
  rcases sq_eq_one_iff.mp hκ with h | h <;>
    rcases sq_eq_one_iff.mp hκ' with h' | h'
  · exact h.trans h'.symm
  · subst κ; subst κ'
    exact False.elim (Set.disjoint_left.mp hd
      (mem_image_of_mem _ hq) (by rw [he]; exact mem_image_of_mem _ hq))
  · subst κ; subst κ'
    exact False.elim (Set.disjoint_left.mp hd
      (mem_image_of_mem _ hq) (by rw [← he]; exact mem_image_of_mem _ hq))
  · exact h.trans h'.symm

theorem horizontalIncomingHandle_injective {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) : Function.Injective (horizontalIncomingHandle R ν) := by
  intro p q he
  have hb := congrArg (handleAmbientBase ν) he
  rw [handleAmbientBase_horizontalIncomingHandle R hν,
    handleAmbientBase_horizontalIncomingHandle R hν] at hb
  by_cases hp : (roundedHandleBase R p).1 ≤ 3 * R
  · have hq : (roundedHandleBase R q).1 ≤ 3 * R := by simpa only [hb] using hp
    rw [horizontalIncomingHandle_unchanged hR ν p hp,
      horizontalIncomingHandle_unchanged hR ν q hq] at he
    exact globalFlattenedHandle_injective hR (by norm_num) (by norm_num) hν he
  · have hp' : 3 * R < (roundedHandleBase R p).1 := lt_of_not_ge hp
    have hq' : 3 * R < (roundedHandleBase R q).1 := by simpa only [hb] using hp'
    have hep : 2 * R < (roundedHandleBase R p).1 := by linarith
    have heq : 2 * R < (roundedHandleBase R q).1 := by linarith
    simp only [horizontalIncomingHandle, ite_eq_left hep, ite_eq_left heq,
      horizontalIncomingProduct_formula hR] at he
    have hs : roundedHandleEndSign p = roundedHandleEndSign q := by
      apply horizontalPlanarArc_end_sign_injective hR hp'
        (roundedHandleEndSign_sq p) (roundedHandleEndSign_sq q) hν
      simpa only [← hb] using congrArg Prod.fst he
    apply globalFlattenedHandle_injective (v := 1) hR (by norm_num) (by norm_num) hν
    have htp := roundedHandle_time_large_of_positive_base hR p (by linarith)
    have htq := roundedHandle_time_large_of_positive_base hR q (by linarith)
    rw [globalFlattenedHandle_outer_tail hR _ (roundedHandleEndSign_sq p) 1 ν p
        (by linarith) (by rw [roundedHandleEndSign_mul]; exact htp.le),
      globalFlattenedHandle_outer_tail hR _ (roundedHandleEndSign_sq q) 1 ν q
        (by linarith) (by rw [roundedHandleEndSign_mul]; exact htq.le), hb, hs]

theorem horizontalIncomingHandle_isClosedEmbedding {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) : IsClosedEmbedding (horizontalIncomingHandle R ν) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (contMDiff_horizontalIncomingHandle hR ν).continuous
    (horizontalIncomingHandle_injective hR hν)
    (horizontalIncomingHandle_isProperMap hR hν).isClosedMap

private theorem complexPair_mfderiv_eventuallyEq {f g : ℝ × Circle → ℂ × ℂ}
    {p : ℝ × Circle} (he : f =ᶠ[𝓝 p] g)
    (u : TangentSpace (𝓘(ℝ).prod (𝓡 1)) p) :
    mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) f p u =
      mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) g p u := by
  have hh := he.mfderiv_eq (I := 𝓘(ℝ).prod (𝓡 1))
    (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
  exact congrArg (fun L => L u) hh

/-- On each incoming end the old handle already factors through the two retained
base coordinates, so their derivative is injective there. -/
theorem roundedHandleBase_mfderiv_injective_on_incoming {R : ℝ} (hR : 0 < R)
    (p : ℝ × Circle) (hp : 3 * R / 2 < (roundedHandleBase R p).1) :
    Function.Injective (mfderiv (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, TraceBase)
      (roundedHandleBase R) p) := by
  let κ := roundedHandleEndSign p
  let g : TraceBase → ℂ × ℂ := fun z =>
    ((z.1 : ℂ) - Complex.I * ((κ * z.1 : ℝ) : ℂ),
     ((κ * z.2 : ℝ) : ℂ) - Complex.I * (z.2 : ℂ))
  have hg : ContDiff ℝ ∞ g := by
    have hq : ContDiff ℝ ∞ (fun z : TraceBase => (z.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have ht : ContDiff ℝ ∞ (fun z : TraceBase => (z.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    have hκq : ContDiff ℝ ∞ (fun z : TraceBase => ((κ * z.1 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
    have hκt : ContDiff ℝ ∞ (fun z : TraceBase => ((κ * z.2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)
    exact (hq.sub (contDiff_const.mul hκq)).prodMk
      (hκt.sub (contDiff_const.mul ht))
  have hm : MDifferentiableAt 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      g (roundedHandleBase R p) :=
    (hg.contDiffAt.fst.contMDiffAt.prodMk hg.contDiffAt.snd.contMDiffAt).mdifferentiableAt
      (by simp)
  have ht : R < κ * p.1 := by
    dsimp [κ]
    rw [roundedHandleEndSign_mul]
    exact roundedHandle_time_large_of_positive_base hR p hp
  have he : globalFlattenedHandle R 1 (1 : ℂ) =ᶠ[𝓝 p] g ∘ roundedHandleBase R := by
    have hq : ∀ᶠ q : ℝ × Circle in 𝓝 p, R / 8 < (roundedHandleBase R q).1 :=
      (isOpen_lt continuous_const (continuous_roundedHandleBase R).fst).mem_nhds
        (by change R / 8 < (roundedHandleBase R p).1; linarith)
    have hs : ∀ᶠ q : ℝ × Circle in 𝓝 p, R < κ * q.1 :=
      (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds ht
    filter_upwards [hq, hs] with q hq hs
    rw [globalFlattenedHandle_outer_tail hR κ (roundedHandleEndSign_sq p) 1 1 q hq hs.le,
      incomingPlanarArc_incoming hR κ 1 _ hq]
    simp only [one_mul]
    rfl
  intro u w huw
  apply globalFlattenedHandle_mfderiv_injective hR 1 (one_ne_zero : (1 : ℂ) ≠ 0) p
  rw [complexPair_mfderiv_eventuallyEq he u, complexPair_mfderiv_eventuallyEq he w,
    mfderiv_comp_apply p hm
      ((contMDiff_roundedHandleBase R).mdifferentiableAt (by simp)),
    mfderiv_comp_apply p hm
      ((contMDiff_roundedHandleBase R).mdifferentiableAt (by simp)), huw]

theorem horizontalIncomingProduct_composed_base_derivative {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (ν : ℂ) (p : ℝ × Circle)
    (u : TangentSpace (𝓘(ℝ).prod (𝓡 1)) p) :
    mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (horizontalIncomingProduct R κ ν ∘ roundedHandleBase R) p u =
      nativeComplexPairTangent (horizontalIncomingProduct R κ ν (roundedHandleBase R p))
        (fderiv ℝ (horizontalIncomingProduct R κ ν) (roundedHandleBase R p)
          (mfderiv (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, TraceBase) (roundedHandleBase R) p u)) := by
  have hg := (contDiff_horizontalIncomingProduct hR κ ν).contDiffAt
    (x := roundedHandleBase R p)
  have hm : MDifferentiableAt 𝓘(ℝ, TraceBase) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (horizontalIncomingProduct R κ ν) (roundedHandleBase R p) :=
    (hg.fst.contMDiffAt.prodMk hg.snd.contMDiffAt).mdifferentiableAt (by simp)
  rw [mfderiv_comp_apply p hm ((contMDiff_roundedHandleBase R).mdifferentiableAt (by simp))]
  exact complexPair_native_fderiv (hg.differentiableAt (by simp)) _

theorem horizontalIncomingHandle_mfderiv_injective {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) (p : ℝ × Circle) :
    Function.Injective (mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (horizontalIncomingHandle R ν) p) := by
  intro u w he
  by_cases hp : 2 * R < (roundedHandleBase R p).1
  · have hh := horizontalIncomingHandle_local_outer hR ν p hp
    rw [complexPair_mfderiv_eventuallyEq hh u, complexPair_mfderiv_eventuallyEq hh w,
      horizontalIncomingProduct_composed_base_derivative hR,
      horizontalIncomingProduct_composed_base_derivative hR] at he
    have hd := (Manifold.tangentSpaceProdEquiv _).symm.injective he
    apply roundedHandleBase_mfderiv_injective_on_incoming hR p (by linarith)
    exact horizontalIncomingProduct_fderiv_injective hR _ hν _ hd
  · have hh := horizontalIncomingHandle_local_inner hR ν p hp
    rw [complexPair_mfderiv_eventuallyEq hh u, complexPair_mfderiv_eventuallyEq hh w] at he
    exact globalFlattenedHandle_mfderiv_injective hR 1 hν p he

theorem horizontalIncomingHandle_area {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : Complex.normSq ν = 1) (p : ℝ × Circle)
    (u w : TangentSpace (𝓘(ℝ).prod (𝓡 1)) p) :
    (show ℝ from nativeComplexPairForm.eval₂ (horizontalIncomingHandle R ν p)
      (mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (horizontalIncomingHandle R ν) p u)
      (mfderiv (𝓘(ℝ).prod (𝓡 1)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (horizontalIncomingHandle R ν) p w)) = 0 := by
  by_cases hp : 2 * R < (roundedHandleBase R p).1
  · have he := horizontalIncomingHandle_local_outer hR ν p hp
    rw [complexPair_mfderiv_eventuallyEq he u, complexPair_mfderiv_eventuallyEq he w,
      horizontalIncomingProduct_composed_base_derivative hR,
      horizontalIncomingProduct_composed_base_derivative hR, he.eq_of_nhds]
    exact horizontalIncomingProduct_area hR _ hν _ _ _
  · have he := horizontalIncomingHandle_local_inner hR ν p hp
    rw [complexPair_mfderiv_eventuallyEq he u, complexPair_mfderiv_eventuallyEq he w,
      he.eq_of_nhds]
    exact globalFlattenedHandle_area hR 1 hν p u w

/-- The two incoming horizontal completions are assembled into one proper
native Lagrangian embedding of the original complete handle source. -/
theorem horizontalIncomingHandle_isLagrangianEmbedding {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : Complex.normSq ν = 1) :
    nativeComplexPairNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod (𝓡 1))
      (horizontalIncomingHandle R ν) := by
  have hn : ν ≠ 0 := by intro h; simp [h] at hν
  have hiso : nativeComplexPairNondegenerate.IsIsotropicMap (𝓘(ℝ).prod (𝓡 1))
      (horizontalIncomingHandle R ν) :=
    SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mpr
      (fun p u w => horizontalIncomingHandle_area hR hν p u w)
  apply hiso.isLagrangianEmbedding_of_finrank
    ⟨(contMDiff_horizontalIncomingHandle hR ν).isImmersion_of_injective_mfderiv
      (by simp) (horizontalIncomingHandle_mfderiv_injective hR hn),
      (horizontalIncomingHandle_isClosedEmbedding hR hn).isEmbedding⟩
  simp [Module.finrank_prod, Complex.finrank_real_complex]

/-- The global incoming completion and the outgoing graph retain their complete
positive overlap, including both collar branches. -/
theorem horizontalIncomingHandle_outgoing_overlap {R : ℝ} (hR : 0 < R)
    (ν : ℂ) (p : ℝ × Circle)
    (hlo : 0 ≤ (roundedHandleBase R p).1)
    (hhi : (roundedHandleBase R p).1 < R / 6) :
    horizontalIncomingHandle R ν p =
      horizontalOutgoingGraph R (roundedHandleSign p) ν (roundedHandleBase R p) := by
  rw [horizontalIncomingHandle_unchanged hR ν p (by linarith)]
  exact globalFlattenedHandle_horizontal_outgoing_overlap hR ν p hlo hhi

theorem roundedHandleEndSign_eq_of_tail {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (hκ : κ ^ 2 = 1) (p : ℝ × Circle) (htail : R ≤ κ * p.1) :
    roundedHandleEndSign p = κ := by
  rcases sq_eq_one_iff.mp hκ with h | h <;> subst κ
  · have hp : ¬ p.1 < 0 := by simp only [one_mul] at htail; linarith
    simp [roundedHandleEndSign, hp]
  · have hp : p.1 < 0 := by simp only [neg_one_mul] at htail; linarith
    simp [roundedHandleEndSign, hp]

/-- The same completed planar factors occur on every exterior overlap of the
single handle map, including the interval before the bends begin. -/
theorem horizontalIncomingHandle_outer_tail {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (hκ : κ ^ 2 = 1) (ν : ℂ) (p : ℝ × Circle)
    (hq : R / 8 < (roundedHandleBase R p).1) (htail : R ≤ κ * p.1) :
    horizontalIncomingHandle R ν p =
      (horizontalPlanarArc R κ ν (roundedHandleBase R p).1,
       ν * (((κ * (roundedHandleBase R p).2 : ℝ) : ℂ) -
         Complex.I * ((roundedHandleBase R p).2 : ℂ))) := by
  unfold horizontalIncomingHandle
  split_ifs with h
  · rw [horizontalIncomingProduct_formula hR,
      roundedHandleEndSign_eq_of_tail hR κ hκ p htail]
  · have hb : |(roundedHandleBase R p).1| ≤ 3 * R :=
      abs_le.mpr ⟨by linarith, by linarith [le_of_not_gt h]⟩
    rw [horizontalPlanarArc_unchanged hR κ ν _ hb]
    exact globalFlattenedHandle_outer_tail hR κ hκ 1 ν p hq htail

theorem horizontalIncomingHandle_horizontal_end {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν.re = -ν.im) (p : ℝ × Circle)
    (hq : 5 * R < (roundedHandleBase R p).1) :
    horizontalIncomingHandle R ν p =
      ((⟨-ν.im * (2 * (roundedHandleBase R p).1 - 4 * R * (roundedHandleEndSign p + 1)),
         4 * R * (roundedHandleEndSign p + 1) * ν.im⟩ : ℂ),
       ν * (((roundedHandleEndSign p * (roundedHandleBase R p).2 : ℝ) : ℂ) -
         Complex.I * ((roundedHandleBase R p).2 : ℂ))) := by
  rw [horizontalIncomingHandle, ite_eq_left (show 2 * R < (roundedHandleBase R p).1 by linarith),
    horizontalIncomingProduct_formula hR,
    horizontalPlanarArc_incoming_coordinates hR _ hν _ hq]

def horizontalIncomingTrace (R : ℝ) (ν : ℂ) (p : roundedTraceSource) : ℂ × ℂ :=
  horizontalIncomingHandle R ν p

theorem horizontalIncomingTrace_isClosedEmbedding {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) : IsClosedEmbedding (horizontalIncomingTrace R ν) :=
  (horizontalIncomingHandle_isClosedEmbedding hR hν).comp
    isClosed_roundedTraceSource.isClosedEmbedding_subtypeVal

theorem horizontalIncomingTrace_isProperMap {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) : IsProperMap (horizontalIncomingTrace R ν) :=
  (horizontalIncomingTrace_isClosedEmbedding hR hν).isProperMap

end JainFirst.Pairwise.GraphTrace
