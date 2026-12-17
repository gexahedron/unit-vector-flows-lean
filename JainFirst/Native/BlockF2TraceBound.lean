module

public import JainFirst.NativeInterface.V2.Strips
public import JainFirst.Native.BlockFEnds
public import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import all JainFirst.Floer.V5.Native.Fredholm2Trace
import all JainFirst.NativeInterface.V2.Strips
import all TauCeti.Analysis.Sobolev.Strip.Jet
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Topology.Order.ProjIcc
import all JainFirst.Floer.Strip

/-!
# A boundary estimate for the literal V2 block jets

The smooth core in V2 is smooth within the closed strip; it need not be smooth
outside that strip. The existing fourth-power trace estimate assumes global
smoothness. A one-dimensional extension by integration supplies exactly the
extension needed to reuse that estimate, without strengthening the V2 core.
-/

public noncomputable section

open Filter Function MeasureTheory Module Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

open NativeInterface.V2

private theorem uniqueDiffOn_closedStrip : UniqueDiffOn ℝ Floer.closedStrip := by
  have heq : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp only [Floer.closedStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]
  rw [heq]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)

/-- The actual V2 weighted jet is continuous up to both sides on its declared core. -/
theorem continuousOn_stripJet {ξ : ℝ × ℝ → CornerCoordinates}
    (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip) (δ : ℝ) :
    ContinuousOn (stripJet δ ξ) Floer.closedStrip := by
  have hd := hξ.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl
  have hs := hd.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
  have ht := hd.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).continuousOn.smul
    (hξ.continuousOn.prodMk (hs.prodMk ht))

private theorem exists_C1_extension {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1)) :
    ∃ G : ℝ → ℝ, ContDiff ℝ 1 G ∧ EqOn G g (Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, deriv G t = deriv g t := by
  let d := derivWithin g (Icc (0 : ℝ) 1)
  have hdc : ContinuousOn d (Icc (0 : ℝ) 1) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  let G : ℝ → ℝ := fun t ↦ g 0 + ∫ r in (0 : ℝ)..t, d (projIcc 0 1 zero_le_one r)
  obtain ⟨hG, hGd⟩ := hdc.contDiff_and_deriv_const_add_integral_comp_projIcc
    zero_le_one (g 0)
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : d t = deriv g t := by
    exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have heq : EqOn G g (Icc (0 : ℝ) 1) := by
    intro t ht
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f' := fun r ↦ d (projIcc 0 1 zero_le_one r)) ht.1
      (hg.continuousOn.mono (Icc_subset_Icc_right ht.2))
      (fun r hr ↦ by
        have hri : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_le ht.2⟩
        have hdr := ((hg.differentiableOn one_ne_zero) r
          (Ioo_subset_Icc_self hri)).differentiableAt (Icc_mem_nhds hri.1 hri.2)
        simpa only [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hri), hder r hri]
          using hdr.hasDerivAt)
      ((hdc.comp_projIcc zero_le_one).intervalIntegrable 0 t)
    dsimp [G]
    rw [hint]
    ring
  refine ⟨G, hG, heq, fun t ht ↦ ?_⟩
  rw [hGd]
  change d (projIcc 0 1 zero_le_one t) = deriv g t
  rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht), hder t ht]

private theorem fourth_boundary_one {ξ : ℝ × ℝ → CornerCoordinates}
    (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip) (s c : ℝ) (hc : c = 0 ∨ c = 1) :
    ‖ξ (s, c)‖ ^ 4 ≤ ∫ t in Icc (0 : ℝ) 1, 7 * ‖stripJet 0 ξ (s, t)‖ ^ 4 := by
  obtain ⟨ℓ, hℓ, hℓv⟩ := exists_dual_vector'' ℝ (ξ (s, c))
  have hℓbound (v : CornerCoordinates) : ‖ℓ v‖ ≤ ‖v‖ :=
    (ℓ.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hℓ)
  let g : ℝ → ℝ := fun t ↦ ℓ (ξ (s, t))
  have hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1) :=
    ℓ.contDiff.comp_contDiffOn (hξ.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht ↦ ht))
  obtain ⟨G, hG, hGg, hGd⟩ := exists_C1_extension hg
  let η : ℝ × ℝ → ℝ := fun z ↦ G z.2
  have hη : ContDiff ℝ 1 η := hG.comp contDiff_snd
  have h := Floer.V5.Native.fourth_trace_slice_inner hη s
  have hv : ‖ξ (s, c)‖ ^ 4 ≤ ‖η (s, 0)‖ ^ 4 + ‖η (s, 1)‖ ^ 4 := by
    have hcv : ‖η (s, c)‖ = ‖ξ (s, c)‖ := by
      rw [show η (s, c) = ℓ (ξ (s, c)) from hGg (by rcases hc with rfl | rfl <;> simp)]
      simp only [hℓv, RCLike.ofReal_real_eq_id, id_eq, norm_norm]
    rw [← hcv]
    rcases hc with rfl | rfl
    · exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)
    · exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
  have hjet (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ‖TauCeti.StripSobolev.jet η (s, t)‖ ≤ ‖stripJet 0 ξ (s, t)‖ := by
    have hn : Floer.closedStrip ∈ 𝓝 (s, t) :=
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds ht)
        (fun _ h ↦ Ioo_subset_Icc_self h)
    have hdξ := (hξ.contDiffAt hn).differentiableAt one_ne_zero
    have hdg : deriv g t = ℓ (fderiv ℝ ξ (s, t) (0, 1)) := by
      exact (ℓ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_slice_right hdξ)).deriv
    have hdη := ((hG.differentiable one_ne_zero t).hasDerivAt).comp_hasFDerivAt
      (s, t) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hfdη : fderiv ℝ η (s, t) = deriv G t • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      hdη.fderiv
    have hval : ‖η (s, t)‖ ≤ ‖stripJet 0 ξ (s, t)‖ := by
      rw [show η (s, t) = ℓ (ξ (s, t)) from hGg (Ioo_subset_Icc_self ht)]
      apply (hℓbound _).trans
      simpa only [stripJet, zero_mul, Real.exp_zero, one_smul] using
        (norm_fst_le (ξ (s, t), fderivWithin ℝ ξ Floer.closedStrip (s, t) (1, 0),
          fderivWithin ℝ ξ Floer.closedStrip (s, t) (0, 1)))
    have htime : ‖deriv G t‖ ≤ ‖stripJet 0 ξ (s, t)‖ := by
      rw [hGd t ht, hdg]
      apply (hℓbound _).trans
      simpa only [stripJet, zero_mul, Real.exp_zero, one_smul,
        fderivWithin_of_mem_nhds hn] using
        (norm_snd_le (fderiv ℝ ξ (s, t) (1, 0), fderiv ℝ ξ (s, t) (0, 1))).trans
          (norm_snd_le (ξ (s, t), fderiv ℝ ξ (s, t) (1, 0),
            fderiv ℝ ξ (s, t) (0, 1)))
    have hsη : fderiv ℝ η (s, t) (1, 0) = 0 := by
      rw [hfdη]
      simp
    have htη : fderiv ℝ η (s, t) (0, 1) = deriv G t := by
      rw [hfdη]
      simp
    change max ‖η (s, t)‖
      (max ‖fderiv ℝ η (s, t) (1, 0)‖ ‖fderiv ℝ η (s, t) (0, 1)‖) ≤ _
    rw [hsη, htη, norm_zero]
    exact max_le hval (max_le (norm_nonneg _) htime)
  have hiη : IntegrableOn (fun t ↦ 7 * ‖TauCeti.StripSobolev.jet η (s, t)‖ ^ 4)
      (Icc (0 : ℝ) 1) :=
    (((TauCeti.StripSobolev.continuous_jet hη).comp
      (continuous_const.prodMk continuous_id)).norm.pow 4 |>.const_mul 7).integrableOn_Icc
  have hiξ : IntegrableOn (fun t ↦ 7 * ‖stripJet 0 ξ (s, t)‖ ^ 4)
      (Icc (0 : ℝ) 1) :=
    (((continuousOn_stripJet hξ 0).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht ↦ ht)).norm.pow 4 |>.const_mul 7).integrableOn_Icc
  apply hv.trans (h.trans ?_)
  rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
  apply setIntegral_mono_on (hiη.mono_set Ioo_subset_Icc_self)
    (hiξ.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
  intro t ht
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hjet t ht) 4)
    (by norm_num)

/-- Both actual boundary values satisfy the fourth-power estimate in the V2 raw jet norm,
assuming only the smoothness within the closed strip required by V2. -/
theorem strip_fourth_boundary_estimate {ξ : ℝ × ℝ → CornerCoordinates}
    (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip) (s : ℝ) :
    ‖ξ (s, 0)‖ ^ 4 + ‖ξ (s, 1)‖ ^ 4 ≤
      ∫ t in Icc (0 : ℝ) 1, 14 * ‖stripJet 0 ξ (s, t)‖ ^ 4 := by
  have h₀ := fourth_boundary_one hξ s 0 (Or.inl rfl)
  have h₁ := fourth_boundary_one hξ s 1 (Or.inr rfl)
  rw [integral_const_mul] at h₀ h₁ ⊢
  linarith

end JainFirst.Native.Slice.Block
