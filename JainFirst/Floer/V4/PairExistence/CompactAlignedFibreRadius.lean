module

public import JainFirst.Floer.V4.PairExistence.CompactFibreCoordinateInverse
import all JainFirst.Floer.V4.PairExistence.CompactFibreCoordinateInverse
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! A compact family whose fibre derivatives are normalized at its
limiting centres admits one genuine source ball on an open neighbourhood. -/

public noncomputable section

open Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Compact limiting frames with unit vertical derivative give a common
radius of genuine fibre injectivity and invertibility on a whole open
parameter neighbourhood. The stated domain can also enforce geometric
conditions such as membership in the actual stationary chart target. -/
theorem exists_compact_alignedFibre_radius (F : Z × E → E) {K : Set Z} (hK : IsCompact K)
    {O : Set (Z × E)} (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O)
    (hKO : K ×ˢ ({0} : Set E) ⊆ O)
    (hAt : ∀ z ∈ K, fiberDerivative F (z,0) = 1) :
    ∃ (U : Set Z) (r : ℝ), IsOpen U ∧ K ⊆ U ∧ 0 < r ∧ U ×ˢ ball (0 : E) r ⊆ O ∧
      (∀ z ∈ U, InjOn (fun v : E ↦ F (z,v)) (ball 0 r)) ∧
      ∀ z ∈ U, ∀ v ∈ ball (0 : E) r,
        ‖fiberDerivative F (z,v) - 1‖ < 1/2 ∧ (fiberDerivative F (z,v)).IsInvertible := by
  let A (p : Z × E) := (fderivWithin ℝ F O p).comp (ContinuousLinearMap.inr ℝ Z E)
  have hA : ContinuousOn A O :=
    (hF.continuousOn_fderivWithin hO.uniqueDiffOn (by simp)).clm_comp continuousOn_const
  have hRead (p : Z × E) (hp : p ∈ O) : A p = fiberDerivative F p := by
    unfold A fiberDerivative
    rw [fderivWithin_of_mem_nhds (hO.mem_nhds hp)]
  let Q := O ∩ A ⁻¹' ball (1 : E →L[ℝ] E) (1/2)
  have hQ : IsOpen Q := hA.isOpen_inter_preimage hO isOpen_ball
  have hKQ : K ×ˢ ({0} : Set E) ⊆ Q := by
    rintro ⟨z,x⟩ h
    have he : x = 0 := h.2
    subst x
    refine ⟨hKO h,?_⟩
    change A (z,0) ∈ ball (1 : E →L[ℝ] E) (1/2)
    rw [hRead _ (hKO h),hAt z h.1]
    exact mem_ball_self (by norm_num)
  obtain ⟨U,W,hU,hW,hKU,h0,hUW⟩ := generalized_tube_lemma hK isCompact_singleton hQ hKQ
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds (h0 (mem_singleton (0 : E))))
  have hIn : U ×ˢ ball (0 : E) r ⊆ Q := fun _ h ↦ hUW ⟨h.1,hrW h.2⟩
  have hOn : U ×ˢ ball (0 : E) r ⊆ O := hIn.trans inter_subset_left
  have hd (z : Z) (hz : z ∈ U) (v : E) (hv : v ∈ ball 0 r) :
      ‖fiberDerivative F (z,v) - 1‖ < 1/2 := by
    have hp : (z,v) ∈ U ×ˢ ball (0 : E) r := ⟨hz,hv⟩
    rw [← hRead _ (hOn hp)]
    exact mem_ball_iff_norm.mp (hIn hp).2
  refine ⟨U,r,hU,hKU,hr,hOn,?_,?_⟩
  · intro z hz v hv w hw hEq
    change F (z,v) = F (z,w) at hEq
    let g (x : E) := F (z,x) - x
    have hg (x : E) (hx : x ∈ ball 0 r) : HasFDerivAt g (fiberDerivative F (z,x) - 1) x :=
      (hasFDerivAt_fiberDerivative F (((hF (z,x) (hOn ⟨hz,hx⟩)).contDiffAt
        (hO.mem_nhds (hOn ⟨hz,hx⟩))).differentiableAt (by simp))).sub (hasFDerivAt_id x)
    have hmv := (convex_ball (0 : E) r).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (hg x hx).differentiableAt)
      (fun x hx ↦ by rw [(hg x hx).fderiv]; exact (hd z hz x hx).le) hv hw
    have he : g w - g v = -(w-v) := by
      dsimp [g]
      rw [hEq]
      abel
    rw [he,norm_neg] at hmv
    have hzero : ‖w-v‖ = 0 := by linarith [norm_nonneg (w-v)]
    exact ((sub_eq_zero.mp (norm_eq_zero.mp hzero))).symm
  · intro z hz v hv
    have hRev := hd z hz v hv
    have hinj := injective_of_fibreDerivative_near_id (fiberDerivative F (z,v)) hRev
    exact ⟨hRev,⟨(LinearEquiv.ofInjectiveEndo (fiberDerivative F (z,v)).toLinearMap hinj).toContinuousLinearEquiv,rfl⟩⟩

end JainFirst.Floer.V4
