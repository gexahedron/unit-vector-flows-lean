module

public import JainFirst.Unconditional.DiscResidual.Tame
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# The flow-transported Cauchy–Riemann defect of a frozen structure

For the actual Hamiltonian flow `φ_t = chordFlow A t₀ t` of a strip datum on a compact
manifold, and a tangent vector `v ∈ T_y M`, put

`flowDefect A t₀ t v = dφ_t(v) + J_t(φ_t y) (dφ_t (J_{t₀}(y) v))`.

At `t = t₀` it vanishes (`φ_{t₀} = id`, `J² = -1`). Its squared norm in the datum's own
metric, `flowDefectSq A t₀ v t`, is a smooth function on `TM × ℝ`, nonnegative and zero at
`t₀`; its second time derivative is jointly continuous (TauCeti `ContMDiffAt.fderiv_right`).
Hence on every compact set of tangent vectors it is bounded by `K (t - t₀)²`
(`exists_flowDefectSq_le`). The flow transport itself is bounded on compact sets
(`exists_flowTransportSq_le`). No chart, frame, metric comparison or symplecticity of the
flow is used.

For a disc `D` smooth on the closed unit disc, the tangent vectors
`mfderivWithin closedDisc D w a`, `w ∈ closedDisc`, `‖a‖ ≤ 1`, form a compact set
(`isCompact_discTangentImage`), which gives the homogeneous disc bounds
`exists_disc_flowDefect_bound` and `exists_disc_flowTransport_bound`.
-/

@[expose] public noncomputable section

open Bundle Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscResidual

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

/-! ### A second-order bound for a nonnegative function vanishing at a point -/

/-- If `f ≥ 0`, `f t₀ = 0` and `|f''| ≤ B` on `[0,1]`, then `f t ≤ B/2 (t - t₀)²` on `[0,1]`. -/
theorem le_of_deriv2_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {t₀ B : ℝ}
    (hnn : ∀ t, 0 ≤ f t) (h0 : f t₀ = 0) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hB : ∀ τ ∈ Icc (0 : ℝ) 1, |deriv (deriv f) τ| ≤ B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f t ≤ B / 2 * (t - t₀) ^ 2 := by
  obtain ⟨hd1, hf'⟩ := contDiff_infty_iff_deriv.1 hf
  have hd2 : Differentiable ℝ (deriv f) := (contDiff_infty_iff_deriv.1 hf').1
  have hmin : IsLocalMin f t₀ :=
    Filter.Eventually.of_forall (fun s ↦ by rw [h0]; exact hnn s)
  have hdt₀ : deriv f t₀ = 0 := hmin.deriv_eq_zero
  have hbound : ∀ τ ∈ Icc (0 : ℝ) 1, |deriv f τ| ≤ B * |τ - t₀| := by
    intro τ hτ
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (f := deriv f) (fun x _ ↦ hd2 x) (fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hB x hx) ht₀ hτ
    rw [hdt₀, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h
  set φ : ℝ → ℝ := fun τ ↦ f τ - B / 2 * (τ - t₀) ^ 2 with hφdef
  have hφ : ∀ τ, HasDerivAt φ (deriv f τ - B * (τ - t₀)) τ := by
    intro τ
    have h2 : HasDerivAt (fun τ ↦ B / 2 * (τ - t₀) ^ 2) (B * (τ - t₀)) τ := by
      have h := (((hasDerivAt_id τ).sub_const t₀).pow 2).const_mul (B / 2)
      refine h.congr_deriv ?_
      norm_num
      ring
    exact (hd1 τ).hasDerivAt.sub h2
  have hφd : Differentiable ℝ φ := fun τ ↦ (hφ τ).differentiableAt
  have hφ0 : φ t₀ = 0 := by simp [hφdef, h0]
  have key : φ t ≤ 0 := by
    rcases le_total t₀ t with hle | hle
    · have hanti : AntitoneOn φ (Icc t₀ t) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) hφd.continuous.continuousOn
          hφd.differentiableOn
        intro τ hτ
        rw [interior_Icc] at hτ
        rw [(hφ τ).deriv]
        have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.trans hτ.1.le, hτ.2.le.trans ht.2⟩
        have h1 := hbound τ hτ01
        rw [abs_of_nonneg (by linarith [hτ.1] : (0 : ℝ) ≤ τ - t₀)] at h1
        linarith [le_abs_self (deriv f τ)]
      have := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      linarith
    · have hmono : MonotoneOn φ (Icc t t₀) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc t t₀) hφd.continuous.continuousOn
          hφd.differentiableOn
        intro τ hτ
        rw [interior_Icc] at hτ
        rw [(hφ τ).deriv]
        have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hτ.1.le, hτ.2.le.trans ht₀.2⟩
        have h1 := hbound τ hτ01
        rw [abs_of_nonpos (by linarith [hτ.2] : τ - t₀ ≤ 0)] at h1
        linarith [neg_abs_le (deriv f τ)]
      have := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      linarith
  have : φ t = f t - B / 2 * (t - t₀) ^ 2 := rfl
  linarith

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} (A : StripData form)

/-- Transport of a tangent vector by the actual flow from time `t₀` to time `t`. -/
def flowTransport (t₀ t : ℝ) (v : TangentBundle I M) :
    TangentSpace I (chordFlow A t₀ t v.proj) :=
  mfderiv I I (chordFlow A t₀ t) v.proj v.2

/-- The Cauchy–Riemann defect at time `t` of the structure frozen at `t₀`, transported by the
actual flow. -/
def flowDefect (t₀ t : ℝ) (v : TangentBundle I M) :
    TangentSpace I (chordFlow A t₀ t v.proj) :=
  mfderiv I I (chordFlow A t₀ t) v.proj v.2 +
    A.complexStructure.tangentEndomorphism (t, chordFlow A t₀ t v.proj)
      (mfderiv I I (chordFlow A t₀ t) v.proj
        (A.complexStructure.tangentEndomorphism (t₀, v.proj) v.2))

/-- Its squared size in the datum's own metric at time `t`. -/
def flowDefectSq (t₀ : ℝ) (v : TangentBundle I M) (t : ℝ) : ℝ :=
  tameNormSq A t (chordFlow A t₀ t v.proj) (flowDefect A t₀ t v)

/-- The squared size of the flow transport in the datum's own metric at time `t`. -/
def flowTransportSq (t₀ : ℝ) (v : TangentBundle I M) (t : ℝ) : ℝ :=
  tameNormSq A t (chordFlow A t₀ t v.proj) (flowTransport A t₀ t v)

theorem flowDefect_smul (t₀ t : ℝ) (y : M) (c : ℝ) (ξ : TangentSpace I y) :
    flowDefect A t₀ t ⟨y, c • ξ⟩ = c • flowDefect A t₀ t ⟨y, ξ⟩ := by
  simp only [flowDefect, map_smul, smul_add]

theorem flowTransport_smul (t₀ t : ℝ) (y : M) (c : ℝ) (ξ : TangentSpace I y) :
    flowTransport A t₀ t ⟨y, c • ξ⟩ = c • flowTransport A t₀ t ⟨y, ξ⟩ := by
  simp only [flowTransport, map_smul]

theorem flowDefectSq_smul (t₀ t : ℝ) (y : M) (c : ℝ) (ξ : TangentSpace I y) :
    flowDefectSq A t₀ ⟨y, c • ξ⟩ t = c ^ 2 * flowDefectSq A t₀ ⟨y, ξ⟩ t := by
  simp only [flowDefectSq]
  rw [flowDefect_smul, tameNormSq_smul]

theorem flowTransportSq_smul (t₀ t : ℝ) (y : M) (c : ℝ) (ξ : TangentSpace I y) :
    flowTransportSq A t₀ ⟨y, c • ξ⟩ t = c ^ 2 * flowTransportSq A t₀ ⟨y, ξ⟩ t := by
  simp only [flowTransportSq]
  rw [flowTransport_smul, tameNormSq_smul]

theorem flowDefectSq_nonneg (t₀ : ℝ) (v : TangentBundle I M) (t : ℝ) :
    0 ≤ flowDefectSq A t₀ v t :=
  tameNormSq_nonneg A t _ _

theorem flowTransportSq_nonneg (t₀ : ℝ) (v : TangentBundle I M) (t : ℝ) :
    0 ≤ flowTransportSq A t₀ v t :=
  tameNormSq_nonneg A t _ _

/-- At the frozen time the defect vanishes. -/
theorem flowDefect_self (t₀ : ℝ) (v : TangentBundle I M) : flowDefect A t₀ t₀ v = 0 := by
  have hid : chordFlow A t₀ t₀ = id := funext (chordFlow_self A t₀)
  unfold flowDefect
  rw [hid, mfderiv_id]
  simp only [ContinuousLinearMap.id_apply, id_eq]
  rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply]
  exact add_neg_cancel _

theorem flowDefectSq_self (t₀ : ℝ) (v : TangentBundle I M) : flowDefectSq A t₀ v t₀ = 0 := by
  unfold flowDefectSq
  rw [flowDefect_self]
  exact tameNormSq_zero A t₀ _

section Smooth

variable (hω : form.IsNondegenerate)
include hω

theorem contMDiff_uncurry_chordFlow (t₀ : ℝ) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ (Function.uncurry (fun t y ↦ chordFlow A t₀ t y)) :=
  (chordFlow_contMDiff A hω).comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)

/-- The flow transport is a smooth map `TM × ℝ → TM`. -/
theorem contMDiff_flowTransport (t₀ : ℝ) :
    ContMDiff (I.tangent.prod 𝓘(ℝ)) I.tangent ∞
      (fun p : TangentBundle I M × ℝ ↦
        (⟨chordFlow A t₀ p.2 p.1.proj, flowTransport A t₀ p.2 p.1⟩ : TangentBundle I M)) := by
  have h := (contMDiff_uncurry_chordFlow A hω t₀).contMDiff_tangentMap_family (n := ∞) (by simp)
  exact h.comp (contMDiff_snd.prodMk contMDiff_fst)

/-- The frozen structure applied to a tangent vector, as a smooth map `TM → TM`. -/
theorem contMDiff_frozenJ (t₀ : ℝ) :
    ContMDiff I.tangent I.tangent ∞ (fun v : TangentBundle I M ↦
      (⟨v.proj, A.complexStructure.tangentEndomorphism (t₀, v.proj) v.2⟩ :
        TangentBundle I M)) :=
  contMDiff_J_apply A (τ := fun _ ↦ t₀) (b := TotalSpace.proj) (U := fun v ↦ v.2)
    contMDiff_const contMDiff_id

theorem contMDiff_flowTransport_frozenJ (t₀ : ℝ) :
    ContMDiff (I.tangent.prod 𝓘(ℝ)) I.tangent ∞
      (fun p : TangentBundle I M × ℝ ↦ (⟨chordFlow A t₀ p.2 p.1.proj,
        mfderiv I I (chordFlow A t₀ p.2) p.1.proj
          (A.complexStructure.tangentEndomorphism (t₀, p.1.proj) p.1.2)⟩ :
        TangentBundle I M)) := by
  have h := (contMDiff_uncurry_chordFlow A hω t₀).contMDiff_tangentMap_family (n := ∞) (by simp)
  exact h.comp (contMDiff_snd.prodMk ((contMDiff_frozenJ A hω t₀).comp contMDiff_fst))

/-- The squared defect is a smooth function on `TM × ℝ`. -/
theorem contMDiff_flowDefectSq (t₀ : ℝ) :
    ContMDiff (I.tangent.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (Function.uncurry (flowDefectSq A t₀)) := by
  have hτ : ContMDiff (I.tangent.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : TangentBundle I M × ℝ ↦ p.2) :=
    contMDiff_snd
  have hU := contMDiff_flowTransport A hω t₀
  have hW := contMDiff_J_apply A hτ (contMDiff_flowTransport_frozenJ A hω t₀)
  have h1 := contMDiff_tameBilin A hτ hU hU
  have h2 := contMDiff_tameBilin A hτ hU hW
  have h3 := contMDiff_tameBilin A hτ hW hW
  refine ((h1.add (h2.add h2)).add h3).congr ?_
  intro p
  simp only [Pi.add_apply]
  change flowDefectSq A t₀ p.1 p.2 = _
  unfold flowDefectSq flowDefect
  rw [tameNormSq_add]
  simp only [flowTransport, tameBilin_self]
  ring

theorem contMDiff_flowTransportSq (t₀ : ℝ) :
    ContMDiff (I.tangent.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (Function.uncurry (flowTransportSq A t₀)) :=
  contMDiff_tameNormSq A contMDiff_snd (contMDiff_flowTransport A hω t₀)

/-- Every time slice of the squared defect is smooth. -/
theorem contDiff_flowDefectSq (t₀ : ℝ) (v : TangentBundle I M) :
    ContDiff ℝ ∞ (flowDefectSq A t₀ v) := by
  have h := (contMDiff_flowDefectSq A hω t₀).comp
    ((contMDiff_const (c := v)).prodMk (contMDiff_id (I := 𝓘(ℝ))))
  exact contMDiff_iff_contDiff.1 h

/-- The second time derivative of the squared defect is jointly continuous on `TM × ℝ`. -/
theorem continuous_flowDefectSq_deriv2 (t₀ : ℝ) :
    Continuous (fun p : TangentBundle I M × ℝ ↦ deriv (deriv (flowDefectSq A t₀ p.1)) p.2) := by
  set g := flowDefectSq A t₀
  have hg := contMDiff_flowDefectSq A hω t₀
  have hev : ContMDiff 𝓘(ℝ, ℝ →L[ℝ] ℝ) 𝓘(ℝ) ∞ (fun L : ℝ →L[ℝ] ℝ ↦ L 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contMDiff
  have h1 : ContMDiff (I.tangent.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (Function.uncurry (fun v t ↦ deriv (g v) t)) := by
    have h := fun z ↦ (hg z).fderiv_right (n := ∞) (by simp)
    exact hev.comp (fun z ↦ h z)
  have h2 : ContMDiff (I.tangent.prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun p : TangentBundle I M × ℝ ↦ deriv (deriv (g p.1)) p.2) := by
    have h := fun z ↦ (h1 z).fderiv_right (n := ∞) (by simp)
    exact hev.comp (fun z ↦ h z)
  exact h2.continuous

/-- On every compact set of tangent vectors the squared defect is `O((t - t₀)²)` for times in
`[0,1]`, with one constant. -/
theorem exists_flowDefectSq_le {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    {S : Set (TangentBundle I M)} (hS : IsCompact S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      flowDefectSq A t₀ v t ≤ K * (t - t₀) ^ 2 := by
  obtain ⟨B, hB⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuous_flowDefectSq_deriv2 A hω t₀).continuousOn
  refine ⟨max B 0 / 2, by positivity, fun v hv t ht ↦ ?_⟩
  apply le_of_deriv2_bound (contDiff_flowDefectSq A hω t₀ v) (flowDefectSq_nonneg A t₀ v)
    (flowDefectSq_self A t₀ v) ht₀ _ ht
  intro τ hτ
  have h := hB (v, τ) ⟨hv, hτ⟩
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

/-- On every compact set of tangent vectors the flow transport is bounded for times in
`[0,1]`. -/
theorem exists_flowTransportSq_le (t₀ : ℝ) {S : Set (TangentBundle I M)} (hS : IsCompact S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, flowTransportSq A t₀ v t ≤ K := by
  obtain ⟨B, hB⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn
    (contMDiff_flowTransportSq A hω t₀).continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun v hv t ht ↦ ?_⟩
  have h := hB (v, t) ⟨hv, ht⟩
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (le_max_left _ _))

end Smooth

/-! ### Tangent vectors of a disc smooth on the closed unit disc -/

/-- The tangent vectors of `D` at points of the closed disc in directions of norm at most one. -/
def discTangentImage (D : ℂ → M) : Set (TangentBundle I M) :=
  (fun p : ℂ × ℂ ↦ (⟨D p.1, mfderivWithin 𝓘(ℝ, ℂ) I D closedDisc p.1 p.2⟩ :
    TangentBundle I M)) '' (closedDisc ×ˢ closedBall (0 : ℂ) 1)

theorem uniqueMDiffOn_closedDisc : UniqueMDiffOn 𝓘(ℝ, ℂ) closedDisc :=
  uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_convex (convex_closedBall 0 1)
    ((nonempty_ball.2 one_pos).mono ball_subset_interior_closedBall))

theorem isCompact_discTangentImage {D : ℂ → M} (hD : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ D closedDisc) :
    IsCompact (discTangentImage (I := I) D) := by
  have hι : Continuous (fun p : ℂ × ℂ ↦ (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous
  have hT := (hD.continuousOn_tangentMapWithin (by simp) uniqueMDiffOn_closedDisc).comp
    (hι.continuousOn (s := closedDisc ×ˢ univ)) (fun p hp ↦ hp.1)
  exact ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).image_of_continuousOn
    (hT.mono (prod_mono subset_rfl (subset_univ _)))

theorem mem_discTangentImage (D : ℂ → M) {w e : ℂ} (hw : w ∈ closedDisc) (he : ‖e‖ ≤ 1) :
    (⟨D w, mfderivWithin 𝓘(ℝ, ℂ) I D closedDisc w e⟩ : TangentBundle I M) ∈
      discTangentImage (I := I) D :=
  ⟨(w, e), ⟨hw, mem_closedBall_zero_iff.2 he⟩, rfl⟩

section DiscBounds

variable (hω : form.IsNondegenerate)
include hω

/-- The homogeneous defect bound along a disc: one constant for every point of the closed disc,
every direction and every time in `[0,1]`. -/
theorem exists_disc_flowDefect_bound {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {D : ℂ → M}
    (hD : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ D closedDisc) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ closedDisc, ∀ a : ℂ, ∀ t ∈ Icc (0 : ℝ) 1,
      flowDefectSq A t₀ ⟨D w, mfderivWithin 𝓘(ℝ, ℂ) I D closedDisc w a⟩ t ≤
        K * ‖a‖ ^ 2 * (t - t₀) ^ 2 := by
  obtain ⟨K, hK, hb⟩ := exists_flowDefectSq_le A hω ht₀ (isCompact_discTangentImage hD)
  refine ⟨K, hK, fun w hw a t ht ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · have h0 : mfderivWithin 𝓘(ℝ, ℂ) I D closedDisc w 0 = (0 : ℝ) • (0 : TangentSpace I (D w)) :=
      by rw [map_zero, zero_smul]
    rw [h0, flowDefectSq_smul]
    simp
  · have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
    have hae : a = ‖a‖ • ((‖a‖⁻¹ : ℝ) • a) := by
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have he : ‖(‖a‖⁻¹ : ℝ) • a‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn.ne']
    rw [hae, map_smul, flowDefectSq_smul]
    have h := hb _ (mem_discTangentImage D hw he) t ht
    rw [← hae]
    nlinarith [sq_nonneg ‖a‖]

/-- The homogeneous transport bound along a disc. -/
theorem exists_disc_flowTransport_bound (t₀ : ℝ) {D : ℂ → M}
    (hD : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ D closedDisc) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ closedDisc, ∀ a : ℂ, ∀ t ∈ Icc (0 : ℝ) 1,
      flowTransportSq A t₀ ⟨D w, mfderivWithin 𝓘(ℝ, ℂ) I D closedDisc w a⟩ t ≤ K * ‖a‖ ^ 2 := by
  obtain ⟨K, hK, hb⟩ := exists_flowTransportSq_le A hω t₀ (isCompact_discTangentImage hD)
  refine ⟨K, hK, fun w hw a t ht ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · have h0 : mfderivWithin 𝓘(ℝ, ℂ) I D closedDisc w 0 = (0 : ℝ) • (0 : TangentSpace I (D w)) :=
      by rw [map_zero, zero_smul]
    rw [h0, flowTransportSq_smul]
    simp
  · have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
    have hae : a = ‖a‖ • ((‖a‖⁻¹ : ℝ) • a) := by
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have he : ‖(‖a‖⁻¹ : ℝ) • a‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn.ne']
    rw [hae, map_smul, flowTransportSq_smul]
    have h := hb _ (mem_discTangentImage D hw he) t ht
    rw [← hae]
    nlinarith [sq_nonneg ‖a‖]

end DiscBounds

end JainFirst.Unconditional.DiscResidual
