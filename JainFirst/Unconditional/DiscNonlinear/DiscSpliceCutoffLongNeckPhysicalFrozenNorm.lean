module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPhysicalAngular
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPhysicalLp

/-! Absolute estimate for the frozen portion of the exact native dual
test, permitting the actual frozen-covector error on both angular traces. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => ℝ × ℝ
local notation "K" => Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem discNeckOriginalTargetTest_physical_frozen_norm_le
    (ξ : Point → E) (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip)
    (side : Bool) (node : ℝ) {δ R η : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (hη : 0 ≤ η)
    (hHead : Real.exp (-R) < 1 / 8)
    (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v) (ℓ : E →L[ℝ] ℝ)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 1 β) (hβ₀ : β 0 = 0) (hβ₁ : β 1 = 0)
    (hβVal : ∀ s ∈ Ioo (0 : ℝ) 1, ‖β s‖ ≤ 1)
    (hβDer : ∀ s ∈ Ioo (0 : ℝ) 1, ‖deriv β s‖ ≤ 1)
    (hTrace : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ ({0,Real.pi} : Set ℝ),
      let v := ξ (discNeckLogPolar side node R (s,t))
      ‖ℓ (J v)‖ ≤ η * ‖v‖)
    (x : Lp (E × E × E) 4 (faceConformalMeasure side node (Real.exp (-3 * R))))
    (hx : x =ᵐ[faceConformalMeasure side node (Real.exp (-3 * R))]
      originalDiscNeckCoreJets side node (Real.exp (-3 * R)) δ ξ) :
    let ε := Real.exp (-3 * R)
    let μ := faceConformalMeasure side node ε
    let U := discNeckPhysicalWindow side node R
    let f := discNeckDualPhysicalRaw side node ε δ R J ℓ β
    let jet := originalDiscNeckCoreJets side node ε δ ξ
    ‖∫ z in U, f z ((jet z).2.1 + J ((jet z).2.2)) ∂μ‖ ≤
      (4 * (‖ℓ‖ / R + η * (2 / Real.pi + 4))) * (4 * Real.pi * R) ^ ((3 : ℝ)/4) * ‖x‖ := by
  let ε := Real.exp (-3 * R)
  let p := discNeckLogPolar side node R
  let μ := faceConformalMeasure side node ε
  let U := discNeckPhysicalWindow side node R
  let f := discNeckDualPhysicalRaw side node ε δ R J ℓ β
  let jet := originalDiscNeckCoreJets side node ε δ ξ
  let M : Point → ℝ := fun q ↦ ‖jet (p q)‖
  let A : Point → ℝ := fun q ↦ deriv β q.1 * ℓ (ξ (p q))
  let B : ℝ → ℝ := fun s ↦ β s * (ℓ (J (ξ (p (s,Real.pi)))) - ℓ (J (ξ (p (s,0)))))
  let C : ℝ → ℝ := fun s ↦ ‖ξ (p (s,0))‖ + ‖ξ (p (s,Real.pi))‖
  have hε : 0 < ε := Real.exp_pos _
  have hu := (discNeckLogPolar_pullback_contDiffOn ξ hξ side node hR).continuousOn
  have hJc := continuousOn_originalDiscNeckCoreJets side node hε δ ξ hξ
  have hM : ContinuousOn M K :=
    (hJc.comp (contDiff_discNeckLogPolar side node R).continuous.continuousOn
      (discNeckLogPolar_mapsTo_closedStrip side node hR)).norm
  have hA : ContinuousOn A K :=
    ((hβ.continuous_deriv le_rfl).comp continuous_fst).continuousOn.mul
      (ℓ.continuous.comp_continuousOn hu)
  have hB (t : ℝ) (ht : t ∈ Icc 0 Real.pi) :
      ContinuousOn (fun s : ℝ ↦ ξ (p (s,t))) (Icc (0 : ℝ) 1) :=
    hu.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs ↦ ⟨hs,ht⟩)
  have hC : ContinuousOn C (Icc (0 : ℝ) 1) :=
    (hB 0 ⟨le_rfl,Real.pi_pos.le⟩).norm.add (hB Real.pi ⟨Real.pi_pos.le,le_rfl⟩).norm
  have hD : ContinuousOn B (Icc (0 : ℝ) 1) :=
    hβ.continuous.continuousOn.mul
      (((ℓ.comp J).continuous.comp_continuousOn (hB Real.pi ⟨Real.pi_pos.le,le_rfl⟩)).sub
        ((ℓ.comp J).continuous.comp_continuousOn (hB 0 ⟨le_rfl,Real.pi_pos.le⟩)))
  have hRect : MeasurableSet discNeckLogRectangle := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : discNeckLogRectangle ⊆ K :=
    fun _ h ↦ ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have hVal : ‖∫ q in discNeckLogRectangle, A q‖ ≤ ‖ℓ‖ * ∫ q in discNeckLogRectangle, M q := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((hA.norm.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub)
      (((continuousOn_const.mul hM).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub) hRect
    intro q hq
    change ‖deriv β q.1 * ℓ (ξ (p q))‖ ≤ ‖ℓ‖ * M q
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hβDer _ hq.1)).trans
      ((ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (norm_strip_core_value_le ξ side node ε δ hδ (p q)) (norm_nonneg ℓ)))
  have hEnd : ‖∫ s in Ioo (0 : ℝ) 1, B s‖ ≤ η * ∫ s in Ioo (0 : ℝ) 1, C s := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    apply setIntegral_mono_on
      ((hD.norm.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
      (((continuousOn_const.mul hC).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo
    intro s hs
    change ‖β s * (ℓ (J (ξ (p (s,Real.pi)))) - ℓ (J (ξ (p (s,0)))))‖ ≤ η * C s
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hβVal s hs)).trans
      ((norm_sub_le _ _).trans ?_)
    dsimp only [C]
    linarith [hTrace s hs Real.pi (by simp),hTrace s hs 0 (by simp)]
  have hEnd' := hEnd.trans (mul_le_mul_of_nonneg_left
    (discNeckOriginalCore_angularTrace_norm_le ξ hξ side node hδ hR hHead) hη)
  have hMass := discNeckLogPolar_norm_L1_le_native_L4 side node hR hHead jet hJc x hx
  have hPair := discNeckOriginalTargetTest_physical_frozen_pairing
    ξ hξ side node δ hε hR J hJ ℓ β hβ hβ₀ hβ₁
  change ‖∫ z in U, f z ((jet z).2.1 + J ((jet z).2.2)) ∂μ‖ ≤ _
  rw [hPair]
  calc
    _ ≤ ‖∫ q in discNeckLogRectangle, A q‖ + R * ‖∫ s in Ioo (0 : ℝ) 1, B s‖ := by
      simpa only [norm_neg,norm_mul,Real.norm_eq_abs,abs_of_pos hR] using
        norm_add_le (-(∫ q in discNeckLogRectangle, A q)) (R * ∫ s in Ioo (0 : ℝ) 1, B s)
    _ ≤ (‖ℓ‖ / R + η * (2 / Real.pi + 4)) * (R * ∫ q in discNeckLogRectangle, M q) := by
      have hEndF : ‖∫ s in Ioo (0 : ℝ) 1, B s‖ ≤
          η * ((2 / Real.pi + 4) * ∫ q in discNeckLogRectangle, M q) := hEnd'
      have hAlg (T : ℝ) : ‖ℓ‖ * T + R * (η * ((2 / Real.pi + 4) * T)) =
          (‖ℓ‖ / R + η * (2 / Real.pi + 4)) * (R * T) := by
        field_simp [hR.ne']
      exact (add_le_add hVal (mul_le_mul_of_nonneg_left hEndF hR.le)).trans_eq (hAlg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hMass (by positivity)).trans_eq (by ring)

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalTargetTest_physical_frozen_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalTargetTest_physical_frozen_norm_le
