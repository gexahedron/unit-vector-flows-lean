module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedFrameOrdinaryDiscArmCore
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedCayley
import all JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedCayley

/-! The exact original held-scale derivative pullback on an auxiliary
support lying in the literal Cayley plateau. This estimate uses the
chosen old automorphism rather than renormalizing it. It does not
handle the insertion-cutoff transition or identify the splice cutoff. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight
open JainFirst.Unconditional.DiscResidual
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "Point" => ℝ × ℝ

private theorem oldDiscArm_plateau_uniqueDiffOn_closedDisc :
    UniqueDiffOn ℝ (Floer.closedDisc : Set ℂ) :=
  uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [Floer.closedDisc,interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
    exact nonempty_ball.2 zero_lt_one)

private theorem oldDiscArm_rot_mapsTo_open {m : ℂ} (hm : ‖m‖ = 1) :
    MapsTo (fun z : ℂ ↦ m * z) Floer.openDisc Floer.openDisc := by
  intro z hz
  rw [Floer.openDisc,mem_ball_zero_iff] at hz ⊢
  rwa [norm_mul,hm,one_mul]

private theorem oldDiscArm_rot_mapsTo_closed {m : ℂ} (hm : ‖m‖ = 1) :
    MapsTo (fun z : ℂ ↦ m * z) Floer.closedDisc Floer.closedDisc := by
  intro z hz
  rw [Floer.closedDisc,mem_closedBall_zero_iff] at hz ⊢
  rwa [norm_mul,hm,one_mul]

private theorem oldDiscArm_reparam_pullback (f : DiscAutomorphism) {m : ℂ} (hm : ‖m‖ = 1) :
    let r := fun z : ℂ ↦ f.invFun (m * z)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℂ → ℝ≥0∞,
      (∫⁻ z in Floer.openDisc, g (r z)) ≤
        ENNReal.ofReal C * ∫⁻ z in Floer.openDisc, g z := by
  let r := fun z : ℂ ↦ f.invFun (m * z)
  let v := fun z : ℂ ↦ m⁻¹ * f.toFun z
  have hm0 : m ≠ 0 := by
    intro h
    simp [h] at hm
  have hmInv : ‖m⁻¹‖ = 1 := by rw [norm_inv,hm,inv_one]
  have hVo : MapsTo v Floer.openDisc Floer.openDisc :=
    (oldDiscArm_rot_mapsTo_open hmInv).comp f.interior
  have hRo : MapsTo r Floer.openDisc Floer.openDisc :=
    f.interior_inv.comp (oldDiscArm_rot_mapsTo_open hm)
  have hVsm : ContDiffOn ℝ ∞ v Floer.closedDisc :=
    contDiffOn_const.mul f.contDiffOn_closedDisc
  have hRV (z : ℂ) (hz : z ∈ Floer.openDisc) : r (v z) = z := by
    change f.invFun (m * (m⁻¹ * f.toFun z)) = z
    rw [← mul_assoc,mul_inv_cancel₀ hm0,one_mul]
    exact f.inverse.1 (ball_subset_closedBall hz)
  have hVR (z : ℂ) (hz : z ∈ Floer.openDisc) : v (r z) = z := by
    change m⁻¹ * f.toFun (f.invFun (m * z)) = z
    rw [f.inverse.2 (ball_subset_closedBall (oldDiscArm_rot_mapsTo_open hm hz)),
      ← mul_assoc,inv_mul_cancel₀ hm0,one_mul]
  have hInj : InjOn v Floer.openDisc := fun x hx y hy h ↦
    (hRV x hx).symm.trans ((congrArg r h).trans (hRV y hy))
  have hIm : v '' Floer.openDisc = Floer.openDisc :=
    le_antisymm (hVo.image_subset) (fun z hz ↦ ⟨r z,hRo hz,hVR z hz⟩)
  let Dv (z : ℂ) := fderivWithin ℝ v Floer.closedDisc z
  have hCont : ContinuousOn (fun z ↦ (Dv z).det) Floer.closedDisc :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hVsm.continuousOn_fderivWithin oldDiscArm_plateau_uniqueDiffOn_closedDisc (by simp))
  have hK : IsCompact (Floer.closedDisc : Set ℂ) := isCompact_closedBall _ _
  obtain ⟨J,hJ⟩ := hK.exists_bound_of_continuousOn hCont
  let C := max J 0
  have hC : 0 ≤ C := le_max_right _ _
  have hBound (z : ℂ) (hz : z ∈ Floer.openDisc) : |(Dv z).det| ≤ C := by
    simpa only [Real.norm_eq_abs] using
      (hJ z (ball_subset_closedBall hz)).trans (le_max_left J 0)
  have hDiff (z : ℂ) (hz : z ∈ Floer.openDisc) :
      HasFDerivWithinAt v (Dv z) Floer.openDisc z :=
    ((hVsm.differentiableOn (by simp) z (ball_subset_closedBall hz)).hasFDerivWithinAt).mono
      ball_subset_closedBall
  refine ⟨C,hC,?_⟩
  intro g
  have hD : MeasurableSet (Floer.openDisc : Set ℂ) := isOpen_ball.measurableSet
  calc
    (∫⁻ z in Floer.openDisc, g (r z)) = ∫⁻ z in v '' Floer.openDisc, g (r z) := by rw [hIm]
    _ = ∫⁻ z in Floer.openDisc, ENNReal.ofReal |(Dv z).det| * g (r (v z)) :=
      lintegral_image_eq_lintegral_abs_det_fderiv_mul
        (μ := (volume : Measure ℂ)) hD hDiff hInj (fun z ↦ g (r z))
    _ ≤ ∫⁻ z in Floer.openDisc, ENNReal.ofReal C * g z := by
      apply setLIntegral_mono' hD
      intro z hz
      rw [hRV z hz]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hBound z hz)) _
    _ = ENNReal.ofReal C * ∫⁻ z in Floer.openDisc, g z :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}

/-- The possible singularity of the old derivative pullback is kept out
of the literal cutoff transition. On this auxiliary support, both actual
Cartesian strip directions have the asserted fourth-power integral
bound in the original flat raw strip measure. No statement is made
about a cutoff with support in the transition. -/
theorem exists_ordinaryMarkedDiscArm_plateau_pullback_fourth
    (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s) (f : DiscAutomorphism)
    (node ε : ℝ) (hε : 0 < ε)
    (κ : Point → ℝ) (hκ : Continuous κ) (hκc : HasCompactSupport κ)
    (hκCore : Function.support κ ⊆ {z | ‖sideCoordinate c.2.1 node z‖ < 1 / 8}) :
    let q := ordinaryMarkedDiscArmSource s c f node ε
    let U := Floer.openStrip ∩ Function.support κ
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (dir : Point), dir = (1,0) ∨ dir = (0,1) →
      ∀ g : ℂ → ℝ≥0∞,
        (∫⁻ p in U, ENNReal.ofReal
          ((‖κ p‖ * ‖fderivWithin ℝ q Floer.closedStrip p dir‖) ^ 4) * g (q p)) ≤
            ENNReal.ofReal C * ∫⁻ y in Floer.openDisc, g y := by
  let side := c.2.1
  let d := discCoordinate side node ε
  let m : ℂ := (fibreDisc c.2.2).mark
  let r := fun z : ℂ ↦ f.invFun (m * z)
  let q := ordinaryMarkedDiscArmSource s c f node ε
  let U := Floer.openStrip ∩ Function.support κ
  let dil (p : Point) := ‖fderiv ℝ d p (1,0)‖
  let L := 2 / ε
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hm : ‖m‖ = 1 := by
    simpa only [discBoundary,mem_sphere_zero_iff_norm] using (fibreDisc c.2.2).mark.property
  obtain ⟨C₁,hC₁,hPull⟩ := oldDiscArm_reparam_pullback f hm
  have hRot : MapsTo (fun z : ℂ ↦ m * z) Floer.closedDisc Floer.closedDisc :=
    oldDiscArm_rot_mapsTo_closed hm
  have hr : ContDiffOn ℝ ∞ r Floer.closedDisc :=
    f.symm.contDiffOn_closedDisc.comp (contDiffOn_const.mul contDiffOn_id) hRot
  have hK : IsCompact (Floer.closedDisc : Set ℂ) := isCompact_closedBall _ _
  obtain ⟨M₀,hM₀⟩ := hK.exists_bound_of_continuousOn
    (hr.continuousOn_fderivWithin oldDiscArm_plateau_uniqueDiffOn_closedDisc (by simp))
  obtain ⟨K₀,hK₀⟩ := hκ.bounded_above_of_compact_support hκc
  let M := max M₀ 0
  let K := max K₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hKp : 0 ≤ K := le_max_right _ _
  let B := (K * M) ^ 4 * L ^ 2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hU : MeasurableSet U := by
    have ho : IsOpen (Function.support κ) :=
      isClosed_singleton.isOpen_compl.preimage hκ
    exact (isOpen_Ioo.preimage continuous_snd).measurableSet.inter ho.measurableSet
  have hStrip : U ⊆ Floer.closedStrip := fun _ hp ↦ openStrip_subset_closedStrip hp.1
  have hCore (p : Point) (hp : p ∈ U) : ‖sideCoordinate side node p‖ < 1 / 8 :=
    hκCore hp.2
  have hImage : d '' U ⊆ Floer.openDisc := by
    rintro _ ⟨p,hp,rfl⟩
    exact mem_ball_zero_iff.mpr (norm_discCoordinate_lt_one side node hε hp.1
      ((hCore p hp).trans (by norm_num)))
  have hDmaps : MapsTo d Floer.closedStrip Floer.closedDisc := fun p hp ↦
    mem_closedBall_zero_iff.mpr (discCoordinate_norm_le_one side node hε hp)
  have hDil (p : Point) (hp : p ∈ U) : dil p ≤ L := by
    let ζ := sideCoordinate side node p
    have him : 0 ≤ ζ.im := sideCoordinate_mem_halfPlane side node (hStrip hp)
    have hden : ε ^ 2 ≤ ζ.re ^ 2 + (ζ.im + ε) ^ 2 := by
      nlinarith [sq_nonneg ζ.re,sq_nonneg ζ.im,mul_nonneg him hε.le]
    change ‖fderiv ℝ d p (1,0)‖ ≤ 2 / ε
    rw [norm_fderiv_discCoordinate_core side node hε (hStrip hp) (hCore p hp)]
    calc
      _ ≤ 2 * ε / ε ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 2 / ε := by field_simp
  refine ⟨B * C₁,mul_nonneg hB hC₁,?_⟩
  intro dir hDir g
  let g' : ℂ → ℝ≥0∞ := fun z ↦ g (r z)
  have hDirD (p : Point) (hp : p ∈ U) : ‖fderiv ℝ d p dir‖ ≤ dil p := by
    rcases hDir with rfl | rfl
    · exact le_rfl
    · change ‖fderiv ℝ d p (0,1)‖ ≤ ‖fderiv ℝ d p (1,0)‖
      rw [fderiv_discCoordinate_core_cauchyRiemann side node hε (hStrip hp) (hCore p hp),
        norm_mul,Complex.norm_I,one_mul]
  have hQ (p : Point) (hp : p ∈ U) : ‖fderivWithin ℝ q Floer.closedStrip p dir‖ ≤ M * dil p := by
    have hd := (differentiableAt_discCoordinate side node hε (hStrip hp)).hasFDerivAt
    have hrd := (hr.differentiableOn (by simp) (d p) (hDmaps (hStrip hp))).hasFDerivWithinAt
    have hc := (hrd.comp p hd.hasFDerivWithinAt hDmaps).fderivWithin
      (uniqueDiffOn_closedStrip p (hStrip hp))
    change ‖fderivWithin ℝ (r ∘ d) Floer.closedStrip p dir‖ ≤ M * dil p
    rw [hc,ContinuousLinearMap.comp_apply]
    exact ((fderivWithin ℝ r Floer.closedDisc (d p)).le_opNorm _).trans
      (mul_le_mul ((hM₀ _ (hDmaps (hStrip hp))).trans (le_max_left _ _)) (hDirD p hp)
        (norm_nonneg _) hM)
  have hWeight (p : Point) (hp : p ∈ U) :
      (‖κ p‖ * ‖fderivWithin ℝ q Floer.closedStrip p dir‖) ^ 4 ≤ B * dil p ^ 2 := by
    have hk : ‖κ p‖ ≤ K := (hK₀ p).trans (le_max_left _ _)
    calc
      _ ≤ (K * (M * dil p)) ^ 4 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul hk (hQ p hp) (norm_nonneg _) hKp) _
      _ = (K * M) ^ 4 * (dil p ^ 2 * dil p ^ 2) := by ring
      _ ≤ (K * M) ^ 4 * (L ^ 2 * dil p ^ 2) := by
        gcongr
        exact hDil p hp
      _ = B * dil p ^ 2 := by dsimp only [B]; ring
  change (∫⁻ p in U, ENNReal.ofReal
        ((‖κ p‖ * ‖fderivWithin ℝ q Floer.closedStrip p dir‖) ^ 4) * g (q p)) ≤ _
  calc
    _ ≤ ∫⁻ p in U, ENNReal.ofReal B * (ENNReal.ofReal (dil p ^ 2) * g' (d p)) := by
      apply setLIntegral_mono' hU
      intro p hp
      change ENNReal.ofReal ((‖κ p‖ * ‖fderivWithin ℝ q Floer.closedStrip p dir‖) ^ 4) *
          g' (d p) ≤ _
      rw [← mul_assoc,← ENNReal.ofReal_mul hB]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hWeight p hp)) _
    _ = ENNReal.ofReal B * (∫⁻ y in d '' U, g' y) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        markedPuncture_disc_conformal_pullback side node hε hU hStrip hCore g']
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal C₁ * ∫⁻ y in Floer.openDisc, g y) := by
      have hImageBound : (∫⁻ y in d '' U, g' y) ≤
          ENNReal.ofReal C₁ * ∫⁻ y in Floer.openDisc, g y :=
        (lintegral_mono_set hImage).trans (hPull g)
      exact mul_le_mul_right hImageBound _
    _ = ENNReal.ofReal (B * C₁) * ∫⁻ y in Floer.openDisc, g y := by
      rw [ENNReal.ofReal_mul hB,mul_assoc]

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArm_plateau_pullback_fourth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArm_plateau_pullback_fourth
