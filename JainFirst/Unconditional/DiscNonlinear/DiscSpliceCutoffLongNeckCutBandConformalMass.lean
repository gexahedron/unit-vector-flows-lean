module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPhysicalPolar

/-! The canonical cutoff uses a regularized radius; its transition includes
a thin inner collar not in the old physical log-polar window. Keep the
original conformal measure and the original positive scale throughout. -/

@[expose] public noncomputable section

open Complex MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => ℝ × ℝ

private theorem cutBand_mem_physicalWindow
    (upper : Bool) (node : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) {p : Point}
    (hp : p ∈ Floer.openStrip)
    (hInner : Real.exp (-2 * ℓ) < ‖sideCoordinate upper node p‖)
    (hOuter : ‖sideCoordinate upper node p‖ < Real.exp (-ℓ)) :
    p ∈ discNeckPhysicalWindow upper node ℓ := by
  let ζ := sideCoordinate upper node p
  let r := ‖ζ‖
  let q : Point := (Real.log r / ℓ + 2,ζ.arg)
  have hr : 0 < r := (Real.exp_pos _).trans hInner
  have hIm : 0 < ζ.im := sideCoordinate_im_pos upper node hp
  have hang0 : 0 < ζ.arg := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hIm.le) ?_
    intro h
    exact hIm.ne' (Complex.arg_eq_zero_iff.mp h.symm).2
  have hangπ : ζ.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hIm.ne')
  have hlo : -2 * ℓ < Real.log r := by
    have hh := (Real.log_lt_log_iff (Real.exp_pos (-2 * ℓ)) hr).2 hInner
    rw [Real.log_exp] at hh
    exact hh
  have hhi : Real.log r < -ℓ := by
    have hh := (Real.log_lt_log_iff hr (Real.exp_pos (-ℓ))).2 hOuter
    rw [Real.log_exp] at hh
    exact hh
  have hq0 : 0 < Real.log r / ℓ + 2 := by
    have hh : -2 < Real.log r / ℓ := (lt_div_iff₀ hℓ).2 hlo
    linarith
  have hq1 : Real.log r / ℓ + 2 < 1 := by
    have hh : Real.log r / ℓ < -1 := (div_lt_iff₀ hℓ).2 (by linarith)
    linarith
  have hq : q ∈ discNeckLogRectangle := ⟨⟨hq0,hq1⟩,⟨hang0,hangπ⟩⟩
  have hrad : discNeckLogRadius ℓ q.1 = r := by
    change Real.exp (ℓ * (Real.log r / ℓ + 2 - 2)) = r
    rw [add_sub_cancel_right,mul_comm ℓ,div_mul_cancel₀ _ hℓ.ne',Real.exp_log hr]
  have hInput : discNeckLogPolarInput ℓ q = Complex.polarCoord ζ := by
    rw [Complex.polarCoord_apply]
    change (discNeckLogRadius ℓ q.1,ζ.arg) = (r,ζ.arg)
    rw [hrad]
  have hSource : ζ ∈ Complex.polarCoord.source := by
    rw [Complex.polarCoord_source]
    exact Complex.mem_slitPlane_iff.mpr (Or.inr hIm.ne')
  have hSide : sideCoordinate upper node (discNeckLogPolar upper node ℓ q) =
      sideCoordinate upper node p := by
    rw [discNeckLogPolar_sideCoordinate,hInput]
    exact Complex.polarCoord.left_inv hSource
  refine ⟨q,hq,?_⟩
  have hre := congrArg Complex.re hSide
  have him := congrArg Complex.im hSide
  simp only [sideCoordinate_re] at hre
  simp only [sideCoordinate_im] at him
  cases upper
  · change (discNeckLogPolar false node ℓ q).1 - node = p.1 - node at hre
    change (discNeckLogPolar false node ℓ q).2 = p.2 at him
    exact Prod.ext (by linarith) him
  · change -((discNeckLogPolar true node ℓ q).1 - node) = -(p.1 - node) at hre
    change 1 - (discNeckLogPolar true node ℓ q).2 = 1 - p.2 at him
    exact Prod.ext (by linarith) (by linarith)

/-- The literal smooth cutoff transition has at most linear mass in the
original conformal measure. Its portion below the physical log window is
bounded separately, with the actual regularized density and no new scale. -/
theorem canonicalLongNeckCutBand_conformal_mass_le
    (upper : Bool) (node ℓ : ℝ) (hlen : Real.log 32 ≤ ℓ) :
    let ε := Real.exp (-3 * ℓ)
    let T : Set Point := Floer.openStrip ∩ {p |
      Real.exp (-2 * ℓ) ≤ radialRadius ε (sideCoordinate upper node p) ∧
        radialRadius ε (sideCoordinate upper node p) ≤ Real.exp (-ℓ)}
    faceConformalMeasure upper node ε T ≤ ENNReal.ofReal (4 * Real.pi * ℓ + 16) := by
  let ε := Real.exp (-3 * ℓ)
  let μ := faceConformalMeasure upper node ε
  let ζ := sideCoordinate upper node
  let r (p : Point) := ‖ζ p‖
  let ρ (p : Point) := radialRadius ε (ζ p)
  let b := Real.exp (-2 * ℓ)
  let h := Real.exp (-ℓ)
  let T : Set Point := Floer.openStrip ∩ {p | b ≤ ρ p ∧ ρ p ≤ h}
  let C : Set Point := T ∩ {p | r p ≤ b}
  let Z : Set Point := Icc (node-b) (node+b) ×ˢ Icc (sideTime upper-b) (sideTime upper+b)
  let N := discNeckPhysicalWindow upper node ℓ
  change μ T ≤ ENNReal.ofReal (4 * Real.pi * ℓ + 16)
  have hε : 0 < ε := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hℓ : 0 < ℓ := (Real.log_pos (by norm_num : (1 : ℝ) < 32)).trans_le hlen
  have hSmall : h ≤ 1 / 32 := calc
    _ ≤ Real.exp (-Real.log 32) := Real.exp_le_exp.mpr (neg_le_neg hlen)
    _ = _ := by
      rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 32),one_div]
  have hHead : Real.exp (-ℓ) < 1 / 8 := hSmall.trans_lt (by norm_num)
  have hLong : ∀ p : Point, r p < ρ p := by
    intro p
    have hPos := radialRadius_pos hε (ζ p)
    apply (sq_lt_sq₀ (norm_nonneg (ζ p)) hPos.le).1
    change ‖ζ p‖ ^ 2 < radialRadius ε (ζ p) ^ 2
    rw [radialRadius_sq]
    linarith only [sq_pos_of_pos hε]
  have hζ : Continuous ζ := (sideCoordinate_contDiff upper node).continuous
  have hρ : Continuous ρ := (contDiff_radialRadius hε).continuous.comp hζ
  have hr : Continuous r := hζ.norm
  have hStrip : MeasurableSet Floer.openStrip :=
    (isOpen_Ioo.preimage continuous_snd : IsOpen Floer.openStrip).measurableSet
  have hT : MeasurableSet T :=
    hStrip.inter ((isClosed_le continuous_const hρ).inter
      (isClosed_le hρ continuous_const)).measurableSet
  have hC : MeasurableSet C := hT.inter (isClosed_le hr continuous_const).measurableSet
  have hCStrip : C ⊆ Floer.openStrip := fun _ hp ↦ hp.1.1
  have hCover : T ⊆ N ∪ C := by
    intro p hp
    by_cases hInner : r p ≤ b
    · exact Or.inr ⟨hp,hInner⟩
    · exact Or.inl (cutBand_mem_physicalWindow upper node hℓ hp.1
        (lt_of_not_ge hInner) ((hLong p).trans_le hp.2.2))
  have hCN : ∀ p ∈ C, conformalDensity ε (ζ p) ≤ (b / 2)⁻¹ ^ 2 := by
    intro p hp
    have hhi : ρ p ≤ 1 := hp.1.2.2.trans (hSmall.trans (by norm_num))
    have hcore : ‖ζ p‖ ≤ 1 / 8 := (hLong p).le.trans (hp.1.2.2.trans hHead.le)
    have hden : 0 < 1 + ρ p := by linarith [radialRadius_pos hε (ζ p)]
    have hLow : b / 2 ≤ scaleFactor ε (ζ p) := by
      rw [scaleFactor_core hε hcore]
      change b / 2 ≤ ρ p / (1 + ρ p)
      apply (le_div_iff₀ hden).2
      calc
        _ ≤ (b / 2) * 2 := mul_le_mul_of_nonneg_left (by linarith) (half_pos hb).le
        _ = b := by ring
        _ ≤ ρ p := hp.1.2.1
    change (scaleFactor ε (ζ p))⁻¹ ^ 2 ≤ (b / 2)⁻¹ ^ 2
    exact (sq_le_sq₀ (inv_nonneg.mpr (scaleFactor_pos hε (ζ p)).le)
      (inv_nonneg.mpr (half_pos hb).le)).2 (inv_anti₀ (half_pos hb) hLow)
  have hCZ : C ⊆ Z := by
    intro p hp
    have hs := abs_le.mp ((abs_longitudinal_le_norm_sideCoordinate upper node p).trans hp.2)
    have ht := abs_le.mp ((abs_sub_sideTime_le_norm upper node
      (openStrip_subset_closedStrip hp.1.1)).trans hp.2)
    exact ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,
      ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  have hZVol : (volume : Measure Point) Z = ENNReal.ofReal ((2 * b) ^ 2) := by
    change (volume : Measure Point)
      (Icc (node-b) (node+b) ×ˢ Icc (sideTime upper-b) (sideTime upper+b)) =
        ENNReal.ofReal ((2 * b) ^ 2)
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
    rw [show node+b-(node-b) = 2*b by ring,
      show sideTime upper+b-(sideTime upper-b) = 2*b by ring,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*b),pow_two]
  have hCMass : μ C ≤ ENNReal.ofReal 16 := by
    let ν := (volume : Measure Point).restrict Floer.openStrip
    let k := (b / 2)⁻¹ ^ (2 : ℕ)
    change faceConformalMeasure upper node ε C ≤ ENNReal.ofReal 16
    rw [faceConformalMeasure_exact upper node hε,withDensity_apply _ hC]
    change (∫⁻ p in C, ENNReal.ofReal (conformalDensity ε (ζ p)) ∂ν) ≤ ENNReal.ofReal 16
    calc
      _ ≤ ∫⁻ _ in C, ENNReal.ofReal k ∂ν :=
        setLIntegral_mono' hC (fun p hp ↦ ENNReal.ofReal_le_ofReal (hCN p hp))
      _ = ENNReal.ofReal k * (volume : Measure Point) C := by
        rw [lintegral_const,Measure.restrict_apply_univ]
        change ENNReal.ofReal k * ((volume : Measure Point).restrict Floer.openStrip) C =
          ENNReal.ofReal k * (volume : Measure Point) C
        rw [Measure.restrict_apply hC,inter_eq_left.mpr hCStrip]
      _ ≤ ENNReal.ofReal k * ENNReal.ofReal ((2*b)^2) := by
        rw [← hZVol]
        exact mul_le_mul_right (measure_mono hCZ) _
      _ = ENNReal.ofReal 16 := by
        have hprod : (b/2)⁻¹ * (2*b) = 4 := calc
          _ = (2/b*b)*2 := by rw [inv_div]; ring
          _ = _ := by rw [div_mul_cancel₀ _ hb.ne']; norm_num
        change ENNReal.ofReal ((b/2)⁻¹ ^ 2) * ENNReal.ofReal ((2*b)^2) = _
        rw [← ENNReal.ofReal_mul (sq_nonneg ((b/2)⁻¹)),← mul_pow,hprod,
          show (4 : ℝ)^2 = 16 by norm_num]
  have hNFin : μ N < ⊤ := discNeckPhysicalWindow_conformal_finite upper node hε ℓ
  have hNMass : μ N ≤ ENNReal.ofReal (4 * Real.pi * ℓ) := by
    have hh := discNeckPhysicalWindow_conformal_mass_le upper node hℓ hHead
    change (μ N).toReal ≤ 4 * Real.pi * ℓ at hh
    simpa only [ENNReal.ofReal_toReal hNFin.ne] using ENNReal.ofReal_le_ofReal hh
  calc
    μ T ≤ μ (N ∪ C) := measure_mono hCover
    _ ≤ μ N + μ C := measure_union_le N C
    _ ≤ ENNReal.ofReal (4 * Real.pi * ℓ) + ENNReal.ofReal 16 := add_le_add hNMass hCMass
    _ = _ := (ENNReal.ofReal_add (by positivity) (by norm_num)).symm

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.canonicalLongNeckCutBand_conformal_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.canonicalLongNeckCutBand_conformal_mass_le
