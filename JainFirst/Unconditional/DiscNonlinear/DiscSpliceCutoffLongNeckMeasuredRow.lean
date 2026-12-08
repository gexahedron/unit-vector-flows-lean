module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPhysicalFrozenNorm
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckNativePerturbation
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckNativeBump
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData

/-! Assemble the dual obstruction test for one true measured disc-row
derivative once the actual principal and angular defects are small.
The source and target are exactly the selected physical row's norms. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer NativeInterface.V2 NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
  {x : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M} {centre : C(Sq, M)}
  {δ R : ℝ} {side : Bool}

local notation "ε" => Real.exp (-3 * R)
local notation "μa" => faceConformalMeasure side 0 ε
local notation "N" => discNeckPhysicalWindow side 0 R

/-- A true row is excluded from any fixed inverse bound when its
actual first-order coefficient, scaled zero-order coefficient and two
angular traces satisfy the stated quantitative smallness bounds.
There is no choice of another norm in either direction of transport. -/
theorem measuredDiscRow_no_bounded_inverse_of_native_neck
    (Q : ConformalRetainedDiscSection A x lower upper centre δ side 0 ε)
    (hδ : 0 ≤ δ) (hR : 0 < R) (hHead : Real.exp (-R) < 1 / 8)
    (J₀ : E →L[ℝ] E) (hJ₀ : ∀ v, J₀ (J₀ v) = -v)
    (ℓ : E →L[ℝ] ℝ) (v : E) (hℓ : 0 < ℓ v)
    (J Z : Point → E →L[ℝ] E)
    {η B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hActual : ∀ b, ∀ᵐ z ∂μa, Q.derivative b z =
      (Q.measuredJets b z).2.1 + J z ((Q.measuredJets b z).2.2) + Z z ((Q.measuredJets b z).1))
    (hSmall : ∀ z ∈ N, ‖J z - J₀‖ ≤ η ∧ ‖Z z‖ ≤ η)
    (hTrace : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ ({0,Real.pi} : Set ℝ),
      let z := discNeckLogPolar side 0 R (s,t)
      ∀ w ∈ Q.native.chart.planes side z.1, ‖ℓ (J₀ w)‖ ≤ η * ‖w‖)
    (hNumerical :
      let C := 4 * (‖ℓ‖ + (2/Real.pi+4) + (1+‖J₀‖)*‖ℓ‖)
      let D := 2 * Real.exp δ * (1+‖J₀‖)*‖v‖
      4 * Real.pi * (C * D * (R⁻¹ + η) * B) < ℓ v * (Real.pi/6)) :
    ¬ ∃ X : Lp E 4 μa →L[ℝ] FaceConformalW1p side 0 ε δ Q.native.chart.planes,
      Q.derivative.comp X = ContinuousLinearMap.id ℝ (Lp E 4 μa) ∧ ‖X‖ ≤ B := by
  let C := 4 * (‖ℓ‖ + (2/Real.pi+4) + (1+‖J₀‖)*‖ℓ‖)
  let D := 2 * Real.exp δ * (1+‖J₀‖)*‖v‖
  let β := discNeckProbeBump
  let Cℓ := 2 * (1 + ‖J₀‖) * ‖ℓ‖
  let Lp3 := (4 * Real.pi * R) ^ ((3 : ℝ)/4)
  let f := discNeckDualPhysicalRaw side 0 ε δ R J₀ ℓ β
  let g := discNeckPrimalPhysicalRaw side 0 ε δ J₀ v
  have hε : 0 < ε := Real.exp_pos _
  have hN := discNeckPhysicalWindow_measurable side 0 hR
  have hβ := discNeckProbeBump_contDiff
  have hβNorm (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : |β s| ≤ 1 :=
    discNeckProbeBump_norm_le hs
  obtain ⟨L,G,hL,hG,hNormL,hNormG⟩ := discNeckOriginalTargetTest_exists_fields side hδ hR hHead
    J₀ ℓ v β hβ.continuous.measurable zero_le_one hβNorm
  have hNormL' : ‖L‖ ≤ Cℓ * Lp3 := by simpa only [Cℓ,Lp3,mul_one] using hNormL
  let ℒ := discNeckOriginalTargetTest μa L
  have hForceEq : ℒ G = ∫ z in N, f z (g z) ∂μa := calc
    _ = ∫ z in N, f z (Set.indicator N g z) ∂μa :=
      discNeckOriginalTargetTest_apply μa hN L G f (Set.indicator N g) hL hG
    _ = _ := setIntegral_congr_fun hN (fun z hz ↦ by rw [Set.indicator_of_mem hz])
  have hForce : (ℓ v * (Real.pi/6)) * R ≤ ‖ℒ G‖ := by
    rw [hForceEq,discNeckPhysicalPairing_original_forcing side 0 δ hε hR J₀ hJ₀ ℓ v β]
    change _ ≤ ‖R * ℓ v * (∫ q in discNeckLogRectangle, discNeckProbeBump q.1)‖
    rw [discNeckProbeBump_integral,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact le_of_eq (by ring)
  have hRes : ‖ℒ.comp Q.derivative‖ ≤ C * (R⁻¹ + η) * Lp3 := by
    apply operator_norm_le_of_original_completedTraceCore δ Q.native.chart.planes
      Q.sourceEquiv _ (by dsimp [C,Lp3]; positivity)
    rintro b₀ ⟨ξ,hξ,_,hTraceξ,hJet⟩
    let b := Q.sourceEquiv b₀
    let jet := originalDiscNeckCoreJets side 0 ε δ ξ
    let w := Q.measuredJets b
    have hRead : w =ᵐ[μa] jet :=
      originalDiscNeckCoreJets_readback_ae side 0 hε δ Q.native.chart.planes b₀ ξ hJet
    have hξC : ContDiffOn ℝ 1 ξ Floer.closedStrip := hξ.of_le (by simp)
    have hT (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (t : ℝ) (ht : t ∈ ({0,Real.pi} : Set ℝ)) :
      let z := discNeckLogPolar side 0 R (s,t)
      ‖ℓ (J₀ (ξ z))‖ ≤ η * ‖ξ z‖ := by
      let z := discNeckLogPolar side 0 R (s,t)
      have hz : z.2 = sideTime side := by
        rcases (show t = 0 ∨ t = Real.pi by simpa using ht) with rfl|rfl
        · exact (discNeckLogPolar_angular_edges side 0 R s).1
        · exact (discNeckLogPolar_angular_edges side 0 R s).2
      have hm : ξ z ∈ Q.native.chart.planes side z.1 := by
        have hk : z = (z.1,sideTime side) := Prod.ext rfl hz
        rw [congrArg ξ hk]
        cases side
        · simpa [sideTime] using (hTraceξ z.1).1
        · simpa [sideTime] using (hTraceξ z.1).2
      exact hTrace s hs t ht (ξ z) hm
    have hFrozen := discNeckOriginalTargetTest_physical_frozen_norm_le ξ hξC side 0
      hδ hR hη hHead J₀ hJ₀ ℓ β hβ discNeckProbeBump_zero discNeckProbeBump_one
      (fun _ hs ↦ discNeckProbeBump_norm_le hs)
      (fun _ hs ↦ discNeckProbeBump_deriv_norm_le hs) hT w hRead
    have hErr := discNeckOriginalTargetTest_perturbation_le μa hN L f hL w (Q.derivative b)
      J₀ J Z hη hSmall (hActual b)
    have hEq : ∫ z in N, f z ((w z).2.1 + J₀ ((w z).2.2)) ∂μa =
        ∫ z in N, f z ((jet z).2.1 + J₀ ((jet z).2.2)) ∂μa := by
      apply integral_congr_ae
      filter_upwards [hRead.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
      rw [hz]
    rw [hEq] at hErr
    let A₀ := ∫ z in N, f z ((jet z).2.1 + J₀ ((jet z).2.2)) ∂μa
    change ‖ℒ (Q.derivative b)‖ ≤ (C * (R⁻¹ + η) * Lp3) * ‖b‖
    have hE : ‖ℒ (Q.derivative b) - A₀‖ ≤ Cℓ * Lp3 * (2 * η) * ‖w‖ :=
      hErr.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hNormL' (by positivity)) (norm_nonneg _))
    have hEqw : ‖w‖ = ‖b‖ := Q.measuredJets_norm b
    have hC₁ : 4 * (‖ℓ‖/R + η * (2/Real.pi+4)) + Cℓ * (2*η) ≤ C * (R⁻¹+η) := by
      dsimp only [C,Cℓ]
      rw [div_eq_mul_inv]
      nlinarith only [mul_nonneg (norm_nonneg ℓ) hη,
        mul_nonneg (show 0 ≤ 2/Real.pi+4 by positivity) (inv_nonneg.mpr hR.le),
        mul_nonneg (show 0 ≤ (1+‖J₀‖)*‖ℓ‖ by positivity) (inv_nonneg.mpr hR.le)]
    calc
      _ ≤ ‖ℒ (Q.derivative b) - A₀‖ + ‖A₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (ℒ (Q.derivative b)-A₀) A₀
      _ ≤ (Cℓ * Lp3 * (2 * η) * ‖w‖) +
          (4 * (‖ℓ‖/R + η * (2/Real.pi+4))) * Lp3 * ‖w‖ := add_le_add hE hFrozen
      _ = (4 * (‖ℓ‖/R + η * (2/Real.pi+4)) + Cℓ * (2*η)) * Lp3 * ‖w‖ := by ring
      _ ≤ _ := by
        rw [hEqw]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC₁ (by dsimp [Lp3]; positivity)) (norm_nonneg _)
  exact discNeck_no_bounded_inverse_of_native_L4_test Q.derivative ℒ G hR
    (by dsimp [C]; positivity) (by positivity) hB
    hForce hNormG hRes hNumerical

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.measuredDiscRow_no_bounded_inverse_of_native_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.measuredDiscRow_no_bounded_inverse_of_native_neck
