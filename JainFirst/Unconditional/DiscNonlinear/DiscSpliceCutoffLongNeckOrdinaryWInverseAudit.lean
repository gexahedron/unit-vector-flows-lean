module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryWSeed
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryWTrace
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMeasuredRow
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryMeasuredDerivative

/-! Audit the *already chosen* W on any actual ordinary disk face with
nonempty dart set. This concerns that one measured norm; it is not an
obstruction to a different, consistently used gluing choice or to the
paper's geometric gluing assertion. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Point" => ℝ × ℝ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)

local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL s
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "side" => c.2.1
local notation "b" => c.2.2

/-- For each proposed uniform bound, all sufficiently long actual
middle annuli obstruct that bound in the unsubtracted norm of this
one fixed W row. The selected stage, face, family, weight and frame
are not changed, and the result does not assert non-surjectivity. -/
theorem ordinaryW_no_uniform_measured_disc_rightInverse_on_existing_face
    (hw : StageWeight G φ P δ) (hDomains : W.PhysicalDomains) [Nonempty (Dart E)]
    (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ R : ℝ in atTop,
      let ε := Real.exp (-3 * R)
      ∀ hε : 0 < ε,
        let Q := W.ordinaryMeasured s c 0 ε hε
        let X := FaceConformalW1p side 0 ε δ Q.native.chart.planes
        let Y := Lp Fibre 4 (faceConformalMeasure side 0 ε)
        ¬ ∃ Xinv : Y →L[ℝ] X,
          Q.derivative.comp Xinv = ContinuousLinearMap.id ℝ Y ∧ ‖Xinv‖ ≤ B := by
  let J₀ := ordinaryW_frozen_middle_principal s c
  obtain ⟨hJ₀,v,ℓ,hℓ,hKill⟩ := exists_ordinaryW_frozen_nonzero_covector W s c hw
  let C := 4 * (‖ℓ‖ + (2/Real.pi+4) + (1+‖J₀‖)*‖ℓ‖)
  let D := 2 * Real.exp δ * (1+‖J₀‖)*‖v‖
  let κ := 4 * Real.pi * (C * D * B)
  let e := ℓ v * (Real.pi/6)
  let η := e / (2 * (κ+1))
  have he : 0 < e := by dsimp [e]; positivity
  have hk : 0 ≤ κ := by dsimp [κ,C,D]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hSymbols := ordinaryW_middleAnnulus_actual_symbols_freeze W s c hw hDomains hη
  have hTrace := ordinaryW_middleAnnulus_frozen_covector_trace_defect W s c hw hDomains ℓ hKill hη
  have hR : ∀ᶠ R : ℝ in atTop, 0 < R :=
    (eventually_ge_atTop (1 : ℝ)).mono fun _ h ↦ zero_lt_one.trans_le h
  have hHead : ∀ᶠ R : ℝ in atTop, Real.exp (-R) < 1/8 :=
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/8))
  have hInv : ∀ᶠ R : ℝ in atTop, R⁻¹ ≤ η :=
    (eventually_ge_atTop η⁻¹).mono fun R h ↦ by
      have hRp : 0 < R := (inv_pos.mpr hη).trans_le h
      exact (inv_le_comm₀ hRp hη).2 h
  filter_upwards [hSymbols,hTrace,hR,hHead,hInv] with R hSym hTr hRp hHd hIv
  dsimp only
  intro hε
  let ε := Real.exp (-3 * R)
  let Q := W.ordinaryMeasured s c 0 ε hε
  let m := ordinaryDiscFaceCore b 0 hε
  let T := ((W.ordinary s).frames c).transport 0 ε hε
  let j := mixedStageCompatibleCoreSpatialJetAt G Aₓ m T
  let J : Point → Fibre →L[ℝ] Fibre := fun z ↦
    mixedStageCompatibleCoreSpatialPrincipal G φ Aₓ m (P.data s).complexStructure (j z,0)
  let Z : Point → Fibre →L[ℝ] Fibre := fun z ↦
    faceSourceFactor side 0 ε z • fderiv ℝ (fun v : Fibre ↦
      mixedStageCompatibleCoreSpatialZerothResidual G φ Aₓ m (P.data s).complexStructure
        (j z,v)) 0
  let p := discNeckLogPolar side 0 R
  have hAnn (q : Point) (hq : q.1 ∈ Icc (0 : ℝ) 1) :
      Real.exp (-2 * R) ≤ ‖sideCoordinate side 0 (p q)‖ ∧
      ‖sideCoordinate side 0 (p q)‖ ≤ Real.exp (-R) := by
    change _ ≤ ‖sideCoordinate side 0 (discNeckLogPolar side 0 R q)‖ ∧ _
    rw [discNeckLogPolar_sideCoordinate_norm]
    exact discNeckLogRadius_window hRp hq
  have hSmall : ∀ z ∈ discNeckPhysicalWindow side 0 R, ‖J z - J₀‖ ≤ η ∧ ‖Z z‖ ≤ η := by
    rintro _ ⟨q,hq,rfl⟩
    have hp := discNeckLogPolar_mapsTo_closedStrip side 0 hRp
      (show q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi from
        ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩)
    obtain ⟨hi,ho⟩ := hAnn q (Ioo_subset_Icc_self hq.1)
    obtain ⟨h1,h2⟩ := hSym (p q) hp hi ho hε
    exact ⟨h1.le,h2.le⟩
  have hAngular (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) (t : ℝ) (ht : t ∈ ({0,Real.pi} : Set ℝ)) :
      ∀ w ∈ Q.native.chart.planes side (p (a,t)).1, ‖ℓ (J₀ w)‖ ≤ η * ‖w‖ := by
    have htime : (p (a,t)).2 = sideTime side := by
      rcases (show t = 0 ∨ t = Real.pi by simpa using ht) with rfl|rfl
      · exact (discNeckLogPolar_angular_edges side 0 R a).1
      · exact (discNeckLogPolar_angular_edges side 0 R a).2
    have hp : (p (a,t)).1 = (p (a,t)).1 := rfl
    have hEq : ((p (a,t)).1,sideTime side) = p (a,t) := Prod.ext hp htime.symm
    obtain ⟨hi,ho⟩ := hAnn (a,t) (Ioo_subset_Icc_self ha)
    rw [← hEq] at hi ho
    exact hTr (p (a,t)).1 hi ho hε
  have hNum : 4 * Real.pi * (C * D * (R⁻¹ + η) * B) < e := by
    have hG : κ * (R⁻¹+η) ≤ 2*κ*η := by
      nlinarith only [mul_le_mul_of_nonneg_left hIv hk]
    have hStrict : 2*κ*η < e := by
      dsimp only [η]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (show 0 < 2*(κ+1) by positivity)).2
      nlinarith only [he]
    calc
      _ = κ * (R⁻¹+η) := by dsimp [κ]; ring
      _ ≤ 2*κ*η := hG
      _ < _ := hStrict
  exact measuredDiscRow_no_bounded_inverse_of_native_neck Q hw.1.le hRp hHd
    J₀ hJ₀ ℓ v hℓ J Z hη.le hB
    (fun b' ↦ by
      have hD := ordinaryMeasured_derivative_ae_actual_slots W s c 0 ε hε hw hDomains b'
      unfold Filter.EventuallyEq at hD
      filter_upwards [hD] with z hz
      simpa only [Q,J,Z,j,m,T,ε,_root_.smul_apply] using hz)
    hSmall hAngular hNum

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryW_no_uniform_measured_disc_rightInverse_on_existing_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryW_no_uniform_measured_disc_rightInverse_on_existing_face
