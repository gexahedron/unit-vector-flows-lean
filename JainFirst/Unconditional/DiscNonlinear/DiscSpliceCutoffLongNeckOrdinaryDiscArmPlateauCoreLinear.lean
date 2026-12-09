module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedFrameOrdinaryDiscArmCore

/-! Algebraic precursor of the fixed-scale plateau norm estimate. The
literal old compact smooth generators form the real submodule below.
Their output values are defined by the old tube's single bounded value
reader, not by a separate choice of smooth representative per vector.
No extension or bound on the completed arm is asserted. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "μD" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "discJet" => surfaceJet compactDiscNorm Floer.closedDisc

private theorem oldDiscArmLinear_uniqueDiffOn : UniqueDiffOn ℝ (Floer.closedDisc : Set ℂ) :=
  uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [Floer.closedDisc,interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
    exact nonempty_ball.2 zero_lt_one)

private theorem oldDiscArmLinear_ae_closedDisc : ∀ᵐ z ∂μD, z ∈ Floer.closedDisc := by
  unfold surfaceMeasure
  exact (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hz ↦ ball_subset_closedBall hz

/-- The actual real compact, smooth, boundary-compatible generators. The
carrier is a linear submodule of the old native raw jet completion and
does not add a different fibre norm. -/
def ordinaryDiscArmSmoothGenerators {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (planes : ℂ → Submodule ℝ F) : Submodule ℝ (RealCompactDiscW1p (p := 4) planes) where
  carrier := {v | ∃ ξ : ℂ → F, ContDiffOn ℝ ∞ ξ Floer.closedDisc ∧ HasCompactSupport ξ ∧
    (∀ z ∈ discBoundary, ξ z ∈ planes z) ∧ (v.val : ℂ → F × F × F) =ᵐ[μD] discJet ξ}
  zero_mem' := by
    refine ⟨0,contDiffOn_const,by simp [HasCompactSupport],fun z _ ↦ (planes z).zero_mem,?_⟩
    filter_upwards [Lp.coeFn_zero (F × F × F) 4 μD] with z h
    rw [show ((0 : RealCompactDiscW1p (p := 4) planes).val : ℂ → F × F × F) z = 0 from h]
    simp [surfaceJet,compactDiscNorm]
    rfl
  add_mem' := by
    rintro a b ⟨ξ,hξ,hξc,hξp,hξj⟩ ⟨η,hη,hηc,hηp,hηj⟩
    refine ⟨ξ + η,hξ.add hη,hξc.add hηc,fun z hz ↦ (planes z).add_mem (hξp z hz) (hηp z hz),?_⟩
    change ((a.val + b.val : Lp (F × F × F) 4 μD) : ℂ → F × F × F) =ᵐ[μD] discJet (ξ + η)
    filter_upwards [Lp.coeFn_add a.val b.val,hξj,hηj,oldDiscArmLinear_ae_closedDisc]
      with z ha haξ hbη hz
    rw [ha,Pi.add_apply,haξ,hbη]
    simp only [surfaceJet,compactDiscNorm,one_smul]
    rw [fderivWithin_add (oldDiscArmLinear_uniqueDiffOn z hz)
      ((hξ.differentiableOn (by simp)) z hz) ((hη.differentiableOn (by simp)) z hz)]
    rfl
  smul_mem' := by
    rintro k a ⟨ξ,hξ,hξc,hξp,hξj⟩
    have hkc : HasCompactSupport (k • ξ) := hξc.smul_left (f := fun _ : ℂ ↦ k)
    refine ⟨k • ξ,hξ.const_smul k,hkc,fun z hz ↦ (planes z).smul_mem k (hξp z hz),?_⟩
    change ((k • a.val : Lp (F × F × F) 4 μD) : ℂ → F × F × F) =ᵐ[μD] discJet (k • ξ)
    filter_upwards [Lp.coeFn_smul k a.val,hξj,oldDiscArmLinear_ae_closedDisc] with z ha hξz hz
    rw [ha,Pi.smul_apply,hξz]
    simp only [surfaceJet,compactDiscNorm,one_smul]
    rw [fderivWithin_const_smul (oldDiscArmLinear_uniqueDiffOn z hz)
      ((hξ.differentiableOn (by simp)) z hz) k]
    rfl

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "J₀" => potentialProductStructure D

variable (W : RetainedJointOriginalDiscW P δ) (s : Finset E)
  (c : RetainedOrdinaryDiscCarrier P s)

local notation "side" => c.2.1
local notation "Bside" =>
  (if c.2.1 then nativeStageBrane s else graphBranes G φ Floer.V2.Label.vertex)

variable (old : MarkedDisc (L := sideBrane G.vertexConstraint (edgeStage s) c.2.1)
    (potentialProductStructure (Dart E)) 1 c.2.2.1.val)
  {planesD : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (S : GraphDiscSection (p := 4) planesD (potentialProductStructure (Dart E))
    old.map.val.toFun (sideBrane G.vertexConstraint (edgeStage s) c.2.1))

local notation "Vdisc" => RealCompactDiscW1p (p := 4) planesD
local notation "CoreD" => ordinaryDiscArmSmoothGenerators planesD
local notation "hSupportOrd" => ordinaryMarkedDiscArm_originalSupport (G := G) (φ := φ) s side

variable (f : DiscAutomorphism) (node ε : ℝ) (hε : 0 < ε)

local notation "qD" => ordinaryMarkedDiscArmSource s c f node ε
local notation "Q" => W.ordinaryMeasured s c node ε hε

/-- The actual output value, intrinsically defined from the old tube
reader on the closed source and the original kappa mask. -/
def ordinaryMarkedDiscArmCoreValue
    (R : Vdisc →L[ℝ] C(Floer.closedDisc,Fibre))
    (hq : MapsTo qD Floer.closedStrip Floer.closedDisc)
    (κ : Point → ℝ) (v : Vdisc) (z : Point) : Fibre :=
  if hz : z ∈ Floer.closedStrip then
    κ z • (Q).frame 0 z
      (mfderiv Iₛ Iₛ (chordFlow (P.data s) (sideTime side) z.2)
        (S.map 0 (qD z)) ((S.frame 0 (qD z)).symm (R v ⟨qD z,hq hz⟩)))
  else 0

/-- The canonical reader yields a unique value/jet linear map on the old
smooth generators. Smooth representatives are used only to certify the
target raw jet and its actual original boundary carrier. -/
theorem exists_ordinaryMarkedDiscArm_plateau_core_linear
    (hGeom : GraphDiscPhysicalGeometry Bside (ordinaryMarkedDiscArmCastSupport hSupportOrd S))
    (hQuot : (Quotient.mk _ old : DiscModuli J₀ 1 c.2.2.1.val) = c.2.2.2.val)
    (hMark : (old.mark 0 : ℂ) = 1)
    (hDomains : W.PhysicalDomains) :
    ∃ f : DiscAutomorphism, ∀ (node ε : ℝ) (hε : 0 < ε),
      let Q₀ := W.ordinaryMeasured s c node ε hε
      let q := ordinaryMarkedDiscArmSource s c f node ε
      ∀ (κ : Point → ℝ), ContDiff ℝ ∞ κ → HasCompactSupport κ →
        Function.support κ ⊆ {z | ‖sideCoordinate side node z‖ < 1 / 8} →
        ∃ (hq : MapsTo q Floer.closedStrip Floer.closedDisc)
          (R : Vdisc →L[ℝ] C(Floer.closedDisc,Fibre))
          (U : CoreD →ₗ[ℝ] StripW1p δ Q₀.native.chart.planes 4),
          (∀ (ξ : ℂ → Fibre) (v : Vdisc), ContDiffOn ℝ ∞ ξ Floer.closedDisc →
            (v.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[μD] discJet ξ →
            ∀ w : Floer.closedDisc, R v w = ξ w) ∧
          ∀ v : CoreD,
            let u := ordinaryMarkedDiscArmCoreValue W s c old S f node ε hε R hq κ v.val
            ContDiffOn ℝ ∞ u Floer.closedStrip ∧
              ((U v).val : Point → Fibre × Fibre × Fibre) =ᵐ[μ] stripJet δ u ∧
              (U v).val ∈ stripCore δ Q₀.native.chart.planes 4 := by
  obtain ⟨f,hf⟩ := exists_ordinaryMeasured_markedDiscArm_smooth_core_with_source W s c old S
    hGeom hQuot hMark hDomains
  obtain ⟨R,_,_,_,hR,_,_,_,_⟩ := S.tube
  refine ⟨f,?_⟩
  intro node ε hε
  dsimp only
  intro κ hκ hκc hκCore
  let Q₀ := W.ordinaryMeasured s c node ε hε
  let q := ordinaryMarkedDiscArmSource s c f node ε
  obtain ⟨⟨_,hq,_,_,_⟩,hCore⟩ := hf node ε hε
  let u (v : Vdisc) := ordinaryMarkedDiscArmCoreValue W s c old S f node ε hε R hq κ v
  have hkWide : Function.support κ ⊆ {z | ‖sideCoordinate side node z‖ < 1 / 4} :=
    fun z hz ↦ by
      change ‖sideCoordinate side node z‖ < (1 : ℝ) / 4
      have hSmall : ‖sideCoordinate side node z‖ < (1 : ℝ) / 8 := hκCore hz
      exact hSmall.trans (show (1 : ℝ) / 8 < 1 / 4 by norm_num)
  have hMake (v : CoreD) : ∃ b : StripW1p δ Q₀.native.chart.planes 4,
      ContDiffOn ℝ ∞ (u v.val) Floer.closedStrip ∧
        (b.val : Point → Fibre × Fibre × Fibre) =ᵐ[μ] stripJet δ (u v.val) ∧
        b.val ∈ stripCore δ Q₀.native.chart.planes 4 := by
    obtain ⟨ξ,hξ,_,hξp,hξj⟩ := v.property
    obtain ⟨b,hb,_,_,hJet,hRaw,_,_⟩ := hCore κ hκ hκc hkWide v.val ξ hξ hξp hξj
    let ξ₀ (z : Point) := κ z • Q₀.frame 0 z
      (ordinaryMarkedDiscArmPhysicalOldTangent s c old S f node ε ξ z)
    have hEq : EqOn ξ₀ (u v.val) Floer.closedStrip := by
      intro z hz
      have hv : R v.val ⟨q z,hq hz⟩ = ξ (q z) := hR ξ v.val hξ hξj ⟨q z,hq hz⟩
      simp only [u,ordinaryMarkedDiscArmCoreValue,dite_eq_left hz,ξ₀,ordinaryMarkedDiscArmPhysicalOldTangent]
      rw [hv]
    refine ⟨Q₀.sourceEquiv.symm b,hb.congr (fun z hz ↦ (hEq hz).symm),hJet.trans ?_,hRaw⟩
    filter_upwards [Floer.openStrip_ae] with z hz
    have hz' : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
    have hJetCongr {w₁ w₂ : Point → Fibre} (h : EqOn w₁ w₂ Floer.closedStrip) :
        stripJet δ w₁ z = stripJet δ w₂ z := by
      rw [stripJet,stripJet,h hz',fderivWithin_congr' h hz']
    change stripJet δ ξ₀ z = stripJet δ (u v.val) z
    exact hJetCongr hEq
  choose out hout using hMake
  have hAdd (v w : CoreD) : u (v + w).val = u v.val + u w.val := by
    funext z
    by_cases hz : z ∈ Floer.closedStrip
    · simp only [u,ordinaryMarkedDiscArmCoreValue,dite_eq_left hz,Submodule.coe_add,map_add,
        ContinuousMap.add_apply,smul_add,Pi.add_apply]
    · simp [u,ordinaryMarkedDiscArmCoreValue,hz]
  have hSmul (k : ℝ) (v : CoreD) : u (k • v).val = k • u v.val := by
    funext z
    by_cases hz : z ∈ Floer.closedStrip
    · simp only [u,ordinaryMarkedDiscArmCoreValue,dite_eq_left hz,Submodule.coe_smul,map_smul,
        ContinuousMap.smul_apply,Pi.smul_apply,smul_smul,mul_comm]
    · simp [u,ordinaryMarkedDiscArmCoreValue,hz]
  let U : CoreD →ₗ[ℝ] StripW1p δ Q₀.native.chart.planes 4 := {
    toFun := out
    map_add' := by
      intro v w
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [(hout (v+w)).2.1,(hout v).2.1,(hout w).2.1,
        Lp.coeFn_add (out v).val (out w).val,Floer.openStrip_ae] with z hvw hv hw hadd hz
      change ((out (v + w)).val : Point → Fibre × Fibre × Fibre) z =
        ((out v).val + (out w).val : Lp (Fibre × Fibre × Fibre) 4 μ) z
      rw [hvw,hadd,Pi.add_apply,hv,hw,hAdd]
      have hc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
      have hdv := ((hout v).1.differentiableOn (by simp)) z hc
      have hdw := ((hout w).1.differentiableOn (by simp)) z hc
      simp only [stripJet,fderivWithin_add (uniqueDiffOn_closedStrip z hc) hdv hdw,
        Pi.add_apply,add_apply,Prod.smul_mk,smul_add,Prod.mk_add_mk]
    map_smul' := by
      intro k v
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [(hout (k • v)).2.1,(hout v).2.1,Lp.coeFn_smul k (out v).val,Floer.openStrip_ae]
        with z hkv hv hsmul hz
      change ((out (k • v)).val : Point → Fibre × Fibre × Fibre) z =
        (k • (out v).val : Lp (Fibre × Fibre × Fibre) 4 μ) z
      rw [hkv,hsmul,Pi.smul_apply,hv,hSmul]
      have hc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
      have hdv := ((hout v).1.differentiableOn (by simp)) z hc
      rw [stripJet,stripJet,fderivWithin_const_smul (uniqueDiffOn_closedStrip z hc) hdv]
      simp only [Pi.smul_apply,smul_apply,Prod.smul_mk,smul_smul,mul_comm] }
  refine ⟨hq,R,U,hR,?_⟩
  intro v
  exact hout v

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArm_plateau_core_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArm_plateau_core_linear
