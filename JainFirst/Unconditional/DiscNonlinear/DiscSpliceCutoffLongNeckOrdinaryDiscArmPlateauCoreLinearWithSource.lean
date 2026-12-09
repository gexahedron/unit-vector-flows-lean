module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryDiscArmPlateauCoreLinear

/-! Keep the old source witnesses alongside the fixed-automorphism core map.
Choose the original automorphism once; the source-geometry fields and the
linear map are obtained from that same literal physical smooth core. -/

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

/-- The original source readbacks and the smooth-generator linear map
for the very same marked automorphism. The core uses the old tube's
bounded reader and the literal `Q` frame and mask. It is not a full
bounded extension or a different marked slice. -/
theorem exists_ordinaryMarkedDiscArm_plateau_core_linear_with_source
    (hGeom : GraphDiscPhysicalGeometry Bside (ordinaryMarkedDiscArmCastSupport hSupportOrd S))
    (hQuot : (Quotient.mk _ old : DiscModuli J₀ 1 c.2.2.1.val) = c.2.2.2.val)
    (hMark : (old.mark 0 : ℂ) = 1)
    (hDomains : W.PhysicalDomains) :
    ∃ f : DiscAutomorphism, ∀ (node ε : ℝ) (hε : 0 < ε),
      let Q₀ := W.ordinaryMeasured s c node ε hε
      let q := ordinaryMarkedDiscArmSource s c f node ε
      ∃ hq : MapsTo q Floer.closedStrip Floer.closedDisc,
        ContDiffOn ℝ ∞ q Floer.closedStrip ∧
        (∀ x : ℝ, q (x,sideTime side) ∈ discBoundary) ∧
        (∀ x : ℝ, q (x,if side then 0 else 1) = 1) ∧
        EqOn (fun z : Point ↦ chordFlow (P.data s) (sideTime side) z.2 (old.map.val (q z)))
          (stripMap (Q₀.map 0)) Floer.closedStrip ∧
        ∀ (κ : Point → ℝ), ContDiff ℝ ∞ κ → HasCompactSupport κ →
          Function.support κ ⊆ {z | ‖sideCoordinate side node z‖ < 1 / 8} →
          ∃ (R : Vdisc →L[ℝ] C(Floer.closedDisc,Fibre))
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
  let Q₀ := W.ordinaryMeasured s c node ε hε
  let q := ordinaryMarkedDiscArmSource s c f node ε
  obtain ⟨⟨hqSm,hq,hqEdge,hqOpp,hOld⟩,hCore⟩ := hf node ε hε
  refine ⟨hq,hqSm,hqEdge,hqOpp,hOld,?_⟩
  intro κ hκ hκc hκCore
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
  refine ⟨R,U,hR,?_⟩
  intro v
  exact hout v

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArm_plateau_core_linear_with_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArm_plateau_core_linear_with_source
