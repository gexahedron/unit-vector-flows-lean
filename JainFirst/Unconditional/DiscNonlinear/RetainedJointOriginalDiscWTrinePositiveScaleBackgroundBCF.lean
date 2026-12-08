module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFacePositiveScaleBackgroundExterior
public import JainFirst.Unconditional.DiscNonlinear.CompletedFacePositiveScaleBackgroundBCF
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWTrinePositiveScaleBackground

/-! The actual local-S coefficient background on any compact positive
scale interval, in the full bounded-function norm. The same W and
fixed marked disc supply the true fixed physical coefficient domain. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (j : RetainedOriginalTrineDiscCarrier F aL) (node : ℝ)

local notation "Point" => (ℝ × ℝ)
local notation "Bkg" => (ℝ × TrineSpatialJetFeatures)
local notation "Fibre" => TrineArcFibre
local notation "side" => j.2.1
local notation "disc" => j.2.2
local notation "T₀" => (W.trineFrames j.1 side disc)

theorem exists_trine_positiveScaleBackground_BCF
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains)
    (l u : ℝ) (hl : 0 < l) :
    ∃ (U K : Set Bkg) (Y : Icc l u → Point →ᵇ Bkg),
      IsOpen U ∧ IsCompact K ∧ K ⊆ U ∧
      U ×ˢ ball (0:Fibre) W.radius ⊆ trineFixedPhysicalDomain j ∧
      Continuous Y ∧ (∀ a z, Y a z ∈ K) ∧
      ∀ (a : Icc l u) z, z ∈ Floer.closedStrip →
        Y a z = trineActualScaledBackground W j node a.val (hl.trans_le a.property.1) z := by
  let : CompactSpace (Icc l u) := isCompact_iff_compactSpace.mp isCompact_Icc
  let ψ (t : ℝ) : TrineSpatialFeatures :=
    nativeTrineFeatureReadout (j.1.val chordStart) (t, fun _ ↦ 1)
  let τ (t : ℝ) : Bkg := (1,(ψ t,(0,fderiv ℝ ψ t 1)))
  have hψ : ContDiff ℝ ∞ ψ :=
    (nativeTrineFeatureReadout (j.1.val chordStart)).contDiff.comp
      (contDiff_id.prodMk contDiff_const)
  let k := jointPositiveScaleTrineFeatures (T₀) node
  have hkExt (ε : ℝ) (hε : 0 < ε) (z : Point) (hz : z ∈ Floer.closedStrip)
      (hFar : (1:ℝ)/4 ≤ |z.1-node|) : k (ε,z) = ψ z.2 :=
    jointPositiveScaleTrineFeatures_eq_exterior (T₀) node ε hε z hz hFar
  let f (p : Icc l u × Point) := jointPositiveScaleTrineBackground W j node (p.1.val,p.2)
  have hExt (a : Icc l u) (z : Point) (hz : z ∈ Floer.closedStrip)
      (hFar : (1:ℝ)/4 < |z.1-node|) : f (a,z) = τ z.2 := by
    have he := positiveScaleHeldSpatialJet_eq_fixed_exterior node k ψ
      (contDiffOn_jointPositiveScaleTrineFeatures (T₀) node) hψ hkExt
      (hl.trans_le a.property.1) hz hFar
    have ha := faceSourceFactor_eq_one_of_far side node a.val hFar.le
    change (faceSourceFactor side node a.val z,((positiveScaleHeldSpatialJet k (a.val,z)).1,
      (faceSourceFactor side node a.val z • (positiveScaleHeldSpatialJet k (a.val,z)).2.1,
        faceSourceFactor side node a.val z • (positiveScaleHeldSpatialJet k (a.val,z)).2.2))) = τ z.2
    simp only [he,ha,one_smul,τ]
  obtain ⟨K₀,U₀,_,hU₀,hKU₀,hDom⟩ := hW.2 j.1
  let U : Set Bkg := (fun q : Bkg ↦ q.2.1) ⁻¹' U₀
  have hU : IsOpen U := hU₀.preimage (continuous_fst.comp continuous_snd)
  obtain ⟨_,hDom₀⟩ := hDom side disc 0 1 one_pos
  have hΓ : U ×ˢ ball (0:Fibre) W.radius ⊆ trineFixedPhysicalDomain j := by
    intro p hp
    change (p.1.2.1,p.2) ∈ trineSpatialResidualDomain (TrineFace.preglue disc 0 one_pos)
    exact hDom₀ ⟨hp.1,hp.2⟩
  have hCont : ContinuousOn f ((univ : Set (Icc l u)) ×ˢ Floer.closedStrip) :=
    (continuousOn_jointPositiveScaleTrineBackground W j node).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp ↦ ⟨hl.trans_le p.1.property.1,hp.2⟩)
  have hRange : MapsTo f ((univ : Set (Icc l u)) ×ˢ Floer.closedStrip) U := by
    intro p hp
    let ε := p.1.val
    have hε : 0 < ε := hl.trans_le p.1.property.1
    change jointPositiveScaleTrineBackground W j node (ε,p.2) ∈ U
    rw [jointPositiveScaleTrineBackground_eq_actual W j node hεL hπ hε hp.2]
    obtain ⟨hR,_⟩ := hDom side disc node ε hε
    change trineSpatialFeatures (TrineFace.preglue disc node hε)
      ((T₀).transport node ε hε) (stripParameter p.2.1,chordParameter p.2.2) ∈ U₀
    exact hKU₀ (hR (mem_range_self (stripParameter p.2.1,chordParameter p.2.2)))
  obtain ⟨K,Y,hK,hKU,hY,hReadK,hRead⟩ :=
    exists_continuous_stripBCF_of_fixed_exterior node f τ U hCont hExt hRange
  exact ⟨U,K,Y,hU,hK,hKU,hΓ,hY,hReadK,fun a z hz ↦
    (hRead a z hz).trans (jointPositiveScaleTrineBackground_eq_actual W j node
      hεL hπ (hl.trans_le a.property.1) hz)⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_trine_positiveScaleBackground_BCF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_trine_positiveScaleBackground_BCF

end JainFirst.Unconditional.DiscNonlinear
