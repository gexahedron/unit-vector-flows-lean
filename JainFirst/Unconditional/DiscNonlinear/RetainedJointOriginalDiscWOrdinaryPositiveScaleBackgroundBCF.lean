module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFacePositiveScaleBackgroundExterior
public import JainFirst.Unconditional.DiscNonlinear.CompletedFacePositiveScaleBackgroundBCF
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryPositiveScaleBackground
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryPhysicalCoefficientWindow

/-! Sup-norm continuity of the actual ordinary feature triple on any
compact positive scale interval, with one compact background range in
the original physical coefficient domain of the fixed marked row. -/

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
set_option maxHeartbeats 2600000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (j : RetainedOrdinaryDiscTag P) (node : ℝ)

local notation "Point" => (ℝ × ℝ)
local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Φ" => RoundGraphSpatialFeature E
local notation "Bkg" => RoundGraphSpatialJetFeatures E × ℝ
local notation "b" => j.2.2.2
local notation "side" => j.2.2.1
local notation "T₀" => ((W.ordinary j.1).frames j.2)
local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL j.1

theorem exists_ordinary_positiveScaleBackground_BCF
    (hw : StageWeight G φ P δ) (hW : W.PhysicalDomains)
    (l u : ℝ) (hl : 0 < l) :
    ∃ (U K : Set Bkg) (Y : Icc l u → Point →ᵇ Bkg),
      IsOpen U ∧ IsCompact K ∧ K ⊆ U ∧
      U ×ˢ ball (0:Fibre) W.radius ⊆ ordinaryFixedPhysicalDomain j ∧
      Continuous Y ∧ (∀ a z, Y a z ∈ K) ∧
      ∀ (a : Icc l u) z, z ∈ Floer.closedStrip →
        Y a z = ordinaryActualScaledBackground W j node a.val (hl.trans_le a.property.1) z := by
  let : CompactSpace (Icc l u) := isCompact_iff_compactSpace.mp isCompact_Icc
  let ψ (t : ℝ) : Φ :=
    (t,((fun d ↦ ofLp (ordinaryUnwoundDisc b (fibreDisc b).mark d : Vec3)),
      fun d ↦ (T₀).fixedLift d (fibreDisc b).mark))
  let τ (t : ℝ) : Bkg := ((ψ t,(0,fderiv ℝ ψ t 1)),1)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_id.prodMk contDiff_const
  let k := jointPositiveScaleOrdinaryPrimary W j node
  have hkExt (ε : ℝ) (_hε : 0 < ε) (z : Point) (_hz : z ∈ Floer.closedStrip)
      (hFar : (1:ℝ)/4 ≤ |z.1-node|) : k (ε,z) = ψ z.2 := by
    unfold k jointPositiveScaleOrdinaryPrimary ψ
    rw [ordinaryMarkedInsertion_of_far b node ε hFar]
  let f (p : Icc l u × Point) := jointPositiveScaleOrdinaryBackground W j node (p.1.val,p.2)
  have hExt (a : Icc l u) (z : Point) (hz : z ∈ Floer.closedStrip)
      (hFar : (1:ℝ)/4 < |z.1-node|) : f (a,z) = τ z.2 := by
    have he := positiveScaleHeldSpatialJet_eq_fixed_exterior node k ψ
      (contDiffOn_jointPositiveScaleOrdinaryPrimary W j node) hψ hkExt
      (hl.trans_le a.property.1) hz hFar
    have ha := faceSourceFactor_eq_one_of_far side node a.val hFar.le
    change (( (positiveScaleHeldSpatialJet k (a.val,z)).1,
      (faceSourceFactor side node a.val z • (positiveScaleHeldSpatialJet k (a.val,z)).2.1,
        faceSourceFactor side node a.val z • (positiveScaleHeldSpatialJet k (a.val,z)).2.2)),
      faceSourceFactor side node a.val z) = τ z.2
    simp only [he,ha,one_smul,τ]
  obtain ⟨U₀,hU₀,hDom⟩ := hW.1 j.1
  let U : Set Bkg := (fun q : Bkg ↦ q.1.1) ⁻¹' U₀ j.2
  have hU : IsOpen U := (hU₀ j.2).preimage (continuous_fst.comp continuous_fst)
  obtain ⟨_,hDom₀⟩ := hDom j.2 0 1 one_pos
  have hΓ : U ×ˢ ball (0:Fibre) W.radius ⊆ ordinaryFixedPhysicalDomain j := by
    intro p hp
    change (p.1.1.1,p.2) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₓ
      (ordinaryDiscFaceCore b 0 (one_pos : (0:ℝ)<1))
    exact hDom₀ ⟨hp.1,hp.2⟩
  have hCont : ContinuousOn f ((univ : Set (Icc l u)) ×ˢ Floer.closedStrip) :=
    (continuousOn_jointPositiveScaleOrdinaryBackground W j node).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp ↦ ⟨hl.trans_le p.1.property.1,hp.2⟩)
  have hRange : MapsTo f ((univ : Set (Icc l u)) ×ˢ Floer.closedStrip) U := by
    intro p hp
    let ε := p.1.val
    have hε : 0 < ε := hl.trans_le p.1.property.1
    change jointPositiveScaleOrdinaryBackground W j node (ε,p.2) ∈ U
    rw [jointPositiveScaleOrdinaryBackground_eq_actual W j node hw hε hp.2]
    obtain ⟨hR,_⟩ := hDom j.2 node ε hε
    change mixedStageCompatibleCoreSpatialFeatureMap G Aₓ (ordinaryDiscFaceCore b node hε)
      ((T₀).transport node ε hε) p.2 ∈ U₀ j.2
    exact hR (mem_range_self (stripParameter p.2.1,chordParameter p.2.2))
  obtain ⟨K,Y,hK,hKU,hY,hReadK,hRead⟩ :=
    exists_continuous_stripBCF_of_fixed_exterior node f τ U hCont hExt hRange
  exact ⟨U,K,Y,hU,hK,hKU,hΓ,hY,hReadK,fun a z hz ↦
    (hRead a z hz).trans
      (jointPositiveScaleOrdinaryBackground_eq_actual W j node hw (hl.trans_le a.property.1) hz)⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_ordinary_positiveScaleBackground_BCF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_ordinary_positiveScaleBackground_BCF

end JainFirst.Unconditional.DiscNonlinear
