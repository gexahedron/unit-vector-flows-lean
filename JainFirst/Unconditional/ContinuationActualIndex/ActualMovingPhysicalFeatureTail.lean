module
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMovingRawCentreJet
public import JainFirst.Unconditional.ContinuationActualIndex.RelativeWidthFeatureProductJet
public import JainFirst.Pairwise.CobordismFixedBoundaryFrameMatrixProfile
import all JainFirst.Floer.StripDomain

/-! The literal moving tube's exact all-slot relative closed-strip jet. -/

@[expose] public noncomputable section

open Function Filter Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 JainFirst.Unconditional.ContinuationActualIndex

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2250000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D

/-- Both real transverse source slots, the true taper, the original raw
centre and its original frame approach the same frozen actual feature. -/
theorem retainedMovingPhysicalFeature_tailFirstJet
    {R : ℝ} (hR : 0 < R) (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s)
    (u : C(Square,Target)) (x : Target) (hFace : ∀ t, u (face d,t) = x)
    (hu : ContDiffOn ℝ ∞ (i ∘ stripMap u) closedStrip)
    (F : CobordismFixedBoundaryAmbientFrame i (planarGaugePullbackCenter W forward u))
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail d) (𝓝 0)) {B : ℝ} (hB : 0 ≤ B)
    (hRate : ∀ᶠ s in tail d, ∀ t ∈ Width,
      ‖i (stripMap u (s,t)) - i x‖ +
      ‖fderivWithin ℝ (i ∘ stripMap u) closedStrip (s,t)‖ ≤ B*ρ s)
    (hMatrix : CobordismFixedBoundaryMatrixProfile F.matrix d ρ) :
    let v := planarGaugePullbackCenter W forward u
    let χ := stripMap (compactContinuationPhysicalFeature forward c
      (cobordismFixedBoundaryFeature i v F.matrix))
    let β (z : Point) := ((if d then (2 : ℝ) else -2,z.2),
      ((1-z.2)*movingBoundaryClock forward (face d),
        (z.2,(i (v (face d,chordParameter z.2)), F.matrix (face d,stripTransportMidpoint)))))
    ContDiffOn ℝ ∞ χ closedStrip ∧ ContDiffOn ℝ ∞ β closedStrip ∧
    RelativeWidthJetBound (tail d) ρ χ β := by
  let v := planarGaugePullbackCenter W forward u
  let χ := stripMap (compactContinuationPhysicalFeature forward c
    (cobordismFixedBoundaryFeature i v F.matrix))
  let time (z : Point) := (chordParameter z.2 : ℝ)
  let tp (z : Point) := taperedGaugeClock forward (stripParameter z.1,chordParameter z.2)
  let tm (z : Point) := (1-z.2)*movingBoundaryClock forward (face d)
  let p (z : Point) := (c (stripParameter z.1),time z)
  let p₀ (z : Point) : Point := (if d then 2 else -2,z.2)
  let v₁ : Point → A := i ∘ stripMap v
  let v₀ (z : Point) := i (v (face d,chordParameter z.2))
  let E := stripMap F.matrix
  let E₀ (_ : Point) := F.matrix (face d,stripTransportMidpoint)
  let β (z : Point) := (p₀ z,(tm z,(z.2,(v₀ z,E₀ z))))
  change ContDiffOn ℝ ∞ χ closedStrip ∧ ContDiffOn ℝ ∞ β closedStrip ∧
    RelativeWidthJetBound (tail d) ρ χ β
  have hclock := actualMovingTail_clocks_eventuallyEq_frozenGerm forward d (R := 1) le_rfl c hc
  have hgerm : ∀ᶠ s in tail d, ∀ t ∈ Width,
      (fun z ↦ (p z,tp z)) =ᶠ[𝓝[closedStrip] (s,t)] (fun z ↦ (p₀ z,tm z)) :=
    hclock.mono fun _ hs t ht ↦ (hs t ht).2.mono fun _ h ↦ by
      simpa only [p,tp,p₀,tm,time,one_add_one_eq_two] using h
  have hP : RelativeWidthJetBound (tail d) ρ p p₀ :=
    RelativeWidthJetBound.of_germ <| hgerm.mono fun _ hs t ht ↦ (hs t ht).mono fun _ h ↦ congrArg Prod.fst h
  have hTp : RelativeWidthJetBound (tail d) ρ tp tm :=
    RelativeWidthJetBound.of_germ <| hgerm.mono fun _ hs t ht ↦ (hs t ht).mono fun _ h ↦ congrArg Prod.snd h
  have hT : RelativeWidthJetBound (tail d) ρ time Prod.snd := by
    apply RelativeWidthJetBound.of_germ
    refine Eventually.of_forall fun s t _ ↦ ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have htimeS : ContDiffOn ℝ ∞ time closedStrip :=
    contDiff_snd.contDiffOn.congr fun _ hz ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hC : ContDiffOn ℝ ∞ (fun z : Point ↦ c (stripParameter z.1)) closedStrip := by
    simp only [hc]
    exact ((contDiff_continuationBoundedLength 1).comp contDiff_fst).contDiffOn
  have hPS : ContDiffOn ℝ ∞ p closedStrip := hC.prodMk htimeS
  have hP₀S : ContDiffOn ℝ ∞ p₀ closedStrip := contDiffOn_const.prodMk contDiff_snd.contDiffOn
  have hTpS : ContDiffOn ℝ ∞ tp closedStrip := contDiffOn_taperedGaugeClock forward
  have hTmS : ContDiffOn ℝ ∞ tm closedStrip :=
    (((contDiff_const.sub contDiff_snd).mul contDiff_const).contDiffOn :
      ContDiffOn ℝ ∞ (fun z : Point ↦ (1-z.2)*movingBoundaryClock forward (face d)) closedStrip)
  obtain ⟨hvS,hv₀S,hvRate⟩ :=
    retainedMovingRawCentre_tailFirstJet hR W forward d (R₀ := 1) le_rfl c hc
      u x hFace hu hρ hB hRate
  have hvRate' : RelativeWidthJetBound (tail d) ρ v₁ v₀ := hvRate
  have hES : ContDiffOn ℝ ∞ E closedStrip := F.matrix_smooth
  have hE₀S : ContDiffOn ℝ ∞ E₀ closedStrip := contDiffOn_const
  have hE : RelativeWidthJetBound (tail d) ρ E E₀ := by
    obtain ⟨_,B₀,hB₀,hR₀⟩ := hMatrix
    exact ⟨B₀,hB₀.le,hR₀.mono fun _ hs t ht ↦ by
      simpa only [E,E₀,fderivWithin_const_apply,sub_zero] using hs t ht⟩
  refine ⟨hPS.prodMk (hTpS.prodMk (htimeS.prodMk (hvS.prodMk hES))),
    hP₀S.prodMk (hTmS.prodMk (contDiff_snd.contDiffOn.prodMk (hv₀S.prodMk hE₀S))),?_⟩
  have hV := RelativeWidthJetBound.prodMk (hvS.differentiableOn (by simp))
    (hv₀S.differentiableOn (by simp)) (hES.differentiableOn (by simp))
    (hE₀S.differentiableOn (by simp)) hvRate' hE
  have hQ := RelativeWidthJetBound.prodMk (htimeS.differentiableOn (by simp))
    differentiable_snd.differentiableOn ((hvS.prodMk hES).differentiableOn (by simp))
    ((hv₀S.prodMk hE₀S).differentiableOn (by simp)) hT hV
  have hRest := RelativeWidthJetBound.prodMk (hTpS.differentiableOn (by simp))
    (hTmS.differentiableOn (by simp)) ((htimeS.prodMk (hvS.prodMk hES)).differentiableOn (by simp))
    ((contDiff_snd.contDiffOn.prodMk (hv₀S.prodMk hE₀S)).differentiableOn (by simp)) hTp hQ
  exact RelativeWidthJetBound.prodMk (hPS.differentiableOn (by simp))
    (hP₀S.differentiableOn (by simp)) ((hTpS.prodMk (htimeS.prodMk (hvS.prodMk hES))).differentiableOn (by simp))
    ((hTmS.prodMk (contDiff_snd.contDiffOn.prodMk (hv₀S.prodMk hE₀S))).differentiableOn (by simp)) hP hRest

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingPhysicalFeature_tailFirstJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingPhysicalFeature_tailFirstJet

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
