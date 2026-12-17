module

public import JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole
public import JainFirst.Floer.V4.PairExistence.SpatialChordFibreSplice
import all JainFirst.Native.BlockF2ClosedCore

/-!
# The whole finite model is the physical splice equation

Each active coefficient reads the same displaced physical tube. The
overlap weights therefore preserve the equation exactly, including its
zeroth-order term.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Features" => TrineSpatialFeatures
local notation "PairFeatures" => (Features × Features × ℝ)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate

/-- Equality with the actual physical coefficients is proved from the
literal tube and its finite middle coordinate formula. It is not an
additional assumption on the assembled section. -/
theorem trineSpatialGluingWholeCoefficients_eq_physical
    {D : StripData trineProductForm}
    {input middle output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D middle output) (v : Strip D input middle)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (S : StripProductTransport (trineSpatialIndexedMap v.map))
    {δ : ℝ} (L : TrineSpatialGluingComponent u T δ) (R : TrineSpatialGluingComponent v S δ)
    (ψ : Chart) (eL eR : Fibre ≃L[ℝ] Fibre) (ℓ : ℝ)
    {Q : Bool → ℝ → Submodule ℝ Fibre} (C : SpatialStripTube I₃ (M := P) δ Q)
    (heL : MapsTo eL (ball 0 C.radius) (ball 0 L.tube.radius))
    (heR : MapsTo eR (ball 0 C.radius) (ball 0 R.tube.radius))
    (hLiteral : EqOn C.tube
      (chordFlowSplicedTube D hσ ψ L.tube R.tube eL eR ℓ) (Floer.closedStrip ×ˢ univ))
    (W : Set PairFeatures) (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ (compactChordSplice
      (trineGluingChordReadout u.map D ψ) (trineGluingChordReadout v.map D ψ) eL eR)
      (W ×ˢ ball 0 C.radius))
    (hNeck : ∀ z ∈ openStrip, |z.1| < 2 →
      let q := spatialSpliceMiddleFeature
        (trineSpatialResidualFeatureMap u.map T) (trineSpatialResidualFeatureMap v.map S) ℓ z
      let Φ := compactChordSplice
        (trineGluingChordReadout u.map D ψ) (trineGluingChordReadout v.map D ψ) eL eR
      q ∈ W ∧ ∀ x ∈ ball (0 : Fibre) C.radius,
        Φ (q,x) ∈ ψ.target ∧ C.tube (z,x) = chordFlowChartTube D ψ (z.2,Φ (q,x)) ∧
        ∀ w : Fibre, chordFlowPulledStructure D hσ (ψ.symm (Φ (q,x))) z.2 w =
          triangleProductStructure.toEndomorphism (ψ.symm (Φ (q,x))) w) :
    ∀ z ∈ openStrip, ∀ x ∈ ball (0 : Fibre) C.radius,
      let b := trineSpatialGluingWholeBackground u v T S L.background R.background ℓ z
      trineSpatialGluingWholePrincipal u.map v.map D ψ eL eR (b,x) = C.pairPrincipalInFrame D z x ∧
      trineSpatialGluingWholeResidual u.map v.map D ψ eL eR (b,x) = C.pairZerothResidualInFrame D z x := by
  let q := spatialSpliceMiddleFeature
    (trineSpatialResidualFeatureMap u.map T) (trineSpatialResidualFeatureMap v.map S) ℓ
  let Φ := compactChordSplice
    (trineGluingChordReadout u.map D ψ) (trineGluingChordReadout v.map D ψ) eL eR
  let J := triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph
  let U : Set Point := openStrip ∩ {z | |z.1| < 2}
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_snd).inter
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const)
  have hq : ContDiffOn ℝ ∞ q U :=
    (contDiffOn_spatialSpliceMiddleFeature _ _ ℓ
      (contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth)
      (contDiffOn_trineSpatialResidualFeatureMap v.map S v.smooth)).mono
        (fun _ hz ↦ Ioo_subset_Icc_self hz.1)
  have hMid := TrineGluing.spatialSpliceDisplacedCoefficients_eq_physical C D hσ ψ
    triangleProductStructure Φ q hU inter_subset_left hW hq hΦ
    (fun z hz ↦ (hNeck z hz.1 hz.2).1) (fun z hz ↦ (hNeck z hz.1 hz.2).2)
  intro z hz x hx
  have hL (hs : spatialSpliceExteriorWeight false z.1 ≠ 0) :
      trineSpatialSpliceExteriorPrincipal u.map D eL (L.background (z+(ℓ,0)),x) =
        C.pairPrincipalInFrame D z x ∧
      trineSpatialSpliceExteriorResidual u.map D eL (L.background (z+(ℓ,0)),x) =
        C.pairZerothResidualInFrame D z x := by
    have hs' := spatialSpliceExteriorWeight_left_active hs
    have hV : IsOpen {w : Point | w ∈ openStrip ∧ w.1 < -1} :=
      (isOpen_Ioo.preimage continuous_snd).inter (isOpen_lt continuous_fst continuous_const)
    have hEq : C.tube =ᶠ[𝓝 (z,x)] fun p ↦ L.tube.tube (p.1+(ℓ,0),eL p.2) := by
      filter_upwards [(hV.prod isOpen_univ).mem_nhds
        (show (z,x) ∈ {w : Point | w ∈ openStrip ∧ w.1 < -1} ×ˢ univ from
          ⟨⟨hz,hs'⟩,mem_univ _⟩)] with p hp
      rw [hLiteral ⟨Ioo_subset_Icc_self hp.1.1,mem_univ _⟩]
      exact chordFlowSplicedTube_left D hσ ψ L.tube R.tube eL eR ℓ p.2 hp.1.2.le
    have hz' : z+(ℓ,0) ∈ Floer.closedStrip := by
      change (z+(ℓ,0)).2 ∈ Icc (0 : ℝ) 1
      simpa only [Prod.snd_add,add_zero] using Ioo_subset_Icc_self hz
    exact trineSpatialSpliceExteriorCoefficients_eq_pair u T C L.tube L.tube_literal
      eL ℓ hz hx (heL hx) hEq _ (L.background_jet _ hz')
  have hR (hs : spatialSpliceExteriorWeight true z.1 ≠ 0) :
      trineSpatialSpliceExteriorPrincipal v.map D eR (R.background (z-(ℓ,0)),x) =
        C.pairPrincipalInFrame D z x ∧
      trineSpatialSpliceExteriorResidual v.map D eR (R.background (z-(ℓ,0)),x) =
        C.pairZerothResidualInFrame D z x := by
    have hs' := spatialSpliceExteriorWeight_right_active hs
    have hV : IsOpen {w : Point | w ∈ openStrip ∧ 1 < w.1} :=
      (isOpen_Ioo.preimage continuous_snd).inter (isOpen_lt continuous_const continuous_fst)
    have hEq : C.tube =ᶠ[𝓝 (z,x)] fun p ↦ R.tube.tube (p.1+(-ℓ,0),eR p.2) := by
      filter_upwards [(hV.prod isOpen_univ).mem_nhds
        (show (z,x) ∈ {w : Point | w ∈ openStrip ∧ 1 < w.1} ×ˢ univ from
          ⟨⟨hz,hs'⟩,mem_univ _⟩)] with p hp
      rw [hLiteral ⟨Ioo_subset_Icc_self hp.1.1,mem_univ _⟩]
      simpa only [sub_eq_add_neg,Prod.neg_mk,neg_zero] using
        chordFlowSplicedTube_right D hσ ψ L.tube R.tube eL eR ℓ p.2 hp.1.2.le
    have hz' : z-(ℓ,0) ∈ Floer.closedStrip := by
      change (z-(ℓ,0)).2 ∈ Icc (0 : ℝ) 1
      simpa only [Prod.snd_sub,sub_zero] using Ioo_subset_Icc_self hz
    apply trineSpatialSpliceExteriorCoefficients_eq_pair v S C R.tube R.tube_literal
      eR (-ℓ) hz hx (heR hx) hEq
    simpa only [sub_eq_add_neg,Prod.neg_mk,neg_zero] using R.background_jet (z-(ℓ,0)) hz'
  let mid := spatialSpliceMiddleBackground
    (trineSpatialResidualFeatureMap u.map T) (trineSpatialResidualFeatureMap v.map S) ℓ
    (contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth)
    (contDiffOn_trineSpatialResidualFeatureMap v.map S v.smooth)
  have hM (hs : 1-spatialSpliceExteriorWeight false z.1-spatialSpliceExteriorWeight true z.1 ≠ 0) :
      compactSplicePrincipal Φ J (mid z,x) = C.pairPrincipalInFrame D z x ∧
      compactSpliceLowerOrder Φ J (mid z,x) = C.pairZerothResidualInFrame D z x := by
    have hs' := spatialSpliceMiddleWeight_active hs
    have hread : mid z = (q z,fderiv ℝ q z) := by
      rw [spatialSpliceMiddleBackground_apply _ _ ℓ _ _ (Ioo_subset_Icc_self hz) hs'.le,
        fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
    rw [hread]
    have h := hMid z ⟨hz,hs'⟩ x hx
    exact ⟨h.1.symm,h.2.symm⟩
  dsimp only
  rw [trineSpatialGluingWholeBackground_apply]
  exact ⟨assembleSpatialSpliceCoefficient_readout _ _ _ _ _
      (fun h ↦ (hL h).1) (fun h ↦ (hR h).1) (fun h ↦ (hM h).1),
    assembleSpatialSpliceCoefficient_readout _ _ _ _ _
      (fun h ↦ (hL h).2) (fun h ↦ (hR h).2) (fun h ↦ (hM h).2)⟩

end JainFirst.Pairwise.TrineAmbient
