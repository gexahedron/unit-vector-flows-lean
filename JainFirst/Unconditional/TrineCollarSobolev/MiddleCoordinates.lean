module

public import JainFirst.Unconditional.TrineCollarSobolev.ParametricLocal
public import JainFirst.Pairwise.NativeTrineRegionalZeroRecovery
public import JainFirst.Pairwise.TrineSpatialResidualDomain
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube

/-! The original corrected displacement has its literal smooth readback
in the common chord chart even at the two transverse strip edges. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.TrineCollarSobolev

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.NativeInterface.V2 JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

local notation "Point" => ℝ × ℝ
local notation "S" => Floer.closedStrip
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) TrineProduct Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "Features" => TrineSpatialFeatures × TrineSpatialFeatures × ℝ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {i m o : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip m o} {q₁ : IsolatedStrip i m} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  {I : TrineHeightGluingInverseFamily L R ψ B}

/-- Smoothness of the literal completed displacement on an open band
containing both splice joins. On this band the precise physical trace is
untwisted by the original Hamiltonian and the exact chord chart. -/
theorem trine_middle_original_displacement_smooth
    {ℓ : ℝ} (Z : TrineRegionalZeroData L R ψ B I ℓ) (hδ : 0 < δ) (hℓ : 6 ≤ ℓ) :
    ContDiffOn ℝ ∞ (Z.tube_data.tube.fullBoundedValue Z.correction : Point → Fibre)
      (S ∩ {z : Point | |z.1| < 2}) := by
  let T := Z.tube_data.tube
  let ξ : Point → Fibre := T.fullBoundedValue Z.correction
  let K : Set Point := S ∩ {z : Point | |z.1| < 2}
  let aL := trineSpatialResidualFeatureMap L.representative.map L.transport
  let aR := trineSpatialResidualFeatureMap R.representative.map R.transport
  let feature := spatialSpliceMiddleFeature aL aR ℓ
  let Φ := compactChordSplice
    (trineGluingChordReadout L.representative.map D ψ)
    (trineGluingChordReadout R.representative.map D ψ) I.left_alignment I.right_alignment
  let g (z : Point) := chordFlow D z.2 0 (stripMap Z.physicalMap z)
  let y := ψ ∘ g
  have hL : ContDiffOn ℝ ∞ (fun z : Point ↦ aL (z+(ℓ,0))) S := by
    apply (contDiffOn_trineSpatialResidualFeatureMap _ _ L.representative.smooth).comp
      (contDiff_id.add contDiff_const).contDiffOn
    intro z hz
    change (z+(ℓ,0)).2 ∈ Icc (0 : ℝ) 1
    change z.2 ∈ Icc (0 : ℝ) 1 at hz
    simpa only [Prod.snd_add,add_zero] using hz
  have hR : ContDiffOn ℝ ∞ (fun z : Point ↦ aR (z-(ℓ,0))) S := by
    apply (contDiffOn_trineSpatialResidualFeatureMap _ _ R.representative.smooth).comp
      (contDiff_id.sub contDiff_const).contDiffOn
    intro z hz
    change (z-(ℓ,0)).2 ∈ Icc (0 : ℝ) 1
    change z.2 ∈ Icc (0 : ℝ) 1 at hz
    simpa only [Prod.snd_sub,sub_zero] using hz
  have hFeature : ContDiffOn ℝ ∞ feature K :=
    (hL.prodMk (hR.prodMk
      (TauCeti.Floer.contDiff_pregluingCutoff.comp contDiff_fst).contDiffOn)).mono inter_subset_left
  have hg : ContMDiffOn 𝓘(ℝ,Point) I₃ ∞ g K := by
    have hp : ContMDiffOn 𝓘(ℝ,Point) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
        (fun z : Point ↦ (z.2,(0 : ℝ))) K :=
      (contDiff_snd.contMDiff.prodMk contMDiff_const).contMDiffOn
    exact (chordFlow_contMDiff D hσ).comp_contMDiffOn (hp.prodMk ((Z.smooth hδ).mono inter_subset_left))
  have hBall (z : Point) : ξ z ∈ ball 0 T.radius := by
    have h := Z.correction_region
    change Z.correction ∈ T.region at h
    rw [T.region_eq_fullBoundedValue_preimage] at h
    exact mem_ball_zero_iff.2 ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans_lt
      (mem_ball_zero_iff.1 h))
  have hPhysical (z : Point) (hz : z ∈ K) :
      g z ∈ ψ.source ∧ y z = Φ (feature z,ξ z) ∧
      (feature z,ξ z) ∈ I.neighbourhood ×ˢ ball (0 : Fibre) I.radius := by
    have habs : |z.1| < 2 := hz.2
    have hzL : |z.1| ≤ ℓ/2 := by linarith only [habs,hℓ]
    have hBall' : ξ z ∈ ball 0 I.radius := by
      rw [← Z.tube_data.radius_eq]
      exact hBall z
    obtain ⟨hFeature',hCoord,hChart,hTube,_⟩ :=
      Z.tube_data.middle z hz.1 hzL (ξ z) hBall'
    have hCoord' : Φ (feature z,ξ z) = _ := hCoord
    have hT : Φ (feature z,ξ z) ∈ ψ.target := by
      rw [hCoord']
      exact I.chart_target (ball_subset_closedBall hChart)
    have hg' : g z = ψ.symm (Φ (feature z,ξ z)) := by
      change chordFlow D z.2 0 (stripMap (T.map Z.correction) z) = _
      rw [T.stripMap_eq_tube_fullBoundedValue Z.correction_region hz.1, hTube,
        chordFlowChartTube, chordFlow_trans D hσ, chordFlow_self, hCoord']
    refine ⟨?_, ?_, hFeature',hBall'⟩
    · rw [hg']
      exact ψ.map_target hT
    · change ψ (g z) = _
      rw [hg']
      exact ψ.right_inv hT
  have hy : ContDiffOn ℝ ∞ y K := contMDiffOn_iff_contDiffOn.mp
    (ψ.contMDiffOn.comp hg (fun z hz ↦ (hPhysical z hz).1))
  intro z hz
  have hp := (hPhysical z hz).2.2
  have hΦ := (I.splice_smooth _ hp).contDiffAt
    ((I.neighbourhood_open.prod isOpen_ball).mem_nhds hp)
  let J := fiberDerivative Φ (feature z,ξ z)
  have hJ : J.IsInvertible := (I.finite_regular (feature z) hp.1 (ξ z) hp.2).2
  exact contDiffWithinAt_original_fibre_of_local_formula (H := Φ) (a := feature) (x := ξ) (y := y) hΦ hz (hFeature z hz)
    (T.fullBoundedValue Z.correction).continuous.continuousWithinAt (hy z hz)
    (fun w hw ↦ (hPhysical w hw).2.1) J.inverse (by
      intro v
      change J.inverse (J v) = v
      exact DFunLike.congr_fun hJ.inverse_comp_self v)

end JainFirst.Unconditional.TrineCollarSobolev

/-- info: 'JainFirst.Unconditional.TrineCollarSobolev.trine_middle_original_displacement_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCollarSobolev.trine_middle_original_displacement_smooth
