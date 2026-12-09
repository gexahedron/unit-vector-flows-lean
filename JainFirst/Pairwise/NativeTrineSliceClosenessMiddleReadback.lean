module

public import JainFirst.Pairwise.NativeTrineSliceClosenessMiddleInverse
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseReadbackImage
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube

/-! The original retained middle inverse reads nearby actual physical strips
back into their exact local-S displacement coordinates. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Features" => TrineSpatialFeatures
local notation "PairFeatures" => (Features × Features × ℝ)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Packet" ℓ => TrineGluingNonlinearTubeData L.component R.component ψ B
  I.left_alignment I.right_alignment I.middle_data I.whole_data I.radius I.neighbourhood I.chart_radius ℓ
local notation "Φ" => compactChordSplice
  (trineGluingChordReadout L.representative.map D ψ)
  (trineGluingChordReadout R.representative.map D ψ) I.left_alignment I.right_alignment
local notation "feature" => spatialSpliceMiddleFeature
  (trineSpatialResidualFeatureMap L.representative.map L.transport)
  (trineSpatialResidualFeatureMap R.representative.map R.transport)
@[expose] def trineMiddleReadbackBand : Set Point := Floer.closedStrip ∩ {z | |z.1| < 2}
local notation "Band" => trineMiddleReadbackBand

/-- The tube inversion on the original middle band accepts actual
physical values near the retained full middle chord. -/
theorem exists_trine_middle_physical_readback
    (hψ : middle.val chordStart ∈ ψ.source) (hZero : ψ (middle.val chordStart) = 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∃ N : ℝ, ∀ ℓ ≥ N, ∀ (Z : Packet ℓ) (w : Strip D input output),
      (∀ z ∈ Band, dist (stripMap w.map z) (middle.val (chordParameter z.2)) < η) →
      ∃ ξ : Point → Fibre, ContDiffOn ℝ ∞ ξ Band ∧
        ∀ z ∈ Band, ξ z ∈ ball 0 (min I.radius r) ∧ Z.tube.tube (z,ξ z) = stripMap w.map z := by
  obtain ⟨V,Q,ρ,N₀,hV,hρ,hQ,hQRead⟩ := exists_trine_retained_middle_inverse I hr
  let a := trineSpatialFeatures L.representative.map L.transport
  let b := trineSpatialFeatures R.representative.map R.transport
  let V' := I.neighbourhood ∩ {q : PairFeatures | ‖Φ (q,0)‖ < ρ/2}
  have hΦ0 : ContDiffOn ℝ ∞ (fun q : PairFeatures ↦ Φ (q,0)) I.neighbourhood :=
    I.splice_smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun q hq ↦ ⟨hq,mem_ball_self I.radius_pos⟩)
  have hV' : IsOpen V' := hΦ0.continuousOn.norm.isOpen_inter_preimage I.neighbourhood_open isOpen_Iio
  have hEnd (t : ChordInterval) (β : ℝ) (hβ : β ∈ Icc (0:ℝ) 1) :
      (a (chordFinish,t),b (chordStart,t),β) ∈ V' := by
    refine ⟨I.stationary_mem t β hβ,?_⟩
    obtain ⟨_,_,hL,hR,_,_,_,_⟩ := I.aligned t
    change ‖Φ ((a (chordFinish,t),b (chordStart,t),β),0)‖ < ρ/2
    simpa only [compactChordSplice,compactChordSpliceLeft,compactChordSpliceRight,a,b,map_zero,
      hL,hR,smul_zero,add_zero,norm_zero] using half_pos hρ
  obtain ⟨S,_,hTrim⟩ := exists_two_compactTails_mem_after_fixedTrim a b hV' hEnd
  let back (q : ℝ × P) := chordFlow D q.1 0 q.2
  let read (q : ℝ × P) := ψ (back q)
  let U := back ⁻¹' ψ.source
  have hBack : ContMDiff (𝓘(ℝ).prod I₃) I₃ ∞ back :=
    (chordFlow_contMDiff D hσ).comp ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd)
  have hU : IsOpen U := ψ.open_source.preimage hBack.continuous
  have hRead : ContMDiffOn (𝓘(ℝ).prod I₃) 𝓘(ℝ,Fibre) ∞ read U :=
    ψ.contMDiffOn.comp hBack.contMDiffOn (fun _ hz ↦ hz)
  let p (t : ChordInterval) : ℝ × P := (t.val,middle.val t)
  let K := range p
  have hp : Continuous p := continuous_subtype_val.prodMk middle.val.continuous
  have hK : IsCompact K := isCompact_range hp
  have hP (t : ChordInterval) : back (p t) = middle.val chordStart := by
    change chordFlow D t.val 0 (middle.val t) = _
    rw [← chord_eq_flow D hσ middle t,chordFlow_trans D hσ,chordFlow_self]
  have hKU : K ⊆ U := by
    rintro _ ⟨t,rfl⟩
    change back (p t) ∈ ψ.source
    rw [hP]
    exact hψ
  obtain ⟨η,hη,hTol⟩ := exists_reverseReadback_nativeTolerance hK hU hKU
    read hRead.continuousOn (half_pos hρ)
  let N := max N₀ (S+2)
  refine ⟨η,hη,N,?_⟩
  intro ℓ hℓ Z w hClose
  let q (z : Point) : ℝ × P := (z.2,stripMap w.map z)
  let Δ (z : Point) : Fibre := read (q z) - Φ (feature ℓ z,0)
  have hFit (z : Point) (hz : z ∈ Band) :
      q z ∈ U ∧ Δ z ∈ ball 0 ρ ∧ feature ℓ z ∈ V := by
    let t := chordParameter z.2
    have ht : t.val = z.2 := congrArg Subtype.val
      (projIcc_of_mem zero_le_one hz.1 : chordParameter z.2 = ⟨z.2,hz.1⟩)
    have hDist : dist (q z) (p t) < η := by
      change max (dist z.2 t.val) (dist (stripMap w.map z) (middle.val t)) < η
      rw [ht,dist_self]
      exact max_lt hη (hClose z hz)
    obtain ⟨hq,hVal⟩ := hTol (p t) (mem_range_self t) (q z) hDist
    have h0 : read (p t) = 0 := by change ψ (back (p t)) = 0; rw [hP,hZero]
    have hReadNorm : ‖read (q z)‖ < ρ/2 := by
      simpa only [h0,sub_zero,mem_ball_zero_iff] using hVal
    have hℓS := (le_max_right N₀ (S+2)).trans hℓ
    have hf' : feature ℓ z ∈ V' := by
      have hh := hTrim ℓ z.1 t (pregluingCutoff z.1)
        (by linarith only [hℓS,(show |z.1| < 2 from hz.2)]) ⟨pregluingCutoff_nonneg z.1,pregluingCutoff_le_one z.1⟩
      simpa only [t,a,b,spatialSpliceMiddleFeature,trineSpatialResidualFeatureMap,
        Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,add_zero,sub_zero] using hh
    have hΔ : Δ z ∈ ball (0:Fibre) ρ := by
      rw [mem_ball_zero_iff]
      have hΦ : ‖Φ (feature ℓ z,0)‖ < ρ / 2 := hf'.2
      exact (norm_sub_le _ _).trans_lt (by linarith only [hReadNorm,hΦ])
    exact ⟨hq,hΔ,(hQRead ℓ ((le_max_left N₀ (S+2)).trans hℓ) Z z hz.1 hz.2.le).1⟩
  let ξ (z : Point) : Fibre := Q (feature ℓ z,Δ z)
  have hFeature : ContDiffOn ℝ ∞ (feature ℓ) Floer.closedStrip :=
    contDiffOn_spatialSpliceMiddleFeature _ _ ℓ
      (contDiffOn_trineSpatialResidualFeatureMap _ _ L.representative.smooth)
      (contDiffOn_trineSpatialResidualFeatureMap _ _ R.representative.smooth)
  have hq : ContMDiffOn 𝓘(ℝ,Point) (𝓘(ℝ).prod I₃) ∞ q Band :=
    contDiff_snd.contMDiff.contMDiffOn.prodMk (w.smooth.mono inter_subset_left)
  have hΔ : ContDiffOn ℝ ∞ Δ Band := by
    have h1 := contMDiffOn_iff_contDiffOn.1 (hRead.comp hq (fun z hz ↦ (hFit z hz).1))
    have h2 : ContDiffOn ℝ ∞ (fun z : Point ↦ Φ (feature ℓ z,0)) Band := by
      apply hΦ0.comp (hFeature.mono inter_subset_left)
      intro z hz
      have hs := (le_max_right N₀ (S+2)).trans hℓ
      have hh := hTrim ℓ z.1 (chordParameter z.2) (pregluingCutoff z.1)
        (by linarith only [hs,(show |z.1| < 2 from hz.2)]) ⟨pregluingCutoff_nonneg z.1,pregluingCutoff_le_one z.1⟩
      have hv : feature ℓ z ∈ V' := by
        simpa only [a,b,spatialSpliceMiddleFeature,trineSpatialResidualFeatureMap,
          Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,add_zero,sub_zero] using hh
      exact hv.1
    exact h1.sub h2
  refine ⟨ξ, hQ.comp ((hFeature.mono inter_subset_left).prodMk hΔ)
    (fun z hz ↦ ⟨(hFit z hz).2.2,(hFit z hz).2.1⟩),?_⟩
  intro z hz
  obtain ⟨hx,hEq⟩ := (hQRead ℓ ((le_max_left N₀ (S+2)).trans hℓ) Z z hz.1 hz.2.le).2 _ (hFit z hz).2.1
  refine ⟨hx,hEq.trans ?_⟩
  have hd : Φ (feature ℓ z,0) + Δ z = read (q z) := by dsimp [Δ]; abel
  rw [hd]
  change chordFlow D 0 z.2 (ψ.symm (ψ (back (q z)))) = _
  have hinv : ψ.symm (ψ (back (q z))) = back (q z) := ψ.toPartialEquiv.left_inv (hFit z hz).1
  rw [hinv]
  change chordFlow D 0 z.2 (chordFlow D z.2 0 (stripMap w.map z)) = _
  rw [chordFlow_trans D hσ,chordFlow_self]

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trine_middle_physical_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trine_middle_physical_readback
