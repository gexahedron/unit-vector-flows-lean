module

public import JainFirst.Pairwise.NativeTrineSliceClosenessMiddleReadback
public import JainFirst.Pairwise.NativeTrineSliceClosenessMiddleTrace
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Floer.Strip

/-! Uniform reverse reading of the middle physical region and both original
traces, on the same retained displacement field. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 200000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Features" => TrineSpatialFeatures
local notation "PairFeatures" => (Features × Features × ℝ)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "time" j => (ite (j = true) (1 : ℝ) 0)
local notation "Band" => trineMiddleReadbackBand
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
local notation "planes" => chordSplicedPlanes D hσ ψ L.component.tube R.component.tube
  I.left_alignment I.right_alignment B

/-- The actual nearby strip gives one smooth middle piece in the
original tube with exactly its two retained boundary traces. -/
theorem exists_trine_middle_physical_readback_with_trace
    (hψ : middle.val chordStart ∈ ψ.source) (hZero : ψ (middle.val chordStart) = 0)
    (hLower : ψ.toOpenPartialHomeomorph.IsImage globalTrine (B false))
    (hUpper : ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) (B true))
    {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∃ N : ℝ, ∀ ℓ ≥ N, ∀ (Z : Packet ℓ) (w : Strip D input output),
      (∀ z ∈ Band, dist (stripMap w.map z) (middle.val (chordParameter z.2)) < η) →
      ∃ ξ : Point → Fibre, ContDiffOn ℝ ∞ ξ Band ∧
        (∀ z ∈ Band, ‖ξ z‖ ≤ r ∧ Z.tube.tube (z,ξ z) = stripMap w.map z) ∧
        ∀ j s, |s| < 2 → ξ (s,time j) ∈ planes ℓ j s := by
  let a := trineSpatialFeatures L.representative.map L.transport
  let b := trineSpatialFeatures R.representative.map R.transport
  let f (z : ChordInterval × ℝ) : PairFeatures := (a (chordFinish,z.1),b (chordStart,z.1),z.2)
  let K := f '' ((univ : Set ChordInterval) ×ˢ Icc (0 : ℝ) 1)
  have hf : Continuous f :=
    (a.continuous.comp (continuous_const.prodMk continuous_fst)).prodMk
      ((b.continuous.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).image hf
  have hKI : K ⊆ I.neighbourhood := by
    rintro q ⟨⟨t,β⟩,ht,rfl⟩
    exact I.stationary_mem t β ht.2
  obtain ⟨W,rad,hW,hKW,_,hrad,hradI,hDerivative⟩ := exists_trine_reverseFibre_derivativeBall Φ
    I.neighbourhood_open hK hKI I.radius_pos I.splice_smooth
    (fun q hq ↦ (I.finite_regular q hq 0 (mem_ball_self I.radius_pos)).2)
  obtain ⟨S,_,hTrim⟩ := exists_two_compactTails_mem_after_fixedTrim a b hW
    (fun t β hβ ↦ hKW ⟨(t,β),⟨mem_univ t,hβ⟩,rfl⟩)
  let r' := min r (rad/2)
  have hr' : 0 < r' := lt_min hr (half_pos hrad)
  obtain ⟨η,hη,N₀,hRead⟩ := exists_trine_middle_physical_readback I hψ hZero hr'
  let N := max N₀ (max 4 (S+2))
  refine ⟨η,hη,N,?_⟩
  intro ℓ hℓ Z w hClose
  obtain ⟨ξ,hSmooth,hEq⟩ := hRead ℓ ((le_max_left _ _).trans hℓ) Z w hClose
  refine ⟨ξ,hSmooth,fun z hz ↦ ⟨(mem_ball_zero_iff.mp (hEq z hz).1).le.trans
    ((min_le_right I.radius r').trans (min_le_left r (rad/2))),(hEq z hz).2⟩,?_⟩
  intro j s hs
  let z : Point := (s,time j)
  have hz : z ∈ Band := ⟨by cases j <;> norm_num [z,Floer.closedStrip],hs⟩
  have hℓ4 := (le_max_left (4:ℝ) (S+2)).trans ((le_max_right N₀ _).trans hℓ)
  have hℓS := (le_max_right (4:ℝ) (S+2)).trans ((le_max_right N₀ _).trans hℓ)
  have hMid : |s| ≤ ℓ/2 := by linarith only [hs,hℓ4]
  have hFW : feature ℓ z ∈ W := by
    have H := hTrim ℓ s (chordParameter z.2) (pregluingCutoff s)
      (by linarith only [hℓS,hs]) ⟨pregluingCutoff_nonneg s,pregluingCutoff_le_one s⟩
    simpa only [a,b,z,spatialSpliceMiddleFeature,trineSpatialResidualFeatureMap,
      Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,add_zero,sub_zero] using H
  have hFlat : ψ.toOpenPartialHomeomorph.IsImage
      (chordFlow D 0 (time j) ⁻¹' stripLabels globalTrine globalEquators j) (B j) := by
    cases j
    · have hFlow : chordFlow D 0 0 = id := funext (chordFlow_self D 0)
      simpa only [Bool.false_eq_true,ite_false,hFlow,preimage_id,stripLabels] using hLower
    · exact hUpper
  have hBrane : Z.tube.tube (z,ξ z) ∈ stripLabels globalTrine globalEquators j := by
    rw [(hEq z hz).2]
    cases j
    · simpa [z,stripMap,stripLabels] using w.atLower (stripParameter s)
    · simpa [z,stripMap,stripLabels] using w.atUpper (stripParameter s)
  exact trine_retained_middle_reverse_trace I Z j hMid hrad hradI hFlat
    (hDerivative _ hFW)
    (ball_subset_ball ((min_le_right I.radius r').trans (min_le_right r (rad/2))) (hEq z hz).1)
    hBrane

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trine_middle_physical_readback_with_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trine_middle_physical_readback_with_trace
