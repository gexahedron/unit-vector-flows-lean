module

public import JainFirst.Pairwise.NativeTrineSliceClosenessFibreInverse
public import JainFirst.Pairwise.TrineHeightGluingInverse
public import JainFirst.Floer.V4.PairExistence.CompactSpliceTailNeighborhood
import all JainFirst.Pairwise.TrineSpatialResidualDomain

/-!
A uniform reverse chart for the original middle trine splice, using
its inherited alignments and the exact original finite fibre map.
The domain is based on the retained stationary feature family, not a
newly selected compactification or a reselected tube at each length.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Features" => TrineSpatialFeatures
local notation "PairFeatures" => (Features × Features × ℝ)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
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

/-- Given any prescribed small coordinate radius, the exact middle
portion of the original tube contains every sufficiently small readout
displacement from its own centre. Both the solution and the equation
are written on the original retained features. -/
theorem exists_trine_retained_middle_inverse {r : ℝ} (hr : 0 < r) :
    ∃ (V : Set PairFeatures) (Q : PairFeatures × Fibre → Fibre) (ρ N : ℝ),
      IsOpen V ∧ 0 < ρ ∧ ContDiffOn ℝ ∞ Q (V ×ˢ ball 0 ρ) ∧
      ∀ ℓ ≥ N, ∀ (Z : Packet ℓ), ∀ z ∈ Floer.closedStrip, |z.1| ≤ 2 →
        feature ℓ z ∈ V ∧
        ∀ d ∈ ball (0:Fibre) ρ,
          let x := Q (feature ℓ z,d)
          x ∈ ball 0 (min I.radius r) ∧
            Z.tube.tube (z,x) =
              chordFlowChartTube D ψ (z.2, Φ (feature ℓ z,0) + d) := by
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
  obtain ⟨V,Q,ρ,hV,hKV,_,hρ,hQ,_,hRead⟩ :=
    exists_trine_reverseFibreInverse Φ I.neighbourhood_open hK hKI I.radius_pos
      I.splice_smooth (fun q hq ↦ (I.finite_regular q hq 0 (mem_ball_self I.radius_pos)).2)
      (lt_min I.radius_pos hr)
  obtain ⟨S,_,hTrim⟩ := exists_two_compactTails_mem_after_fixedTrim a b hV
    (fun t β hβ ↦ hKV ⟨(t,β),⟨mem_univ t,hβ⟩,rfl⟩)
  let N := max (S+2) 4
  refine ⟨V,Q,ρ,N,hV,hρ,hQ,?_⟩
  intro ℓ hℓ Z z hz hz₂
  have hℓS : S+2 ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ₄ : 4 ≤ ℓ := (le_max_right _ _).trans hℓ
  have hzMid : |z.1| ≤ ℓ/2 := by linarith only [hz₂,hℓ₄]
  have hF : feature ℓ z ∈ V := by
    have H := hTrim ℓ z.1 (chordParameter z.2) (pregluingCutoff z.1)
      (by linarith only [hℓS,hz₂])
      ⟨pregluingCutoff_nonneg z.1,pregluingCutoff_le_one z.1⟩
    simpa only [a,b,spatialSpliceMiddleFeature,trineSpatialResidualFeatureMap,
      Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,add_zero,sub_zero] using H
  refine ⟨hF, fun d hd ↦ ?_⟩
  obtain ⟨hx,hxEq⟩ := hRead (feature ℓ z) hF d hd
  refine ⟨hx,?_⟩
  have hBall := ball_subset_ball (min_le_left I.radius r) hx
  obtain ⟨_,hCoord,_,hTube,_⟩ := Z.middle z hz hzMid _ hBall
  rw [hTube,← hCoord,hxEq]

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trine_retained_middle_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trine_retained_middle_inverse
