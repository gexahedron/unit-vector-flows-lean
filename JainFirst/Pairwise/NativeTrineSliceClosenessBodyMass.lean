module

public import JainFirst.Pairwise.TrineHeightSelectedProfiles
public import JainFirst.Pairwise.TrineGluingCompactSmooth
public import JainFirst.Floer.NativeStripC0Smooth
public import JainFirst.HomogeneousStripCompactMass
import all JainFirst.StripCompactnessRescaling

/-!
For the reverse local-S collar, the strip-level definition only gives
compact value convergence and convergence of the total energies. The
first fact already gives convergence of the actual energy in each
compact translated body. This leaves no energy available on the
complementary necks when the total tends to the sum of the two bodies.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "hω" => isSymplectic_trineProductForm

local instance : IsManifold (trineArcBrane false).model ∞ (trineArcBrane false).carrier :=
  trineArcBrane_isManifold false
local instance : IsManifold (trineArcBrane true).model ∞ (trineArcBrane true).carrier :=
  trineArcBrane_isManifold true
local instance : (trineArcBrane false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (trineArcBrane true).model.Boundaryless := trineArcBrane_boundaryless true
local instance : CompactSpace (trineArcBrane false).carrier := trineArcBrane_compactSpace false
local instance : CompactSpace (trineArcBrane true).carrier := trineArcBrane_compactSpace true

/-- Literal native energy masses converge on every compact body, without
a fixed-index assumption or an extra no-concentration hypothesis. -/
theorem tendsto_trine_compactBodyMass_of_values
    {D : StripData trineProductForm}
    {input output input' output' : HamiltonianChord D globalTrine globalEquators}
    (u : ℕ → Strip D input output) (v : Strip D input' output')
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v.complexMap atTop complexStrip)
    (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ complexStrip) :
    Tendsto (fun n ↦ ∫ z in K, (u n).complexDensity z) atTop
      (𝓝 (∫ z in K, v.complexDensity z)) := by
  let w (n : ℕ) := chordFlowStraightenedStrip hω (u n)
  let v₀ := chordFlowStraightenedStrip hω v
  have hV := trineGluingCompact_straightened_convergence u v hval
  have hL₀ : globalTrine = range (trineArcBrane false).embedding :=
    (trineArcBrane_support false).symm
  have hL₁ : chordFlow D 0 1 ⁻¹' globalEquators =
      range (chordFlow D 1 0 ∘ (trineArcBrane true).embedding) := by
    have hSupport : range (trineArcBrane true).embedding = globalEquators := trineArcBrane_support true
    rw [chordFlowReverse_range D hω, hSupport]
  have hUpper := chordFlowReverse_lagrangianEmbedding D hω (trineArcBrane_lagrangian true) 1
  have hgrad := nativeStrip_compact_gradient_bound_of_locallyUniformly
    hω trineSpatialInclusion_isometry trineSpatialInclusion_isImmersion
    (trineArcBrane_lagrangian false) hUpper hL₀ hL₁
    w (fun _ _ ↦ rfl) v₀.complexMap v₀.complexMap_smooth.continuousOn hV
  have hJ := nativeStrip_smooth_complex_convergence_of_locallyUniformly
    hω trineSpatialInclusion_isometry trineSpatialInclusion_isImmersion
    (trineArcBrane_lagrangian false) hUpper hL₀ hL₁ w v₀ hV
  let O : Set ℂ := {z | z.im ∈ Ioo (0 : ℝ) 1}
  have hO : IsOpen O := isOpen_Ioo.preimage Complex.continuous_im
  have hOS : O ⊆ complexStrip := by
    intro z hz
    simpa only [complexStrip,mem_ofPred_eq] using (Ioo_subset_Icc_self hz : z.im ∈ Icc (0:ℝ) 1)
  have hfirst (f : ℂ → TrineArcFibre) (z : ℂ) (hz : z ∈ O) :
      iteratedFDerivWithin ℝ 1 f complexStrip z = iteratedFDeriv ℝ 1 f z := by
    have hN : complexStrip ∈ 𝓝 z := mem_of_superset (hO.mem_nhds hz) hOS
    have hdiff : UniqueDiffWithinAt ℝ complexStrip z := uniqueDiffWithinAt_of_mem_nhds hN
    apply ContinuousMultilinearMap.ext
    intro m
    rw [iteratedFDerivWithin_one_apply hdiff,iteratedFDeriv_one_apply,fderivWithin_of_mem_nhds hN]
  have hJets (p : TrineProduct) : TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ 1 (extChartAt I₃ p ∘ (w n).complexMap))
      (iteratedFDeriv ℝ 1 (extChartAt I₃ p ∘ v₀.complexMap)) atTop
      (O ∩ v₀.complexMap ⁻¹' (extChartAt I₃ p).source) := by
    have h₀ := (hJ p 1).mono (inter_subset_inter_left _ hOS)
    exact (h₀.congr (fun _ z hz ↦ hfirst _ z hz.1)).congr_right (fun z hz ↦ hfirst _ z hz.1)
  have lim := tendsto_nativeCompactMass_of_homogeneous_jets trineSpatialInclusion_isometry.isEmbedding
    trineSpatialInclusion_isImmersion w (fun _ _ ↦ rfl) ∅
    (v := v₀.complexMap) (by simpa only [Finset.coe_empty,sdiff_empty] using v₀.complexMap_smoothOn (Subset.rfl : O ⊆ O))
    (by simpa only [Finset.coe_empty,sdiff_empty,O,w,v₀] using hV.mono hOS)
    (by simpa only [Finset.coe_empty,sdiff_empty,O] using hJets)
    hK (by simpa only [Finset.coe_empty,sdiff_empty] using hKS)
    (hgrad K hK hKS)
  have he : (∫ z in K ∩ O, boundaryAreaDensity trineProductForm v₀.complexMap univ z) =
      ∫ z in K, v₀.complexDensity z := by
    rw [← setIntegral_indicator hO.measurableSet]
    apply setIntegral_congr_fun hK.measurableSet
    intro z _
    by_cases hz : z ∈ O
    · rw [indicator_of_mem hz]
      exact v₀.complexMap_areaDensity (fun _ _ ↦ rfl) hz
    · rw [indicator_of_notMem hz]
      exact (indicator_of_notMem hz _).symm
  have lim' : Tendsto (fun n ↦ ∫ z in K, (w n).complexDensity z) atTop
      (𝓝 (∫ z in K ∩ O, boundaryAreaDensity trineProductForm v₀.complexMap univ z)) := by
    simpa only [Finset.coe_empty,sdiff_empty,O] using lim
  rw [he] at lim'
  simpa only [w,v₀,chordFlowStraightenedStrip_complexDensity] using lim'

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.tendsto_trine_compactBodyMass_of_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.tendsto_trine_compactBodyMass_of_values
