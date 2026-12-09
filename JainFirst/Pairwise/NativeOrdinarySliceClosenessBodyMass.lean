module

public import JainFirst.Floer.NativeStripC0SmoothStage
public import JainFirst.Floer.NativeStripC0Smooth
public import JainFirst.HomogeneousStripCompactMass
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.GraphNativeStripConcentration
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary

/-!
For the reverse ordinary-stage collar, the strip-level definition only gives
compact value convergence and convergence of the total energies. The
first fact already gives convergence of the actual energy in each
compact translated body. This leaves no energy available on the
complementary necks when the total tends to the sum of the two bodies.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinarySliceCoverage

open Floer Floer.V4 NativeInterface.V2 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Iₛ" => sphereProductModel Dt
local notation "formS" => sphereProductForm Dt
local notation "hω" => sphereProductForm_isSymplectic Dt

include φ in
/-- Literal native energy masses converge on every compact body, without
a fixed-index assumption or an extra no-concentration hypothesis. -/
theorem tendsto_ordinary_compactBodyMass_of_values
    {D : StripData formS} {stage : Finset E}
    {input output input' output' : HamiltonianChord D G.vertexConstraint (edgeStage stage)}
    (u : ℕ → Strip D input output) (v : Strip D input' output')
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v.complexMap atTop complexStrip)
    (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ complexStrip) :
    Tendsto (fun n ↦ ∫ z in K, (u n).complexDensity z) atTop
      (𝓝 (∫ z in K, v.complexDensity z)) := by
  let B := graphBranes G φ Floer.V2.Label.vertex
  let S := nativeStageBrane stage
  let : B.model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : CompactSpace B.carrier := compact_graphBrane_carrier G φ Floer.V2.Label.vertex
  let : IsManifold B.model ∞ B.carrier := (graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : S.model.Boundaryless := by change (nativeStageModel stage).Boundaryless; infer_instance
  let : CompactSpace S.carrier := by change CompactSpace (NativeStageCarrier stage); infer_instance
  let : IsManifold S.model ∞ S.carrier := (nativeStageBrane_valid stage).1
  let w (n : ℕ) := chordFlowStraightenedStrip hω (u n)
  let v₀ := chordFlowStraightenedStrip hω v
  have hV := nativeStrip_straightened_convergence_of_locallyUniformly hω u v hval
  have hL₀ : G.vertexConstraint = range B.embedding := (range_vertexBraneParam G φ).symm
  have hStage : edgeStage stage = range S.embedding := (range_nativeStageParam stage).symm
  have hL₁ : chordFlow D 0 1 ⁻¹' edgeStage stage =
      range (chordFlow D 1 0 ∘ S.embedding) := by
    rw [chordFlowReverse_range D hω, ← hStage]
  have hLower := (graphBranes_valid G φ Floer.V2.Label.vertex).2.1
  have hUpper := chordFlowReverse_lagrangianEmbedding D hω (nativeStageBrane_valid stage).2.1 1
  have hgrad := nativeStrip_compact_gradient_bound_of_locallyUniformly
    hω (sphereProductInclusion_isometry Dt) (sphereProductInclusion_isImmersion Dt)
    hLower hUpper hL₀ hL₁ w (fun _ _ ↦ rfl) v₀.complexMap v₀.complexMap_smooth.continuousOn hV
  have hJ := nativeStrip_smooth_complex_convergence_of_locallyUniformly
    hω (sphereProductInclusion_isometry Dt) (sphereProductInclusion_isImmersion Dt)
    hLower hUpper hL₀ hL₁ w v₀ hV
  let O : Set ℂ := {z | z.im ∈ Ioo (0 : ℝ) 1}
  have hO : IsOpen O := isOpen_Ioo.preimage Complex.continuous_im
  have hOS : O ⊆ complexStrip := by
    intro z hz
    simpa only [complexStrip,mem_ofPred_eq] using (Ioo_subset_Icc_self hz : z.im ∈ Icc (0:ℝ) 1)
  have hfirst (f : ℂ → Dt → EuclideanSpace ℝ (Fin 2)) (z : ℂ) (hz : z ∈ O) :
      iteratedFDerivWithin ℝ 1 f complexStrip z = iteratedFDeriv ℝ 1 f z := by
    have hN : complexStrip ∈ 𝓝 z := mem_of_superset (hO.mem_nhds hz) hOS
    have hdiff : UniqueDiffWithinAt ℝ complexStrip z := uniqueDiffWithinAt_of_mem_nhds hN
    apply ContinuousMultilinearMap.ext
    intro m
    rw [iteratedFDerivWithin_one_apply hdiff,iteratedFDeriv_one_apply,fderivWithin_of_mem_nhds hN]
  have hJets (p : Dt → UnitSphere) : TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ 1 (extChartAt Iₛ p ∘ (w n).complexMap))
      (iteratedFDeriv ℝ 1 (extChartAt Iₛ p ∘ v₀.complexMap)) atTop
      (O ∩ v₀.complexMap ⁻¹' (extChartAt Iₛ p).source) := by
    have h₀ := (hJ p 1).mono (inter_subset_inter_left _ hOS)
    exact (h₀.congr (fun _ z hz ↦ hfirst _ z hz.1)).congr_right (fun z hz ↦ hfirst _ z hz.1)
  have lim := tendsto_nativeCompactMass_of_homogeneous_jets (sphereProductInclusion_isometry Dt).isEmbedding
    (sphereProductInclusion_isImmersion Dt) w (fun _ _ ↦ rfl) ∅
    (v := v₀.complexMap) (by simpa only [Finset.coe_empty,sdiff_empty] using v₀.complexMap_smoothOn (Subset.rfl : O ⊆ O))
    (by simpa only [Finset.coe_empty,sdiff_empty,O,w,v₀] using hV.mono hOS)
    (by simpa only [Finset.coe_empty,sdiff_empty,O] using hJets)
    hK (by simpa only [Finset.coe_empty,sdiff_empty] using hKS)
    (hgrad K hK hKS)
  have he : (∫ z in K ∩ O, boundaryAreaDensity formS v₀.complexMap univ z) =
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
      (𝓝 (∫ z in K ∩ O, boundaryAreaDensity formS v₀.complexMap univ z)) := by
    simpa only [Finset.coe_empty,sdiff_empty,O] using lim
  rw [he] at lim'
  simpa only [w,v₀,chordFlowStraightenedStrip_complexDensity] using lim'

end JainFirst.Pairwise.NativeOrdinarySliceCoverage

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.tendsto_ordinary_compactBodyMass_of_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.tendsto_ordinary_compactBodyMass_of_values
