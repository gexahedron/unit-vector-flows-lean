module

public import JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompatibility
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialAmbientEnergy
public import JainFirst.Native.StripAnalysis.StripSourceTranslation
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound

/-! The actual displaced splice has finite energy from its original
weighted state, the two genuine component features and the finite neck. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Target" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Feature" => RoundGraphSpatialFeature E
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1,0) : Point)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "ι" => sphereProductInclusion D

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem memLp_shiftedRoundGraphAmbient_longitudinal
    (u : HeightGraphStripMap G X Y)
    (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))
    (a : ℝ) (e : Fibre ≃L[ℝ] Fibre) (ξ : Point →ᵇ Fibre)
    (hξ : ContDiffOn ℝ ∞ ξ openStrip)
    (hξs : MemLp (fun z ↦ fderiv ℝ ξ z ds) 2 ν)
    (hχs : MemLp (fun w ↦ fderivWithin ℝ (roundGraphSpatialFeatureMap G φ u T)
      closedStrip w ds) 2 ν) :
    MemLp (fun z ↦ fderiv ℝ
      (fun w : Point ↦ roundGraphSpatialAmbient G φ u
        (roundGraphSpatialFeatureMap G φ u T (w+(a,0)),e (ξ w))) z ds) 2 ν := by
  let χ := roundGraphSpatialFeatureMap G φ u T
  let χ' (z : Point) := χ (z+(a,0))
  let ξ' (z : Point) := e (ξ z)
  let q (z : Point) := (χ' z,ξ' z)
  have ho : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hShift (z : Point) (hz : z ∈ openStrip) : z+(a,0) ∈ openStrip := by
    change (z+(a,0)).2 ∈ Ioo (0 : ℝ) 1
    rwa [Prod.snd_add,add_zero]
  have hχ : ContDiffOn ℝ ∞ χ openStrip :=
    (contDiffOn_roundGraphSpatialFeatureMap G φ u T).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hχ' : ContDiffOn ℝ ∞ χ' openStrip :=
    hχ.comp (contDiff_id.add contDiff_const).contDiffOn hShift
  have hξ' : ContDiffOn ℝ ∞ ξ' openStrip :=
    e.contDiff.comp_contDiffOn hξ
  have hχs' : MemLp (fun z ↦ fderiv ℝ χ' z ds) 2 ν := by
    apply MemLp.ae_eq ?_ (hχs.comp_measurePreserving (measurePreserving_nativeStripShift a))
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    have ht : HasFDerivAt (fun w : Point ↦ w+(a,0)) (ContinuousLinearMap.id ℝ Point) z :=
      (hasFDerivAt_id z).add_const _
    have hd := ((hχ (z+(a,0)) (hShift z hz)).contDiffAt (ho.mem_nhds (hShift z hz))).differentiableAt (by simp)
    symm
    change fderiv ℝ (χ ∘ fun w : Point ↦ w+(a,0)) z ds =
      fderivWithin ℝ χ closedStrip (z+(a,0)) ds
    rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds (hShift z hz)),
      (hd.hasFDerivAt.comp z ht).fderiv,ContinuousLinearMap.comp_id]
  have hξs' : MemLp (fun z ↦ fderiv ℝ ξ' z ds) 2 ν := by
    apply MemLp.ae_eq ?_ (e.toContinuousLinearMap.comp_memLp' hξs)
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    have hd := ((hξ z hz).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    symm
    change fderiv ℝ (e.toContinuousLinearMap ∘ ξ) z ds = e (fderiv ℝ ξ z ds)
    rw [(e.toContinuousLinearMap.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
    rfl
  have hqd : MemLp (fun z ↦ fderiv ℝ q z ds) 2 ν := by
    have hProd : MemLp (fun z ↦ (fderiv ℝ χ' z ds,fderiv ℝ ξ' z ds)) 2 ν := by
      apply (hχs'.norm.add hξs'.norm).of_le (hχs'.aestronglyMeasurable.prodMk hξs'.aestronglyMeasurable)
      apply ae_of_all
      intro z
      change max ‖fderiv ℝ χ' z ds‖ ‖fderiv ℝ ξ' z ds‖ ≤ ‖‖fderiv ℝ χ' z ds‖+‖fderiv ℝ ξ' z ds‖‖
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    apply MemLp.ae_eq ?_ hProd
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    have d₀ := ((hχ' z hz).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    have d₁ := ((hξ' z hz).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    exact DFunLike.congr_fun (d₀.hasFDerivAt.prodMk d₁.hasFDerivAt).fderiv ds |>.symm
  let K : Set (Feature × Fibre) :=
    range (roundGraphSpatialFeatures G φ u T) ×ˢ closedBall 0 (‖e.toContinuousLinearMap‖*‖ξ‖)
  have hK : IsCompact K :=
    (isCompact_range (roundGraphSpatialFeatures G φ u T).continuous).prod (isCompact_closedBall _ _)
  have hqK : MapsTo q openStrip K := by
    intro z _
    refine ⟨roundGraphSpatialFeatureMap_range_subset G φ u T (mem_range_self (z+(a,0))),?_⟩
    rw [mem_closedBall_zero_iff]
    exact (e.toContinuousLinearMap.le_opNorm (ξ z)).trans
      (mul_le_mul_of_nonneg_left (ξ.norm_coe_le_norm z) (norm_nonneg _))
  exact memLp_fderiv_comp_apply_of_compact_range (roundGraphSpatialAmbient G φ u)
    (contDiff_roundGraphSpatialAmbient G φ u) q openStrip ho ((hχ'.prodMk hξ').of_le (by simp))
    K hK hqK ds 2 hqd

/-- The exact displaced splice has square-integrable longitudinal
velocity. The two unbounded exteriors use their original graphs
rather than any assumed estimate on the new state. -/
theorem memLp_roundGraphSpliceTube_ambient_longitudinal_two
    (u v : HeightGraphStripMap G X Y)
    (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))
    (U : StripProductTransport (heightGraphStripStraightenedMap G X Y φ v))
    (A : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
    (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
      𝓘(ℝ,Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
      (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)
    {δ : ℝ} (hδ : 0 < δ)
    (S : SpatialStripTube Iₛ (M := Target) δ (roundGraphSpatialPlanes G φ u T))
    (R : SpatialStripTube Iₛ (M := Target) δ (roundGraphSpatialPlanes G φ v U))
    (hS : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (hR : R.compactTube = roundGraphSpatialCompactTube G φ v U)
    (eL eR : Fibre ≃L[ℝ] Fibre) (ℓ : ℝ) {planes : Bool → ℝ → Submodule ℝ Fibre}
    (C : SpatialStripTube Iₛ (M := Target) δ planes)
    (hC : EqOn C.tube (chordFlowSplicedTube A (sphereProductForm_isSymplectic D).isNondegenerate
      ψ S R eL eR ℓ) (closedStrip ×ˢ univ))
    (b : StripW1p δ planes 4) (hb : b ∈ C.region)
    (hξ : ContDiffOn ℝ ∞ (C.fullBoundedValue b : Point → Fibre) openStrip)
    (hSmooth : ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap (C.map b)) closedStrip)
    (hL₂ : MemLp (fun w ↦ fderivWithin ℝ (roundGraphSpatialFeatureMap G φ u T)
      closedStrip w ds) 2 ν)
    (hR₂ : MemLp (fun w ↦ fderivWithin ℝ (roundGraphSpatialFeatureMap G φ v U)
      closedStrip w ds) 2 ν) :
    MemLp (fun z ↦ fderiv ℝ (ι ∘ stripMap (C.map b)) z ds) 2 ν := by
  let γ := ι ∘ stripMap (C.map b)
  let ξ := C.fullBoundedValue b
  let f (z : Point) := roundGraphSpatialAmbient G φ u
    (roundGraphSpatialFeatureMap G φ u T (z+(ℓ,0)),eL (ξ z))
  let g (z : Point) := roundGraphSpatialAmbient G φ v
    (roundGraphSpatialFeatureMap G φ v U (z+(-ℓ,0)),eR (ξ z))
  have ho : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hξd : MemLp (fderiv ℝ ξ) 2 ν :=
    MemLp.ae_eq (C.coordinateWeakDerivative_ae_fderiv hδ.le b (hξ.of_le (by simp)))
      (memLp_unweightedStripDerivative_two hδ planes b)
  have hξs : MemLp (fun z ↦ fderiv ℝ ξ z ds) 2 ν :=
    (ContinuousLinearMap.apply ℝ Fibre ds).comp_memLp' hξd
  have hf := memLp_shiftedRoundGraphAmbient_longitudinal G φ u T ℓ eL ξ hξ hξs hL₂
  have hg := memLp_shiftedRoundGraphAmbient_longitudinal G φ v U (-ℓ) eR ξ hξ hξs hR₂
  have hMap (z : Point) (hz : z ∈ closedStrip) : stripMap (C.map b) z = C.tube (z,ξ z) :=
    C.stripMap_eq_tube_fullBoundedValue hb hz
  have hL : EqOn γ f (closedStrip ∩ {z : Point | z.1 < -1}) := by
    intro z hz
    change ι (stripMap (C.map b) z) = _
    rw [hMap z hz.1,hC ⟨hz.1,mem_univ _⟩,chordFlowSplicedTube_left A
      (sphereProductForm_isSymplectic D).isNondegenerate ψ S R eL eR ℓ _ hz.2.le]
    exact (roundGraphSpatialAmbient_eq_tube G φ u T S hS (z+(ℓ,0)) (eL (ξ z))).symm
  have hR' : EqOn γ g (closedStrip ∩ {z : Point | 1 < z.1}) := by
    intro z hz
    change ι (stripMap (C.map b) z) = _
    rw [hMap z hz.1,hC ⟨hz.1,mem_univ _⟩,chordFlowSplicedTube_right A
      (sphereProductForm_isSymplectic D).isNondegenerate ψ S R eL eR ℓ _ hz.2.le,
      show z-(ℓ,0) = z+(-ℓ,0) by rw [sub_eq_add_neg,Prod.neg_mk,neg_zero]]
    exact (roundGraphSpatialAmbient_eq_tube G φ v U R hR (z+(-ℓ,0)) (eR (ξ z))).symm
  let K : Set Point := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hγ : ContDiffOn ℝ ∞ γ closedStrip :=
    (((sphereProductInclusion_contMDiff D).comp_contMDiffOn hSmooth).contDiffOn)
  have hds : ContinuousOn (fun w : Point ↦ fderivWithin ℝ γ closedStrip w ds) closedStrip :=
    (hγ.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)).clm_apply continuousOn_const
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (hds.mono (fun _ hz ↦ hz.2))
  let B := |M|
  have hμ : ν K < (∞ : ℝ≥0∞) :=
    ((Measure.restrict_apply_le _ _) : ν K ≤ volume K).trans_lt hK.measure_lt_top
  have hB := memLp_indicator_const 2 hK.isClosed.measurableSet.nullMeasurableSet B (Or.inr hμ.ne)
  have hReg : ContDiffOn ℝ 1 γ openStrip := (hγ.of_le (by simp)).mono
    (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hMe : AEStronglyMeasurable (fun w : Point ↦ fderiv ℝ γ w ds) ν :=
    ((hReg.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply
      continuousOn_const).aestronglyMeasurable ho.measurableSet
  apply ((hf.norm.add hg.norm).add hB).of_le hMe
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  have hc := stripClosed_mem_nhds hz
  have hi : 0 ≤ K.indicator (fun _ ↦ B) z := by
    by_cases h : z ∈ K
    · rw [indicator_of_mem h]
      exact abs_nonneg _
    · rw [indicator_of_notMem h]
  have hN := add_nonneg (add_nonneg (norm_nonneg (fderiv ℝ f z ds))
    (norm_nonneg (fderiv ℝ g z ds))) hi
  change ‖fderiv ℝ γ z ds‖ ≤ ‖‖fderiv ℝ f z ds‖+‖fderiv ℝ g z ds‖+K.indicator (fun _ ↦ B) z‖
  rw [Real.norm_eq_abs,abs_of_nonneg hN]
  by_cases hl : z.1 < -1
  · have he : γ =ᶠ[𝓝 z] f :=
      Filter.mem_of_superset (inter_mem hc ((isOpen_Iio.preimage continuous_fst).mem_nhds hl))
        (fun _ hw ↦ hL hw)
    rw [he.fderiv_eq]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      (le_add_of_nonneg_right hi)
  · by_cases hr : 1 < z.1
    · have he : γ =ᶠ[𝓝 z] g :=
        Filter.mem_of_superset (inter_mem hc ((isOpen_Ioi.preimage continuous_fst).mem_nhds hr))
          (fun _ hw ↦ hR' hw)
      rw [he.fderiv_eq]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans
        (le_add_of_nonneg_right hi)
    · have hzK : z ∈ K := ⟨⟨le_of_not_gt hl,le_of_not_gt hr⟩,Ioo_subset_Icc_self hz⟩
      rw [indicator_of_mem hzK,← fderivWithin_of_mem_nhds hc]
      exact ((hM z hzK).trans (le_abs_self _)).trans
        (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _)))

end JainFirst.Floer.V4
