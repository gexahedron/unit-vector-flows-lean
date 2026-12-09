module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseKernel
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionOps
public import JainFirst.Floer.V4.PairExistence.SpatialStripAveragedSlice
public import JainFirst.Analysis.StripShiftIntegral
public import JainFirst.Native.StripLocalPhaseQuotient
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Native.BlockF2ClosedCore
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Physical translation phase in the actual fixed-boundary weighted tube

The scalar phase on compactified maps pulls back to an exact bounded
linear functional on a genuine open region of the original nonlinear
chart. Its shift derivative at the strip is one, from the actual physical
translation vector of that completed state. This does not use a smooth
action on the full weighted Sobolev space.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 Native.StripAnalysis JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1,0) : Point)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance mixedStageCobordismRelativeActualPhaseExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "State" => StripW1p δ planes 4
local notation "Maps" => C(Square, M)

/-- The selected phase reads a normalized bounded linear slice in the
very same original weighted physical section. -/
structure MixedStageCobordismRelativeActualPhase
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes) (orbit : State) where
  slice : State →L[ℝ] ℝ
  phase : ℝ → Maps → ℝ
  window : Set State
  window_open : IsOpen window
  window_zero : (0 : State) ∈ window
  window_region : window ⊆ C.S.region
  slice_normalized : slice orbit = 1
  phase_continuous : Continuous (uncurry phase)
  phase_deriv_continuous : Continuous (fun p : ℝ × Maps ↦ deriv (fun a ↦ phase a p.2) p.1)
  phase_zero : phase 0 u.map = 0
  phase_slope : HasDerivAt (fun a ↦ phase a u.map) 1 0
  phase_shift : ∀ a m, phase a m = phase 0 (compactStripShift a m)
  reads_slice : ∀ b ∈ window, phase 0 (C.S.map b) = slice b

/-- The actual weighted tube admits a compactly supported averaged phase
of the literal physical translations. This constructs its normalized
slice from the same raw orbit, rather than identifying a previously
chosen unrelated scalar phase with an arbitrary bounded slice. -/
theorem exists_mixedStageCobordismRelativeActualPhase
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes) (hδ : 0 ≤ δ)
    (orbit : State) (hNe : orbit ≠ 0)
    (hRaw : (orbit.val : Point → E × E × E) =ᵐ[ν]
      stripJet δ (fun z ↦ (F.frame (stripParameter z.1,chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds))) :
    Nonempty (MixedStageCobordismRelativeActualPhase u C orbit) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨ρ,σ,U,Q,hρ,hσ,_,hU,hFeat,hQ,hQ₀,hRecover,hQd⟩ :=
    exists_mixedStageCobordismRelativePhaseCoordinates F T
  obtain ⟨β,hβ,hβc,ℓ,hβS,_,hNorm⟩ := C.S.exists_normalized_averagedSlice hδ hNe
  let slice := (SpatialStripTube.averagedValueFunctional β hβ.continuous hβc ℓ).comp C.S.fullBoundedValue
  obtain ⟨K,hK,hKS,hKQ⟩ := exists_mixedStageCobordismRelativePhaseKernel F u.smooth β hβ hβS ℓ hρ U hU hFeat Q hQ
  let feature := cobordismFixedBoundaryFeature i u.map F.matrix
  let p (z : Point) : Square := (stripParameter z.1,chordParameter z.2)
  let c : Point → W := i ∘ stripMap u.map
  let v (m : Maps) : Point → W := i ∘ stripMap m
  let phase (a : ℝ) (m : Maps) := stripShiftIntegral K ds (v m) a
  have hc : ContDiffOn ℝ ∞ c closedStrip := (i.contMDiff.comp_contMDiffOn u.smooth).contDiffOn
  have hClosedNhd {z : Point} (hz : z ∈ openStrip) : closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ hy ↦ Ioo_subset_Icc_self hy)
  have hp : Continuous p :=
    (Floer.continuous_stripParameter.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)
  have hv : Continuous (uncurry v) :=
    i.contMDiff.continuous.comp (continuous_eval.comp (continuous_fst.prodMk (hp.comp continuous_snd)))
  have hDiag (z : Point) : K (z,c z) = 0 := by
    have hz : ‖c z - i (stripMap u.map z)‖ < ρ / 2 := by simpa [c] using half_pos hρ
    rw [hKQ z (c z) hz]
    change β z * ℓ (Q (feature (p z),c z - c z)) = 0
    rw [sub_self,hQ₀,map_zero,mul_zero]
  let ξ := cobordismFixedBoundary_longitudinalField u.map F.frame
  have hRead := mixedStageCobordismRelative_phaseOrbit_readout F u.smooth C.S orbit hRaw
  have hPhys (z : Point) (hz : z ∈ openStrip) : fderiv ℝ c z ds = F.matrix (p z) (ξ z) := by
    have hu := (u.smooth z (Ioo_subset_Icc_self hz)).contMDiffAt (hClosedNhd hz)
    have he := mfderiv_comp_apply z (i.contMDiff.mdifferentiableAt (by simp))
      (hu.mdifferentiableAt (by simp)) ds
    rw [mfderiv_eq_fderiv] at he
    change fderiv ℝ c z ds = _ at he
    have hx : ξ z = (F.frame (p z)).symm (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds) :=
      cobordismFixedBoundary_longitudinalField_eq_open u.map F.frame hz
    rw [hx,F.matrix_eq,ContinuousLinearEquiv.apply_symm_apply]
    exact he
  have hTS : tsupport K ⊆ (tsupport β) ×ˢ (univ : Set W) :=
    (isClosed_closure.prod isClosed_univ).closure_subset_iff.2
      (support_subset_iff'.2 fun q hq ↦ hKS q.1 q.2 (fun hs ↦ hq ⟨hs,mem_univ _⟩))
  have hId (z : Point) : fderiv ℝ K (z,c z) (-ds,0) = β z * ℓ (C.S.fullBoundedValue orbit z) := by
    by_cases hzS : z ∈ tsupport β
    · have hz := hβS hzS
      let J := fderiv ℝ K (z,c z)
      let w (a : ℝ) := z + a • ds
      have hw₀ : w 0 = z := by simp [w]
      have hw : HasDerivAt w ds 0 := by
        let L := ContinuousLinearMap.toSpanSingleton ℝ ds
        simpa [L,w] using (L.hasFDerivAt.const_add z : HasFDerivAt _ L (0 : ℝ)).hasDerivAt
      have hc₀ := hc.contDiffAt (hClosedNhd hz)
      have hcw := (hc₀.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hw hw₀.symm
      have hK₀ : HasFDerivAt K J (z,c z) := (hK.differentiable (by simp) _).hasFDerivAt
      have hVert := hK₀.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const (0 : ℝ) z).prodMk hcw)
        (Prod.ext rfl (congrArg c hw₀.symm))
      have hd := hK₀.comp_hasDerivAt_of_eq 0 (hw.prodMk hcw) (Prod.ext hw₀.symm (congrArg c hw₀.symm))
      have hconst : (fun a : ℝ ↦ K (w a,c (w a))) = fun _ ↦ 0 := funext fun a ↦ hDiag (w a)
      have hDzero : HasDerivAt (fun a : ℝ ↦ K (w a,c (w a))) 0 0 := by
        rw [hconst]
        exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
      have hJV : J (ds,fderiv ℝ c z ds) = 0 := hd.unique hDzero
      have hJa : J (-ds,0) = J (0,fderiv ℝ c z ds) := by
        have hAdd : (ds,fderiv ℝ c z ds) + (-ds,(0 : W)) = (0,fderiv ℝ c z ds) := by simp
        rw [← hAdd,map_add,hJV,zero_add]
      have hdQ : DifferentiableAt ℝ (fun y : W ↦ Q (feature (p z),y)) 0 := by
        have hp₀ : (feature (p z),(0 : W)) ∈ U ×ˢ ball (0 : W) ρ :=
          ⟨hFeat (mem_range_self (p z)),mem_ball_self hρ⟩
        exact (((hQ.contDiffAt ((hU.prod isOpen_ball).mem_nhds hp₀)).comp (0 : W)
          (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by simp)
      have hQc := hdQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hcw.sub_const (c z)) (by simp [hw₀])
      have hComp := ℓ.hasFDerivAt.comp_hasDerivAt 0 hQc
      have hNorm' : HasDerivAt (fun a : ℝ ↦ ℓ (Q (feature (p z),c (w a) - c z)))
          (ℓ (C.S.fullBoundedValue orbit z)) 0 := by
        rw [hRead hz]
        change HasDerivAt (fun a : ℝ ↦ ℓ (Q (feature (p z),c (w a) - c z))) (ℓ (ξ z)) 0
        change HasDerivAt (fun a : ℝ ↦ ℓ (Q (feature (p z),c (w a) - c z)))
          (ℓ (fderiv ℝ (fun y : W ↦ Q (feature (p z),y)) 0 (fderiv ℝ c z ds))) 0 at hComp
        rw [hPhys z hz,hQd] at hComp
        exact hComp
      have hvnear : ∀ᶠ a in 𝓝 (0 : ℝ), ‖c (w a) - c z‖ < ρ / 2 := by
        have hCw : ContinuousAt (fun a : ℝ ↦ ‖c (w a) - c z‖) 0 :=
          (hcw.continuousAt.sub continuousAt_const).norm
        have h₀ : ‖c (w 0) - c z‖ < ρ / 2 := by simpa [hw₀] using half_pos hρ
        exact hCw (isOpen_Iio.mem_nhds h₀)
      have heq : (fun a ↦ K (z,c (w a))) =ᶠ[𝓝 (0 : ℝ)]
          (fun a ↦ β z * ℓ (Q (feature (p z),c (w a) - c z))) := by
        filter_upwards [hvnear] with a ha
        exact hKQ z (c (w a)) ha
      exact hJa.trans (hVert.unique ((hNorm'.const_mul (β z)).congr_of_eventuallyEq heq))
    · rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hzS (hTS h).1),zero_apply,
        image_eq_zero_of_notMem_tsupport hzS,zero_mul]
  obtain ⟨hCont,hContD,hDeriv⟩ := stripShiftIntegral_hasDerivAt_continuous K
    (hK.of_le (by simp)) hβc hKS ds v hv
  have hzero : phase 0 u.map = 0 := by
    simp only [phase,stripShiftIntegral,zero_smul,add_zero]
    change (∫ z, K (z,c z)) = 0
    simp only [hDiag,integral_zero]
  have hSlope : HasDerivAt (fun a ↦ phase a u.map) 1 0 := by
    have h := hDeriv 0 u.map
    have hOne : (∫ z, fderiv ℝ K (z - (0 : ℝ) • ds, v u.map z) (-ds,0)) = 1 := by
      simp only [zero_smul,sub_zero]
      change (∫ z, fderiv ℝ K (z,c z) (-ds,0)) = 1
      simp_rw [hId]
      exact (SpatialStripTube.averagedValueFunctional_apply β hβ.continuous hβc ℓ _).symm.trans hNorm
    rw [hOne] at h
    exact h
  have hD : Continuous (fun p : ℝ × Maps ↦ deriv (fun a ↦ phase a p.2) p.1) :=
    hContD.congr fun p ↦ (hDeriv p.1 p.2).deriv.symm
  let N := C.S.region ∩ (C.S.fullBoundedValue ⁻¹' ball 0 σ)
  have hN : IsOpen N := C.S.region_isOpen.inter (isOpen_ball.preimage C.S.fullBoundedValue.continuous)
  have hN₀ : (0 : State) ∈ N := by
    refine ⟨C.S.zero_mem_region,?_⟩
    change C.S.fullBoundedValue 0 ∈ ball 0 σ
    rw [map_zero]
    exact mem_ball_self hσ
  refine ⟨⟨slice,phase,N,hN,hN₀,inter_subset_left,hNorm,hCont,hD,hzero,hSlope,?_,?_⟩⟩
  · intro a m
    exact stripShiftIntegral_compactStripShift i K m a
  · intro b hb
    change phase 0 (C.S.map b) = slice b
    simp only [phase,stripShiftIntegral,zero_smul,add_zero,slice,ContinuousLinearMap.comp_apply,
      SpatialStripTube.averagedValueFunctional_apply]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    let y := C.S.fullBoundedValue b z
    have hy : y ∈ ball (0 : E) σ := mem_ball_zero_iff.mpr <|
      ((C.S.fullBoundedValue b).norm_coe_le_norm z).trans_lt (mem_ball_zero_iff.mp hb.2)
    have hm : v (C.S.map b) z = i (T.tube (p z,y)) := by
      change i (C.S.compactTube (p z,C.S.compactValues b (p z))) = _
      rw [C.compactTube_eq,C.S.compactValues_pullback b hb.1 z]
      rfl
    have hInv := hRecover (p z) y hy
    change K (z,v (C.S.map b) z) = β z * ℓ y
    rw [hm,hKQ z _ hInv.1]
    change β z * ℓ (Q (feature (p z),i (T.tube (p z,y)) - i (u.map (p z)))) = _
    rw [hInv.2]

end JainFirst.Pairwise
