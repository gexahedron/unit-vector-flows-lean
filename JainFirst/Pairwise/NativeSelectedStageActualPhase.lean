module

public import JainFirst.Pairwise.NativeSelectedStagePhaseKernel
public import JainFirst.Pairwise.NativeSelectedStageActualShiftDerivative
public import JainFirst.Floer.V4.PairExistence.SpatialStripAveragedSlice
public import JainFirst.Analysis.StripShiftIntegral
public import JainFirst.Native.StripLocalPhaseQuotient
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all Mathlib.Basic.Real.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-! A physical translation phase in the unchanged selected section. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageQuotient

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedTranslation JainFirst.Pairwise.NativeSelectedStageShift

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Maps" => C(Square,Pt)
local notation "Features" => RoundGraphSpatialFeature E
local notation "σ" => sphereProductForm D
local notation "ι" => sphereProductInclusion D
local notation "ds" => ((1,0) : Point)

local instance actualPhaseExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance actualPhaseManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

section Data

variable {G φ}

/-- A compact-open physical phase reads a normalized linear slice of
the very same completed section on a genuine open neighborhood of zero. -/
structure ActualPhase {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (orbit : StripW1p δ C.planes 4) where
  slice : StripW1p δ C.planes 4 →L[ℝ] ℝ
  phase : ℝ → Maps → ℝ
  window : Set (StripW1p δ C.planes 4)
  window_open : IsOpen window
  window_zero : (0 : StripW1p δ C.planes 4) ∈ window
  window_region : window ⊆ C.chart.region
  slice_normalized : slice orbit = 1
  phase_continuous : Continuous (uncurry phase)
  phase_deriv_continuous : Continuous (fun p : ℝ × Maps ↦ deriv (fun a ↦ phase a p.2) p.1)
  phase_zero : phase 0 u.map = 0
  phase_slope : HasDerivAt (fun a ↦ phase a u.map) 1 0
  phase_shift : ∀ a m, phase a m = phase 0 (compactStripShift a m)
  reads_slice : ∀ b ∈ window, phase 0 (C.chart.map b) = slice b

end Data

/-- The finite inverse is exactly the original value reader on all
regional states whose physical maps lie in one compact-open neighborhood. -/
private theorem exists_phase_readout {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (β : Point → ℝ) (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β)
    (hSupp : tsupport β ⊆ Floer.openStrip) (ℓ : Fibre →L[ℝ] ℝ) :
    let slice := (SpatialStripTube.averagedValueFunctional β hβ.continuous hβc ℓ).comp
      C.tube.fullBoundedValue
    ∃ (phase : ℝ → Maps → ℝ) (N : Set (StripW1p δ C.planes 4)),
      IsOpen N ∧ (0 : StripW1p δ C.planes 4) ∈ N ∧ N ⊆ C.chart.region ∧
      Continuous (uncurry phase) ∧
      Continuous (fun p : ℝ × Maps ↦ deriv (fun a ↦ phase a p.2) p.1) ∧
      phase 0 u.map = 0 ∧
      (∀ a m, phase a m = phase 0 (compactStripShift a m)) ∧
      ∀ b ∈ N, phase 0 (C.chart.map b) = slice b := by
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let feature := mixedStageCompatibleCoreSpatialFeatures G axes m C.frame
  let p (z : Point) : Square := (stripParameter z.1,chordParameter z.2)
  obtain ⟨ρ,U,Q,hρ,hU,hFeat,hQ,hQ₀,hRecover⟩ :=
    exists_mixedStageCompatibleCoreSpatialRecovery G φ axes m C.frame (half_pos C.tube.radius_pos)
  obtain ⟨K,hK,hKS,hKQ⟩ := exists_phaseKernel G φ C β hβ hSupp ℓ hρ U hU hFeat Q hQ
  let c : Point → Ambient := ι ∘ stripMap u.map
  let v (f : Maps) : Point → Ambient := ι ∘ stripMap f
  let phase (a : ℝ) (f : Maps) := stripShiftIntegral K ds (v f) a
  have hp : Continuous p :=
    (continuous_stripParameter.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)
  have hv : Continuous (uncurry v) :=
    (sphereProductInclusion_contMDiff D).continuous.comp
      (continuous_eval.comp (continuous_fst.prodMk (hp.comp continuous_snd)))
  have hDiag (z : Point) : K (z,c z) = 0 := by
    have hz : ‖c z - ι (stripMap u.map z)‖ < ρ / 2 := by
      simpa [c] using half_pos hρ
    rw [hKQ z (c z) hz]
    change β z * ℓ (Q (feature (p z),c z - c z)) = 0
    rw [sub_self,hQ₀,map_zero,mul_zero]
  obtain ⟨hCont,hContD,hDeriv⟩ := stripShiftIntegral_hasDerivAt_continuous K
    (hK.of_le (by simp)) hβc hKS ds v hv
  have hZero : phase 0 u.map = 0 := by
    simp only [phase,stripShiftIntegral,zero_smul,add_zero]
    change (∫ z, K (z,c z)) = 0
    simp only [hDiag,integral_zero]
  have hD : Continuous (fun p : ℝ × Maps ↦ deriv (fun a ↦ phase a p.2) p.1) :=
    hContD.congr fun p ↦ (hDeriv p.1 p.2).deriv.symm
  let incl : C(Pt,Ambient) := ⟨ι,(sphereProductInclusion_contMDiff D).continuous⟩
  let O : Set Maps := incl.comp ⁻¹' ball (incl.comp u.map) (ρ / 2)
  have hO : IsOpen O := isOpen_ball.preimage (ContinuousMap.continuous_postcomp incl)
  let N := C.chart.region ∩ C.chart.map ⁻¹' O
  have hN : IsOpen N := C.tube.continuousOn_map.isOpen_inter_preimage C.tube.region_isOpen hO
  have hN₀ : (0 : StripW1p δ C.planes 4) ∈ N := by
    refine ⟨C.tube.zero_mem_region,?_⟩
    change C.chart.map 0 ∈ O
    rw [C.chart_centre.2.1]
    exact mem_ball_self (half_pos hρ)
  refine ⟨phase,N,hN,hN₀,inter_subset_left,hCont,hD,hZero,?_,?_⟩
  · intro a f
    exact stripShiftIntegral_compactStripShift ι K f a
  · intro b hb
    simp only [phase,stripShiftIntegral,zero_smul,add_zero,ContinuousLinearMap.comp_apply,
      SpatialStripTube.averagedValueFunctional_apply]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    have hNear : ‖ι (C.chart.map b (p z)) - ι (u.map (p z))‖ < ρ / 2 := by
      have hh := (ContinuousMap.dist_apply_le_dist
        (f := incl.comp (C.chart.map b)) (g := incl.comp u.map) (p z)).trans_lt (mem_ball.mp hb.2)
      change dist (ι (C.chart.map b (p z))) (ι (u.map (p z))) < ρ / 2 at hh
      simpa only [dist_eq_norm] using hh
    let x := Q (feature (p z),ι (C.chart.map b (p z)) - ι (u.map (p z)))
    have hx : x ∈ ball (0 : Fibre) C.tube.radius :=
      ball_subset_ball (half_le_self C.tube.radius_pos.le) (hRecover (p z) (C.chart.map b (p z))
        (hNear.trans (half_lt_self hρ))).1
    have hy : C.tube.fullBoundedValue b z ∈ ball (0 : Fibre) C.tube.radius := by
      rw [C.tube.fullBoundedValue_apply]
      exact C.tube.value_ball hb.1 _
    have hxTube : C.tube.tube (z,x) = C.chart.map b (p z) := by
      rw [← C.tube.compactTube_pullback,C.compactTube_eq]
      exact (hRecover (p z) (C.chart.map b (p z)) (hNear.trans (half_lt_self hρ))).2
    have hyTube : C.tube.tube (z,C.tube.fullBoundedValue b z) = C.chart.map b (p z) := by
      rw [← C.tube.compactTube_pullback,C.tube.fullBoundedValue_apply,
        ← C.tube.compactValues_pullback b hb.1 z]
      rfl
    have hRead : x = C.tube.fullBoundedValue b z :=
      C.tube.tube_injective z hx hy (hxTube.trans hyTube.symm)
    change K (z,ι (C.chart.map b (p z))) = β z * ℓ (C.tube.fullBoundedValue b z)
    rw [hKQ z _ hNear]
    change β z * ℓ x = _
    rw [hRead]

/-- For every original nonstationary proper-stage strip the actual
physical shifts admit a phase normalized on the retained selected orbit.
No action or derivative on the full weighted space is assumed. -/
theorem exists_actualPhase {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) (hn : u.Nonstationary) :
    Nonempty (ActualPhase (selectedSection G φ P hw hs u) (selectedOrbit G φ P hw hs u)) := by
  let C := selectedSection G φ P hw hs u
  let orbit := selectedOrbit G φ P hw hs u
  obtain ⟨β,hβ,hβc,ℓ,hSupp,_,hNorm⟩ :=
    C.tube.exists_normalized_averagedSlice hw.1.le (selectedOrbit_ne_zero G φ P hw hs u hn)
  let slice := (SpatialStripTube.averagedValueFunctional β hβ.continuous hβc ℓ).comp C.tube.fullBoundedValue
  obtain ⟨phase,N,hN,hN₀,hNR,hCont,hD,hZero,hShift,hRead⟩ :=
    exists_phase_readout G φ C β hβ hβc hSupp ℓ
  let f := selectedShiftLift G φ P hw hs u
  have hf0 : f 0 = 0 := (selectedShiftLift_spec G φ P hw hs u).1
  have hf : ContinuousAt f 0 := (selectedShiftLift_spec G φ P hw hs u).2.1
  have hfN : ∀ᶠ r in 𝓝 (0 : ℝ), f r ∈ N :=
    hf.preimage_mem_nhds (hN.mem_nhds (hf0.symm ▸ hN₀))
  have hEq : (fun r ↦ phase r u.map) =ᶠ[𝓝 (0 : ℝ)] (fun r ↦ slice (f r)) := by
    filter_upwards [hfN,selectedShiftLift_eventually G φ P hw hs u] with r hr hrep
    rw [hShift,hrep.2.1.symm]
    exact hRead (f r) hr
  have hSlope : HasDerivAt (fun r ↦ phase r u.map) 1 0 := by
    have h := slice.hasFDerivAt.comp_hasDerivAt 0 (selectedShiftLift_hasDerivAt G φ P hw hs u)
    have hOne : slice orbit = 1 := hNorm
    rw [hOne] at h
    exact h.congr_of_eventuallyEq hEq
  exact ⟨⟨slice,phase,N,hN,hN₀,hNR,hNorm,hCont,hD,hZero,hSlope,hShift,hRead⟩⟩

end JainFirst.Pairwise.NativeSelectedStageQuotient
