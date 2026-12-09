module

public import JainFirst.Pairwise.NativeSelectedStageCrossMoments
public import JainFirst.Floer.V4.PairExistence.SpatialStripAveragedSlice
public import JainFirst.Pairwise.NativeSelectedStageActualPhase
public import JainFirst.Floer.V4.PairExistence.SpatialStripMapTopology
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-! Compact physical tests of a retained section come with the actual
ambient kernels, so tests from one chart can be evaluated on another. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageSmooth

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedTranslation JainFirst.Pairwise.NativeSelectedStageShift
open JainFirst.Pairwise.NativeSelectedStageQuotient

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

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

local instance observableKernelExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance observableKernelManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- The averaged linear test of the original weighted representative
is the literal compact ambient kernel integral on a native chart window. -/
theorem exists_regionalPhysicalObservationKernel
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (β : Point → ℝ) (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β)
    (hSupp : tsupport β ⊆ Floer.openStrip) (ℓ : Fibre →L[ℝ] ℝ) :
    ∃ (K : Point × Ambient → ℝ) (N : Set (StripW1p δ C.planes 4)),
      ContDiff ℝ ∞ K ∧ (∀ z y, z ∉ tsupport β → K (z,y) = 0) ∧
      IsOpen N ∧ (0 : StripW1p δ C.planes 4) ∈ N ∧ N ⊆ C.chart.region ∧
      ∀ b ∈ N, stripShiftIntegral K ds (ι ∘ stripMap (C.chart.map b)) 0 =
        ((SpatialStripTube.averagedValueFunctional β hβ.continuous hβc ℓ).comp
          C.tube.fullBoundedValue) b := by
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let feature := mixedStageCompatibleCoreSpatialFeatures G axes m C.frame
  let η : C(Point,Square) := ⟨fun z ↦ (stripParameter z.1,chordParameter z.2),
    (continuous_stripParameter.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)⟩
  obtain ⟨ρ,U,Q,hρ,hU,hFeat,hQ,_,hRecover⟩ :=
    exists_mixedStageCompatibleCoreSpatialRecovery G φ axes m C.frame (half_pos C.tube.radius_pos)
  obtain ⟨K,hK,hKS,hKQ⟩ := exists_phaseKernel G φ C β hβ hSupp ℓ hρ U hU hFeat Q hQ
  let observation (f : Maps) := stripShiftIntegral K ds (ι ∘ stripMap f) 0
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
  have hRead (b : StripW1p δ C.planes 4) (hb : b ∈ N) :
      observation (C.chart.map b) =
        ((SpatialStripTube.averagedValueFunctional β hβ.continuous hβc ℓ).comp
          C.tube.fullBoundedValue) b := by
    simp only [observation,stripShiftIntegral,zero_smul,add_zero,ContinuousLinearMap.comp_apply,
      SpatialStripTube.averagedValueFunctional_apply]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    have hNear : ‖ι (C.chart.map b (η z)) - ι (u.map (η z))‖ < ρ / 2 := by
      have hh := (ContinuousMap.dist_apply_le_dist
        (f := incl.comp (C.chart.map b)) (g := incl.comp u.map) (η z)).trans_lt (mem_ball.mp hb.2)
      change dist (ι (C.chart.map b (η z))) (ι (u.map (η z))) < ρ / 2 at hh
      simpa only [dist_eq_norm] using hh
    let x := Q (feature (η z),ι (C.chart.map b (η z)) - ι (u.map (η z)))
    have hx : x ∈ ball (0 : Fibre) C.tube.radius :=
      ball_subset_ball (half_le_self C.tube.radius_pos.le) (hRecover (η z) (C.chart.map b (η z))
        (hNear.trans (half_lt_self hρ))).1
    have hy : C.tube.fullBoundedValue b z ∈ ball (0 : Fibre) C.tube.radius := by
      rw [C.tube.fullBoundedValue_apply]
      exact C.tube.value_ball hb.1 _
    have hxTube : C.tube.tube (z,x) = C.chart.map b (η z) := by
      rw [← C.tube.compactTube_pullback,C.compactTube_eq]
      exact (hRecover (η z) (C.chart.map b (η z)) (hNear.trans (half_lt_self hρ))).2
    have hyTube : C.tube.tube (z,C.tube.fullBoundedValue b z) = C.chart.map b (η z) := by
      rw [← C.tube.compactTube_pullback,C.tube.fullBoundedValue_apply,
        ← C.tube.compactValues_pullback b hb.1 z]
      rfl
    have hValue : x = C.tube.fullBoundedValue b z :=
      C.tube.tube_injective z hx hy (hxTube.trans hyTube.symm)
    change K (z,ι (C.chart.map b (η z))) = β z * ℓ (C.tube.fullBoundedValue b z)
    rw [hKQ z _ hNear]
    change β z * ℓ x = _
    rw [hValue]
  exact ⟨K,N,hK,hKS,hN,hN₀,inter_subset_left,hRead⟩

/-- The normalized translation phase can be chosen with its literal
smooth ambient kernel, so its values on other shifted charts are smooth. -/
theorem exists_completedPhysicalSection_phase_with_literalKernel
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (hδ : 0 ≤ δ)
    (orbit : StripW1p δ C.planes 4) (hNonzero : orbit ≠ 0)
    (f : ℝ → StripW1p δ C.planes 4) (hf0 : f 0 = 0)
    (hDeriv : HasDerivAt f orbit 0)
    (hLift : ∀ᶠ r in 𝓝 (0 : ℝ), C.chart.map (f r) = compactStripShift r u.map) :
    ∃ (Q : ActualPhase C orbit)
      (K : Point × Ambient → ℝ) (S : Set Point),
      ContDiff ℝ ∞ K ∧ IsCompact S ∧ (∀ z y, z ∉ S → K (z,y) = 0) ∧
      ∀ a f, Q.phase a f = stripShiftIntegral K ds (ι ∘ stripMap f) a := by
  obtain ⟨β,hβ,hβc,ℓ,hSupp,_,hNorm⟩ :=
    C.tube.exists_normalized_averagedSlice hδ hNonzero
  let slice := (SpatialStripTube.averagedValueFunctional β hβ.continuous hβc ℓ).comp C.tube.fullBoundedValue
  obtain ⟨K,N,hK,hKS,hN,hN₀,hNR,hRead⟩ :=
    exists_regionalPhysicalObservationKernel G φ C β hβ hβc hSupp ℓ
  let p (z : Point) : Square := (stripParameter z.1,chordParameter z.2)
  let v (f : Maps) : Point → Ambient := ι ∘ stripMap f
  let phase (a : ℝ) (f : Maps) := stripShiftIntegral K ds (v f) a
  have hp : Continuous p :=
    (continuous_stripParameter.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)
  have hv : Continuous (uncurry v) :=
    (sphereProductInclusion_contMDiff D).continuous.comp
      (continuous_eval.comp (continuous_fst.prodMk (hp.comp continuous_snd)))
  obtain ⟨hCont,hContD,hDerivPhase⟩ := stripShiftIntegral_hasDerivAt_continuous K
    (hK.of_le (by simp)) hβc hKS ds v hv
  have hD : Continuous (fun p : ℝ × Maps ↦ deriv (fun a ↦ phase a p.2) p.1) :=
    hContD.congr fun p ↦ (hDerivPhase p.1 p.2).deriv.symm
  have hZero : phase 0 u.map = 0 := by
    have H := hRead 0 hN₀
    rw [C.chart_centre.2.1] at H
    exact H.trans (map_zero slice)
  have hShift : ∀ a f, phase a f = phase 0 (compactStripShift a f) :=
    fun a f ↦ stripShiftIntegral_compactStripShift ι K f a
  have hf : ContinuousAt f 0 := hDeriv.continuousAt
  have hfN : ∀ᶠ r in 𝓝 (0 : ℝ), f r ∈ N :=
    hf.preimage_mem_nhds (hN.mem_nhds (hf0.symm ▸ hN₀))
  have hEq : (fun r ↦ phase r u.map) =ᶠ[𝓝 (0 : ℝ)] (fun r ↦ slice (f r)) := by
    filter_upwards [hfN,hLift] with r hr hrep
    rw [hShift,hrep.symm]
    exact hRead (f r) hr
  have hSlope : HasDerivAt (fun r ↦ phase r u.map) 1 0 := by
    have h := slice.hasFDerivAt.comp_hasDerivAt 0 hDeriv
    have hOne : slice orbit = 1 := hNorm
    rw [hOne] at h
    exact h.congr_of_eventuallyEq hEq
  exact ⟨⟨slice,phase,N,hN,hN₀,hNR,hNorm,hCont,hD,hZero,hSlope,hShift,hRead⟩,
    K,tsupport β,hK,hβc,hKS,fun _ _ ↦ rfl⟩

/-- The normalized translation phase can be chosen with its literal
smooth ambient kernel, so its values on other shifted charts are smooth. -/
theorem exists_actualPhase_with_literalKernel {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) (hn : u.Nonstationary) :
    let C := selectedSection G φ P hw hs u
    ∃ (Q : ActualPhase C (selectedOrbit G φ P hw hs u))
      (K : Point × Ambient → ℝ) (S : Set Point),
      ContDiff ℝ ∞ K ∧ IsCompact S ∧ (∀ z y, z ∉ S → K (z,y) = 0) ∧
      ∀ a f, Q.phase a f = stripShiftIntegral K ds (ι ∘ stripMap f) a := by
  let C := selectedSection G φ P hw hs u
  exact exists_completedPhysicalSection_phase_with_literalKernel G φ C hw.1.le
    (selectedOrbit G φ P hw hs u) (selectedOrbit_ne_zero G φ P hw hs u hn)
    (selectedShiftLift G φ P hw hs u) (selectedShiftLift_spec G φ P hw hs u).1
    (selectedShiftLift_hasDerivAt G φ P hw hs u)
    ((selectedShiftLift_eventually G φ P hw hs u).mono fun _ h ↦ h.2.1)

end JainFirst.Pairwise.NativeSelectedStageSmooth

/-- info: 'JainFirst.Pairwise.NativeSelectedStageSmooth.exists_regionalPhysicalObservationKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageSmooth.exists_regionalPhysicalObservationKernel


/-- info: 'JainFirst.Pairwise.NativeSelectedStageSmooth.exists_actualPhase_with_literalKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageSmooth.exists_actualPhase_with_literalKernel


/-- info: 'JainFirst.Pairwise.NativeSelectedStageSmooth.exists_completedPhysicalSection_phase_with_literalKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageSmooth.exists_completedPhysicalSection_phase_with_literalKernel
