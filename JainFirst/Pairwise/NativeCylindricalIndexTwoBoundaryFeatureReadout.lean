module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySplice
public import JainFirst.Pairwise.CobordismFixedBoundaryCompactTube
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
public import JainFirst.Pairwise.CobordismFixedBoundaryRetraction

/-!
# Original cylindrical feature readouts in one common Darboux chart

The retained original compact tube already has a globally smooth ambient
feature readout. A genuine ambient retraction reads it in the chosen
Darboux chart. The target need not be compact: only the relevant feature
sets are later compactified. Every admissible physical displacement of
the ORIGINAL tube is retained, and its actual fibre derivatives are read
without replacing the tube or its weight.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.FeatureReadout

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  (i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W)
  (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
  (u : C(Square,M)) (F : C(Square,E →L[ℝ] W))
  (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)

local notation "Features" => CobordismFixedBoundaryFeatures E W

/-- The actual original smooth tube read through a genuine ambient
retraction and the fixed common chart. -/
def readout (ν : W → M) : Features × E → E :=
  ψ ∘ ν ∘ T.smoothReadout

/-- The exact domain where the original ambient readout is retractable
and lies in the same Darboux chart. -/
def domain (ν : W → M) (O : Set W) : Set (Features × E) :=
  T.smoothReadout ⁻¹' (O ∩ ν ⁻¹' ψ.source)

/-- One genuine retraction supplies a jointly smooth finite-feature
readout of the original tube. No compact ambient, tube shrink, new
physical section, end weight or independent chart-compatibility premise
is added. -/
theorem exists_original_chart_feature_readout :
    ∃ (O : Set W) (ν : W → M), IsOpen O ∧ range i ⊆ O ∧
      ContMDiffOn 𝓘(ℝ,W) I ∞ ν O ∧ (∀ x, ν (i x) = x) ∧
      IsOpen (domain i j₀ j₁ u F T ψ ν O) ∧
      ContDiffOn ℝ ∞ (readout i j₀ j₁ u F T ψ ν) (domain i j₀ j₁ u F T ψ ν O) ∧
      (∀ q v, v ∈ ball (0 : E) T.radius →
        readout i j₀ j₁ u F T ψ ν (cobordismFixedBoundaryFeature i u F q,v) = ψ (T.tube (q,v))) ∧
      ∀ q v, v ∈ ball (0 : E) T.radius → T.tube (q,v) ∈ ψ.source →
        (cobordismFixedBoundaryFeature i u F q,v) ∈ domain i j₀ j₁ u F T ψ ν O := by
  let _ : Nonempty M := ⟨u (chordStart,chordStart)⟩
  obtain ⟨O,hO,hiO,_,ν,hν,hLeft⟩ :=
    i.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let U := O ∩ ν ⁻¹' ψ.source
  have hU : IsOpen U := hν.continuousOn.isOpen_inter_preimage hO ψ.open_source
  have hDomain : IsOpen (domain i j₀ j₁ u F T ψ ν O) :=
    hU.preimage T.readout_smooth.continuous
  have hMap : ContMDiffOn 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ (ψ ∘ ν) U :=
    ψ.contMDiffOn.comp (hν.mono inter_subset_left) (fun _ hx ↦ hx.2)
  have hSmooth : ContDiffOn ℝ ∞ (readout i j₀ j₁ u F T ψ ν)
      (domain i j₀ j₁ u F T ψ ν O) :=
    (hMap.comp T.readout_smooth.contMDiff.contMDiffOn (fun _ hx ↦ hx)).contDiffOn
  have hExact (q : Square) (v : E) (hv : v ∈ ball 0 T.radius) :
      readout i j₀ j₁ u F T ψ ν (cobordismFixedBoundaryFeature i u F q,v) = ψ (T.tube (q,v)) := by
    change ψ (ν (T.smoothReadout (cobordismFixedBoundaryFeature i u F q,v))) = _
    rw [← T.exact_readout q v hv,hLeft]
  refine ⟨O,ν,hO,hiO,hν,hLeft,hDomain,hSmooth,hExact,?_⟩
  intro q v hv hSource
  change T.smoothReadout (cobordismFixedBoundaryFeature i u F q,v) ∈ U
  rw [← T.exact_readout q v hv]
  refine ⟨hiO (mem_range_self _),?_⟩
  change ν (i (T.tube (q,v))) ∈ ψ.source
  rw [hLeft]
  exact hSource

/-- Exact fibre-derivative readback on the same original full tube ball.
No differentiability of the compactified strip coordinate at its ends is
needed: only the true physical fibre is differentiated. -/
theorem chartFeature_fibreDerivative_eq
    (ν : W → M) (hLeft : ∀ x, ν (i x) = x) (q : Square)
    {x : E} (hx : x ∈ ball (0 : E) T.radius) :
    fderiv ℝ (fun v ↦ readout i j₀ j₁ u F T ψ ν (cobordismFixedBoundaryFeature i u F q,v)) x =
      fderiv ℝ (fun v ↦ ψ (T.tube (q,v))) x := by
  have hEq : (fun v ↦ readout i j₀ j₁ u F T ψ ν (cobordismFixedBoundaryFeature i u F q,v)) =ᶠ[𝓝 x]
      fun v ↦ ψ (T.tube (q,v)) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with v hv
    change ψ (ν (T.smoothReadout (cobordismFixedBoundaryFeature i u F q,v))) = _
    rw [← T.exact_readout q v hv,hLeft]
  exact hEq.fderiv_eq

/-- The derivative of the actual finite-feature readout at an original
centre is the computed common-chart differential of the original physical
frame. This also applies at a compactified end face: no end-coordinate
smoothness or independently supplied Jacobian is assumed. -/
theorem chartFeature_fibreDerivative_atCenter
    (ν : W → M) (hLeft : ∀ x, ν (i x) = x) (O : Set W)
    (hOpen : IsOpen (domain i j₀ j₁ u F T ψ ν O))
    (hSmooth : ContDiffOn ℝ ∞ (readout i j₀ j₁ u F T ψ ν)
      (domain i j₀ j₁ u F T ψ ν O))
    (q : Square) (hDomain : (cobordismFixedBoundaryFeature i u F q,0) ∈ domain i j₀ j₁ u F T ψ ν O)
    (e : ∀ q, E ≃L[ℝ] TangentSpace I (u q))
    (hFrame : ∀ q a, F q a = mfderiv I 𝓘(ℝ,W) i (u q) (e q a))
    (hx : u q ∈ ψ.source) (a : E) :
    fiberDerivative (readout i j₀ j₁ u F T ψ ν) (cobordismFixedBoundaryFeature i u F q,0) a =
      partialChartFrame ψ (u q) hx (e q a) := by
  have h0 : (0 : E) ∈ ball 0 T.radius := mem_ball_self T.radius_pos
  have hReadD := ((hSmooth _ hDomain).contDiffAt (hOpen.mem_nhds hDomain)).differentiableAt (by simp)
  have hFiber := (hasFDerivAt_fiberDerivative (readout i j₀ j₁ u F T ψ ν) hReadD).fderiv
  have hEq := chartFeature_fibreDerivative_eq i j₀ j₁ u F T ψ ν hLeft q h0
  have hTarget : T.tube (q,0) ∈ ψ.source := by rw [T.center_eq]; exact hx
  have hTube := (T.fiber_smooth q _ h0).contMDiffAt (isOpen_ball.mem_nhds h0)
  have hChart := (ψ.contMDiffOn _ hTarget).contMDiffAt (ψ.open_source.mem_nhds hTarget)
  have hComp := mfderiv_comp_apply (0 : E) (hChart.mdifferentiableAt (by simp))
    (hTube.mdifferentiableAt (by simp)) a
  rw [mfderiv_eq_fderiv] at hComp
  have hNative : (mfderiv 𝓘(ℝ,E) I (fun v ↦ T.tube (q,v)) 0 a : E) = e q a :=
    (T.fiberFrame_apply q 0 h0 a).symm.trans (T.fiberFrame_atCenter e hFrame q h0 a)
  rw [hNative,T.center_eq] at hComp
  erw [← partialChartFrame_toContinuousLinearMap ψ (u q) hx] at hComp
  exact (DFunLike.congr_fun (hFiber.symm.trans hEq) a).trans hComp

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.FeatureReadout
