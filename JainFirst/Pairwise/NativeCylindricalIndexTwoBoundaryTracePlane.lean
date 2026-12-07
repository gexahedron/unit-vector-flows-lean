module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTraceChart
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryFeatureReadout
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionData
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition

/-!
# Literal original cylindrical trace planes after common-chart readout

This attaches the actual chart derivative to the exact comap planes of
both original selected compact component tubes. It also exposes the
original nonlinear side condition in those very coordinates. No tube,
brane, weight or parameter is replaced by a linear model.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000

local notation "Square" => (ChordInterval × ChordInterval)

def traceEdgePoint (b : Bool) (s : ℝ) : Square :=
  (stripParameter s, if b then chordFinish else chordStart)

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (inc : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W)
  (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
  (u : C(Square,M)) (F : CobordismFixedBoundaryAmbientFrame inc u)
  (T : CobordismFixedBoundaryCompactTube inc j₀ j₁ u F.matrix)
  (h₀ : ∀ t, u (t,chordStart) ∈ range j₀) (h₁ : ∀ t, u (t,chordFinish) ∈ range j₁)

local notation "planes" => cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁
local notation "L" b => (match b with | true => range j₁ | false => range j₀)
local notation "f" => cobordismFixedBoundaryFeature inc u F.matrix

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [I.Boundaryless] [IsManifold I ∞ M]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The selected original component tube really preserves the curved side
for every displacement in its actual trace plane and original fibre ball. -/
theorem original_compactTube_mem_trace (b : Bool) (s : ℝ) (x : E)
    (hx : x ∈ planes b s) (hr : x ∈ ball (0 : E) T.radius) :
    T.tube ((traceEdgePoint b s),x) ∈ L b := by
  cases b
  · let q := (stripParameter s,chordStart)
    let p := (h₀ (stripParameter s)).choose
    have hp : j₀ p = u q := (h₀ _).choose_spec
    change F.frame q x ∈ (mfderiv I₀ I j₀ p).range at hx
    obtain ⟨v,hv⟩ := hx
    change T.tube (q,x) ∈ range j₀
    apply T.lower_exact _ _ hr p hp
    refine ⟨v,?_⟩
    rw [F.matrix_eq,← hp,mfderiv_comp p (inc.contMDiff.mdifferentiableAt (by simp))
      (j₀.contMDiff.mdifferentiableAt (by simp))]
    exact congrArg (mfderiv I 𝓘(ℝ,W) inc (j₀ p)) hv.symm
  · let q := (stripParameter s,chordFinish)
    let p := (h₁ (stripParameter s)).choose
    have hp : j₁ p = u q := (h₁ _).choose_spec
    change F.frame q x ∈ (mfderiv I₁ I j₁ p).range at hx
    obtain ⟨v,hv⟩ := hx
    change T.tube (q,x) ∈ range j₁
    apply T.upper_exact _ _ hr p hp
    refine ⟨v,?_⟩
    rw [F.matrix_eq,← hp,mfderiv_comp p (inc.contMDiff.mdifferentiableAt (by simp))
      (j₁.contMDiff.mdifferentiableAt (by simp))]
    exact congrArg (mfderiv I 𝓘(ℝ,W) inc (j₁ p)) hv.symm

omit [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The literal original trace plane is the full inverse image of the
same common Darboux plane under the actual finite readout derivative. -/
theorem original_featureJacobian_mem_flat_iff
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (B : Bool → Submodule ℝ E) (hFlat : ∀ b, ψ.toOpenPartialHomeomorph.IsImage (L b) (B b))
    (ν : W → M) (hLeft : ∀ x, ν (inc x) = x) (O : Set W)
    (hOpen : IsOpen (FeatureReadout.domain inc j₀ j₁ u F.matrix T ψ ν O))
    (hSmooth : ContDiffOn ℝ ∞ (FeatureReadout.readout inc j₀ j₁ u F.matrix T ψ ν)
      (FeatureReadout.domain inc j₀ j₁ u F.matrix T ψ ν O))
    (b : Bool) (s : ℝ) (hSrc : u ((traceEdgePoint b s)) ∈ ψ.source)
    (hDom : (f ((traceEdgePoint b s)),0) ∈ FeatureReadout.domain inc j₀ j₁ u F.matrix T ψ ν O)
    (x : E) :
    fiberDerivative (FeatureReadout.readout inc j₀ j₁ u F.matrix T ψ ν) (f ((traceEdgePoint b s)),0) x ∈ B b ↔
      x ∈ planes b s := by
  have hd := FeatureReadout.chartFeature_fibreDerivative_atCenter inc j₀ j₁ u
    F.matrix T ψ ν hLeft O hOpen hSmooth ((traceEdgePoint b s)) hDom F.frame F.matrix_eq hSrc x
  rw [hd]
  cases b
  · let q := (stripParameter s,chordStart)
    let p := (h₀ (stripParameter s)).choose
    have hp : j₀ p = u q := (h₀ _).choose_spec
    have hpψ : j₀ p ∈ ψ.source := hp.symm ▸ hSrc
    have h := chart_frame_mem_plane_iff_original_trace j₀ ψ (B false) (hFlat false) p hpψ (F.frame q x)
    change partialChartFrame ψ (u q) hSrc (F.frame q x) ∈ B false ↔
      F.frame q x ∈ (mfderiv I₀ I j₀ p).range
    simp only [← ContinuousLinearEquiv.coe_coe, partialChartFrame_toContinuousLinearMap] at h ⊢
    rw [hp] at h
    exact h
  · let q := (stripParameter s,chordFinish)
    let p := (h₁ (stripParameter s)).choose
    have hp : j₁ p = u q := (h₁ _).choose_spec
    have hpψ : j₁ p ∈ ψ.source := hp.symm ▸ hSrc
    have h := chart_frame_mem_plane_iff_original_trace j₁ ψ (B true) (hFlat true) p hpψ (F.frame q x)
    change partialChartFrame ψ (u q) hSrc (F.frame q x) ∈ B true ↔
      F.frame q x ∈ (mfderiv I₁ I j₁ p).range
    simp only [← ContinuousLinearEquiv.coe_coe, partialChartFrame_toContinuousLinearMap] at h ⊢
    rw [hp] at h
    exact h

omit [I.Boundaryless] [I₀.Boundaryless] [I₁.Boundaryless]
  [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The selected original completed δ spatial section is the SAME compact
tube in physical coordinates. Its actual fibre Jacobian, including at a
closed edge, is the finite-feature Jacobian in the common chart. There
is no differentiability-in-s assumption at the compactified source edge. -/
theorem original_weightedTube_chartFibre_exact
    {form : SmoothTwoForm I M} (A : StripData form) {δ : ℝ}
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (R : CobordismFixedBoundaryFeatures E W × E → E)
    (hExact : ∀ q x, x ∈ ball (0 : E) T.radius → R (f q,x) = ψ (T.tube (q,x)))
    (z : ℝ × ℝ) {x : E} (hx : x ∈ ball (0 : E) T.radius)
    (hDiff : DifferentiableAt ℝ R (f (stripParameter z.1,chordParameter z.2),x)) :
    chartFibreFDeriv (C.S.coordinateTube ψ) z x =
      fiberDerivative R (f (stripParameter z.1,chordParameter z.2),x) := by
  let q := (stripParameter z.1,chordParameter z.2)
  have he : (fun y ↦ C.S.coordinateTube ψ (z,y)) =ᶠ[𝓝 x] fun y ↦ R (f q,y) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    change ψ (C.S.tube (z,y)) = R (f q,y)
    rw [← C.S.compactTube_pullback,C.compactTube_eq]
    exact (hExact q y hy).symm
  exact he.fderiv_eq.trans (hasFDerivAt_fiberDerivative R hDiff).fderiv


omit [I.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The selected completed tube's actual centre-fibre derivative pulls
the common stationary Darboux plane back to exactly the original curved
trace field, including at the closed time edges. The proof uses the
chosen weighted section's centre frame, not an independently chosen
tangent-plane gauge. -/
theorem original_weightedTube_chartFibre_mem_flat
    {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (B : Bool → Submodule ℝ E) (hFlat : ∀ b, ψ.toOpenPartialHomeomorph.IsImage (L b) (B b))
    (b : Bool) (s : ℝ)
    (hSrc : C.S.tube ((s,if b then (1 : ℝ) else 0),0) ∈ ψ.source) (x : E) :
    chartFibreFDeriv (C.S.coordinateTube ψ) (s,if b then (1 : ℝ) else 0) 0 x ∈ B b ↔
      x ∈ planes b s := by
  let z : ℝ × ℝ := (s,if b then (1 : ℝ) else 0)
  have hz : z ∈ closedStrip := by cases b <;> norm_num [closedStrip,z]
  have h0 : (0 : E) ∈ ball 0 C.S.radius := mem_ball_self C.S.radius_pos
  have hCut : (stripParameter z.1,chordParameter z.2) = (traceEdgePoint b s) := by
    have h₀ : chordParameter 0 = chordStart := projIcc_of_mem _ chordStart.property
    have h₁ : chordParameter 1 = chordFinish := projIcc_of_mem _ chordFinish.property
    cases b
    · change (stripParameter s, chordParameter 0) = (stripParameter s, chordStart)
      rw [h₀]
    · change (stripParameter s, chordParameter 1) = (stripParameter s, chordFinish)
      rw [h₁]
  have hc : C.S.tube (z,0) = u ((traceEdgePoint b s)) := by
    rw [← C.S.compactTube_pullback,C.compactTube_eq,T.center_eq,hCut]
  have hSrc' : u ((traceEdgePoint b s)) ∈ ψ.source := hc ▸ hSrc
  have hj : chartFibreFDeriv (C.S.coordinateTube ψ) z 0 x =
      partialChartFrame ψ (u ((traceEdgePoint b s))) hSrc' (F.frame ((traceEdgePoint b s)) x) := by
    have hh := DFunLike.congr_fun (C.S.hasFDerivAt_coordinateTube_fibre ψ hz h0 hSrc).fderiv x
    simp only [SpatialStripTube.coordinateTubeFibreEquiv] at hh
    change chartFibreFDeriv (C.S.coordinateTube ψ) z 0 x =
      partialChartFrame ψ (C.S.tube (z,0)) hSrc ((C.S.tube_frame z 0 h0).symm x) at hh
    have hF := C.centreFrame z x h0
    rw [hCut] at hF
    rw [hh]
    simp only [← ContinuousLinearEquiv.coe_coe, partialChartFrame_toContinuousLinearMap]
    exact congrArg₂ (fun (y : M) (v : E) ↦
      mfderiv I 𝓘(ℝ,E) ψ y (show TangentSpace I y from v)) hc hF
  rw [hj]
  cases b
  · let q := (stripParameter s,chordStart)
    let p := (h₀ (stripParameter s)).choose
    have hp : j₀ p = u q := (h₀ _).choose_spec
    have hpψ : j₀ p ∈ ψ.source := hp.symm ▸ hSrc'
    have h := chart_frame_mem_plane_iff_original_trace j₀ ψ (B false) (hFlat false) p hpψ (F.frame q x)
    change partialChartFrame ψ (u q) hSrc' (F.frame q x) ∈ B false ↔
      F.frame q x ∈ (mfderiv I₀ I j₀ p).range
    simp only [← ContinuousLinearEquiv.coe_coe, partialChartFrame_toContinuousLinearMap] at h ⊢
    rw [hp] at h
    exact h
  · let q := (stripParameter s,chordFinish)
    let p := (h₁ (stripParameter s)).choose
    have hp : j₁ p = u q := (h₁ _).choose_spec
    have hpψ : j₁ p ∈ ψ.source := hp.symm ▸ hSrc'
    have h := chart_frame_mem_plane_iff_original_trace j₁ ψ (B true) (hFlat true) p hpψ (F.frame q x)
    change partialChartFrame ψ (u q) hSrc' (F.frame q x) ∈ B true ↔
      F.frame q x ∈ (mfderiv I₁ I j₁ p).range
    simp only [← ContinuousLinearEquiv.coe_coe, partialChartFrame_toContinuousLinearMap] at h ⊢
    rw [hp] at h
    exact h

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.original_compactTube_mem_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.original_compactTube_mem_trace

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.original_featureJacobian_mem_flat_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.original_featureJacobian_mem_flat_iff

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.original_weightedTube_chartFibre_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.original_weightedTube_chartFibre_exact

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.original_weightedTube_chartFibre_mem_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.original_weightedTube_chartFibre_mem_flat
