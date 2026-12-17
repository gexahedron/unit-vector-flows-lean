module

public import JainFirst.Pairwise.CobordismFixedBoundaryActualPrincipal
public import JainFirst.Analysis.SpatialChartHamiltonianDifferential
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# Vanishing of the actual zero-H end potential

The zero-section value and the entire vertical derivative of the
same tube are constant along the compactified chord face. Equality
of the mixed derivatives implies vanishing of the linearized
zeroth-order residual, despite time dependence of both the tube and
the true almost complex structure off the centre.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise

open Floer
open Floer.V4 (stripTransportMidpoint fiberDerivative hasFDerivAt_fiberDerivative contDiffOn_spatialAmbientStructure)
open JainFirst.Analysis
open NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

local notation "Feature" => (CobordismFixedBoundaryFeatures E W)

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- The actual native linearization has zero limiting potential at
each time of a constant zero-H end. The auxiliary smoothing of the
native tube is allowed to be time-dependent. -/
theorem cobordismFixedBoundary_limitZerothResidual_fderiv_zero
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (positive : Bool) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ τ, u (side positive, τ) = u (side positive, mid))
    (hF : ∀ τ, F.matrix (side positive, τ) = F.matrix (side positive, mid)) :
    fderiv ℝ (fun v : E ↦ C.zerothResidual (cobordismFixedBoundary_limitBackground i u F positive t, v)) 0 = 0 := by
  let Λ := T.smoothReadout
  let a := u (side positive, mid)
  let M₀ := F.matrix (side positive, mid)
  let Q (s : ℝ) : Square := (side positive, chordParameter s)
  let χ (z : Point) : Feature := (z.2, i a, M₀)
  let Φ (p : Point × E) := Λ (χ p.1, p.2)
  let H (p : Point × E) := cobordismFixedBoundary_globalReadout Λ (χ p.1, p.2)
  let z : Point := (0, t)
  let D := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : Point →L[ℝ] W × (E →L[ℝ] W))
  have hχ : ContDiff ℝ ∞ χ := contDiff_snd.prodMk contDiff_const
  have hΦ : ContDiff ℝ ∞ Φ :=
    T.readout_smooth.comp ((hχ.comp contDiff_fst).prodMk contDiff_snd)
  have hFeature (w : Point) (hw : w ∈ closedStrip) :
      cobordismFixedBoundaryFeature i u F.matrix (Q w.2) = χ w :=
    Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one hw))
      (Prod.ext (congrArg i (hu _)) (hF _))
  have hVert (w : Point) (v : E) :
      chartFibreFDeriv Φ w v = fiberDerivative Λ (χ w, v) := by
    change fderiv ℝ (fun x : E ↦ Λ (χ w, x)) v = _
    exact (hasFDerivAt_fiberDerivative Λ (p := (χ w, v))
      (T.readout_smooth.differentiable (by simp) _)).fderiv
  have hBase (v : E) (w : Point) :
      chartBaseFDeriv Φ z v w = cobordismFixedBoundary_horizontal Λ
        (cobordismFixedBoundary_limitBackground i u F positive t, v) w := by
    have hD : HasFDerivAt χ D z := hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _)
    have h := (T.readout_smooth.differentiable (by simp) (χ z, v)).hasFDerivAt.comp z
      (hD.prodMk (hasFDerivAt_const v z))
    exact DFunLike.congr_fun h.fderiv w
  have hValue (w : Point) (hw : w ∈ closedStrip) : Φ (w, 0) = i a := by
    have he := (T.exact_readout (Q w.2) 0 (mem_ball_self T.radius_pos)).symm
    rw [T.center_eq, hFeature w hw, hu _] at he
    exact he
  have hVert₀ (w : Point) (hw : w ∈ closedStrip) : chartFibreFDeriv Φ w 0 = M₀ := by
    rw [hVert, ← hFeature w hw, T.center_deriv, hF]
  have hw : closedStrip ∈ 𝓝 z := mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds ht)
    (fun p hp ↦ Ioo_subset_Icc_self hp)
  have hBase₀ : chartBaseFDeriv Φ z 0 = 0 := by
    have he : (fun w : Point ↦ Φ (w, 0)) =ᶠ[𝓝 z] (fun _ ↦ i a) := by
      filter_upwards [hw] with w hw
      exact hValue w hw
    unfold chartBaseFDeriv
    rw [he.fderiv_eq, fderiv_const_apply]
  have hMix : fderiv ℝ (fun w : Point ↦ chartFibreFDeriv Φ w 0) z = 0 := by
    have he : (fun w : Point ↦ chartFibreFDeriv Φ w 0) =ᶠ[𝓝 z] (fun _ ↦ M₀) := by
      filter_upwards [hw] with w hw
      exact hVert₀ w hw
    rw [he.fderiv_eq, fderiv_const_apply]
  have hDom : (χ z, (0 : E)) ∈ cobordismFixedBoundary_readoutDomain Λ := by
    rw [← hFeature z (Ioo_subset_Icc_self ht)]
    exact T.readout_deriv_injective (Q t) 0 (mem_ball_self T.radius_pos)
  have hH : DifferentiableAt ℝ (fun v ↦ H (z, v)) 0 := by
    have H₀ := ((contDiffOn_cobordismFixedBoundary_globalReadout T.readout_smooth) _ hDom).contDiffAt
      ((isOpen_cobordismFixedBoundary_readoutDomain T.readout_smooth).mem_nhds hDom)
    exact (H₀.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hJ : DifferentiableAt ℝ (fun w ↦ C.J (t, w)) (Φ (z, 0)) := by
    have h : (t, Φ (z, 0)) ∈ (univ : Set ℝ) ×ˢ C.O :=
      ⟨mem_univ _, by rw [hValue z (Ioo_subset_Icc_self ht)]; exact C.ambientInclusion (mem_range_self _)⟩
    have hJ₀ := (contDiffOn_spatialAmbientStructure i C.normalize A.complexStructure C.O_open i.contMDiff
      C.normalize_smooth _ h).contDiffAt ((isOpen_univ.prod C.O_open).mem_nhds h)
    exact (hJ₀.comp (Φ (z, 0)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hZero : spatialChartPerturbedCRResidual Φ (fun w v ↦ C.J (w.2, v))
      (fun _ _ ↦ 0) ds dt z 0 = 0 := by
    rw [spatialChartPerturbedCRResidual, hBase₀]
    simp only [zero_apply, sub_zero, _root_.map_zero, add_zero]
  have hFun : (fun v : E ↦ C.zerothResidual (cobordismFixedBoundary_limitBackground i u F positive t, v)) =
      fun v ↦ H (z, v) (spatialChartPerturbedCRResidual Φ (fun w y ↦ C.J (w.2, y))
        (fun _ _ ↦ 0) ds dt z v) := by
    funext v
    rw [C.zerothResidual_eq]
    change cobordismFixedBoundary_zerothResidual Λ C.J _ = _
    unfold cobordismFixedBoundary_zerothResidual spatialChartPerturbedCRResidual
    rw [sub_zero, hBase v ds, hBase v dt]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  rw [hFun]
  have h := fderiv_spatialChartPerturbedCRResidual_in_frame (H := H) (hΦ.contDiffAt.of_le (by simp))
    hJ (differentiableAt_const (c := (0 : W))) hH ds dt hZero v
  simpa [hBase₀, hMix, fderiv_const_apply] using h

end JainFirst.Pairwise
