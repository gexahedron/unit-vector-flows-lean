module

public import JainFirst.Floer.V4.PairExistence.SpatialStripFrozenChartCoefficients
public import JainFirst.Floer.V4.PairExistence.CompactSpliceCentreModel
public import JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Exact readback of the four centre-symbol and inverse-frame slots
from the same true displaced tube throughout an open neck patch. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [I.Boundaryless] [CompactSpace M]
  {σ : SmoothTwoForm I M} {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)

/-- The nonlinear coordinate model and the actual fibre frame agree on
an open strip patch. The limiting model therefore measures the centre
linearization and derivative of the actual inverse frame together. -/
theorem spatialSpliceCentreModel_eq_physical
    (C : SpatialStripTube I (M := M) δ P) (A : Floer.StripData (I := I) σ)
    (hσ : σ.IsNondegenerate) (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (J : SmoothAlmostComplexStructure I M)
    (F : Z × E → E) (q : Point → Z) (B : Point → E →L[ℝ] E)
    {U : Set Point} {W : Set Z} (hU : IsOpen U) (hU' : U ⊆ openStrip) (hW : IsOpen W)
    (hq : ContDiffOn ℝ ∞ q U) (hFW : ContDiffOn ℝ ∞ F (W ×ˢ ball 0 C.radius))
    (hF : ∀ z ∈ U, q z ∈ W)
    (hTube : ∀ z ∈ U, ∀ x ∈ ball (0 : E) C.radius,
      F (q z,x) ∈ ψ.target ∧ C.tube (z,x) = chordFlowChartTube A ψ (z.2,F (q z,x)) ∧
      ∀ w : E, chordFlowPulledStructure A hσ (ψ.symm (F (q z,x))) z.2 w =
        J.toEndomorphism (ψ.symm (F (q z,x))) w)
    (hB : ∀ z ∈ U, B z = fiberDerivative F (q z,0))
    (hBinv : ∀ z ∈ U, (B z).IsInvertible) :
    ∀ z ∈ U,
      compactSpliceCentreModel F (J.chartPushforward ψ.toOpenPartialHomeomorph) (q z,fderiv ℝ q z) =
        (C.pairPrincipalInFrame A z 0,
          fderiv ℝ (C.pairZerothResidualInFrame A z) 0,
          (B z).inverse,fderiv ℝ (fun z ↦ (B z).inverse) z) := by
  let T := C.undoHamiltonian A hσ
  let J₀ := J.chartPushforward ψ.toOpenPartialHomeomorph
  have hTs {w : Point} (hw : w ∈ U) {x : E} (hx : x ∈ ball 0 C.radius) :
      T.tube (w,x) = ψ.symm (F (q w,x)) := by
    have hsc : w ∈ closedStrip := Ioo_subset_Icc_self (hU' hw)
    change (C.undoHamiltonian A hσ).tube (w,x) = _
    rw [C.undoHamiltonian_tube A hσ hsc x,(hTube w hw x hx).2.1,chordFlowChartTube,
      chordFlow_trans A hσ,chordFlow_self]
  have hC {z : Point} (hz : z ∈ U) {x : E} (hx : x ∈ ball 0 C.radius) :
      C.pairPrincipalInFrame A z x = compactSplicePrincipal F J₀ ((q z,fderiv ℝ q z),x) ∧
        C.pairZerothResidualInFrame A z x = compactSpliceLowerOrder F J₀ ((q z,fderiv ℝ q z),x) := by
    have hEq : T.coordinateTube ψ =ᶠ[𝓝 (z,x)] fun p ↦ F (q p.1,p.2) := by
      filter_upwards [(hU.prod isOpen_ball).mem_nhds (show (z,x) ∈ U ×ˢ ball 0 C.radius from ⟨hz,hx⟩)] with p hp
      change ψ (T.tube p) = _
      rw [hTs hp.1 hp.2]
      exact ψ.right_inv (hTube p.1 hp.1 p.2 hp.2).1
    have hSource : T.tube (z,x) ∈ ψ.source := by
      rw [hTs hz hx]
      exact ψ.map_target (hTube z hz x hx).1
    have hJ : ∀ w : E, chordFlowPulledStructure A hσ (T.tube (z,x)) z.2 w =
        J.toEndomorphism (T.tube (z,x)) w := by
      rw [hTs hz hx]
      exact (hTube z hz x hx).2.2
    have hAt := (hFW (q z,x) ⟨hF z hz,hx⟩).contDiffAt
      ((hW.prod isOpen_ball).mem_nhds ⟨hF z hz,hx⟩)
    exact C.pairFrozenCoefficients_eq_finiteSplice A hσ J ψ F q (hU' hz) hx hSource hJ
      (hAt.differentiableAt (by simp)) (((hq z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) hEq
  intro z hz
  let b := (q z,fderiv ℝ q z)
  have hx : (0 : E) ∈ ball 0 C.radius := mem_ball_self C.radius_pos
  have hAt := (hFW (q z,0) ⟨hF z hz,hx⟩).contDiffAt
    ((hW.prod isOpen_ball).mem_nhds ⟨hF z hz,hx⟩)
  have hJ : ContDiffAt ℝ ∞ J₀ (F (q z,0)) :=
    ((contDiffOn_partialChartStructure J ψ) _ (hTube z hz 0 hx).1).contDiffAt
      (ψ.open_target.mem_nhds (hTube z hz 0 hx).1)
  have hInv : (fiberDerivative F (q z,0)).IsInvertible := (hB z hz) ▸ hBinv z hz
  have hLower := (contDiffAt_compactSpliceCoefficients F J₀ (b := (b,(0 : E))) hAt hJ hInv).2
  have hK : C.pairZerothResidualInFrame A z =ᶠ[𝓝 (0 : E)]
      fun x ↦ compactSpliceLowerOrder F J₀ (b,x) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with x hx'
    exact (hC hz hx').2
  have hK' : fderiv ℝ (C.pairZerothResidualInFrame A z) 0 =
      fiberDerivative (compactSpliceLowerOrder F J₀) (b,0) :=
    hK.fderiv_eq.trans (hasFDerivAt_fiberDerivative _ (hLower.differentiableAt (by simp))).fderiv
  have hB' : (fun z ↦ (B z).inverse) =ᶠ[𝓝 z] compactSpliceCentreFrame F ∘ q := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact congrArg ContinuousLinearMap.inverse (hB w hw)
  have hG : DifferentiableAt ℝ (compactSpliceCentreFrame F) (q z) := by
    unfold compactSpliceCentreFrame
    have hDeriv : DifferentiableAt ℝ (fun w : Z ↦ fiberDerivative F (w,0)) (q z) :=
      (((hAt.fderiv_right (m := 1) (by simp)).comp (q z)
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt_one).clm_comp
          (differentiableAt_const (c := ContinuousLinearMap.inr ℝ Z E))
    exact hDeriv.clm_inverse_of_completeSpace hInv
  change (compactSplicePrincipal F J₀ (b,0),fiberDerivative (compactSpliceLowerOrder F J₀) (b,0),
    compactSpliceCentreFrame F (q z),(fderiv ℝ (compactSpliceCentreFrame F) (q z)).comp (fderiv ℝ q z)) = _
  exact Prod.ext (hC hz hx).1.symm (Prod.ext hK'.symm
    (Prod.ext (hB'.self_of_nhds).symm
      ((hB'.fderiv_eq).trans (fderiv_comp z hG (((hq z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)))).symm))

end JainFirst.Floer.V4
