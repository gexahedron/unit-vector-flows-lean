module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Interfaces
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback.Tube
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Native.StripAnalysis.CoordinateChangeEstimates
import all JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.BlockF2ActualEndCoefficients
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow
import all JainFirst.Floer.V4.PairExistence.RoundReference
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Package C1: zeroth-order readback off a zero (`ZerothReadbackWithResidual`)

`zerothReadbackWithResidual` proves the frozen statement `ZerothReadbackWithResidual G φ`
(`Retained/Interfaces.lean`) with no further hypothesis: the published identity
`fderiv_mixedStageCompatibleCoreSpatialZerothResidual_eq_endChart`
(`Pairwise/MixedStageCompatibleCoreSpatialZerothEnd.lean`) without its zero-residual hypothesis,
with the exact correction `(fderiv ℝ (fun x ↦ (chartFibreFDeriv Φ z x).inverse) 0).flip r`.

Route: the public `fderiv_mixedStageCompatibleCoreSpatialZerothResidual_eq_pair` (no zero
hypothesis) identifies the left side with the fibre derivative of the perturbed tube residual;
`Readback.fderiv_spatialTube_pairZerothResidual_at_frozenRoundPoint_add` (`Readback/Tube.lean`)
reads it as the chart coefficient of the Hamiltonian-undone coordinate tube plus the correction;
the chart coefficient is then identified with the rotation-chart pullback exactly as in the
published proof (the germ of the fibre Jacobian is the rotation chart transition and the germ of
the centre is the straightened core).
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripChartZerothOrder)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 512

/-- **Package C1.** The zeroth-order readback of the actual mixed-stage coefficient holds at every
open-strip point in the chart where the selected structure is round, whether or not the centre
solves the equation there: the fibre derivative of the zeroth-order coefficient is the chart
coefficient pulled back by the rotation chart transition plus the exact correction
`v ↦ (∂ₓ (∂ₓΦ(z,x))⁻¹ v)(r)`, `r` the chart Cauchy–Riemann residual at `(z, 0)` of the coordinate
tube `Φ` of the Hamiltonian-undone tube. -/
theorem zerothReadbackWithResidual {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : ZerothReadbackWithResidual G φ := by
  intro axes stage u T A hH δ S hK ψ U hU hSource Wr hW hRound z hz hz₀ b hb K H Φ
  let S₀ := S.undoHamiltonian A
    (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E)))
  let K₀ := fun w : ℝ × ℝ ↦ chartFibreFDeriv Φ w 0
  let P₀ := (potentialProductStructure (Dart E)).chartPushforward ψ.toOpenPartialHomeomorph
  let w₀ := fun w : ℝ × ℝ ↦ Φ (w, 0)
  let w := ψ ∘ stripMap (u.straightened axes)
  let corr := (fderiv ℝ (fun x : Dart E → EuclideanSpace ℝ (Fin 2) ↦
      (chartFibreFDeriv Φ z x).inverse) 0).flip (spatialChartCRResidual Φ P₀ (1, 0) (0, 1) z 0)
  have hN : ∀ᶠ p in 𝓝 z, p ∈ U ∩ Floer.openStrip :=
    (hU.inter (isOpen_Ioo.preimage continuous_snd)).mem_nhds hz
  have hCentre {p : ℝ × ℝ} (hp : p ∈ Floer.openStrip) :
      S₀.tube (p, 0) = stripMap (u.straightened axes) p :=
    (mixedStageCompatibleCore_undoHamiltonian_centre_frame G φ axes u T hH S hK
      (Ioo_subset_Icc_self hp)).1
  have hψ : S₀.tube (z, 0) ∈ ψ.source := (hCentre hz.2).symm ▸ hSource z hz
  have hGerm : K₀ =ᶠ[𝓝 z] K :=
    hN.mono fun _ hp ↦ mixedStageCompatibleCore_chartFibreFDeriv_undoHamiltonian_eq G φ axes u T
      hH S hK ψ hp.2 (hSource _ hp)
  have hValue : w₀ =ᶠ[𝓝 z] w :=
    hN.mono fun _ hp ↦ congrArg (fun p : Dart E → UnitSphere ↦ ψ p) (hCentre hp.2)
  rw [fderiv_mixedStageCompatibleCoreSpatialZerothResidual_eq_pair G φ axes u T hH S hK hz.2 hb]
  have h := Readback.fderiv_spatialTube_pairZerothResidual_at_frozenRoundPoint_add S A axes
    (mixedStageCompatibleCore_chordVectorField axes hH) ψ hz.2 hW hRound hz₀ hψ
  change _ = stripPullbackZerothOrder K H (P₀ ∘ w) (stripChartZerothOrder P₀ w) z + corr
  rw [h]
  have hmain : stripPullbackZerothOrder K₀ (fun p ↦ (K₀ p).inverse) (P₀ ∘ w₀)
      (stripChartZerothOrder P₀ w₀) z =
      stripPullbackZerothOrder K H (P₀ ∘ w) (stripChartZerothOrder P₀ w) z := by
    simp only [stripPullbackZerothOrder, stripFibreCRCorrection, stripChartZerothOrder,
      Function.comp_apply, hGerm.eq_of_nhds, hGerm.fderiv_eq,
      hValue.eq_of_nhds, hValue.fderivWithin_eq_of_nhds, H]
  exact congrArg (· + corr) hmain

end JainFirst.Unconditional.StageGluing.RightInverse.Retained
