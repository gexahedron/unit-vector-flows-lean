module

public import JainFirst.Unconditional.StageGluing.Nonlinear.Interfaces
public import JainFirst.Unconditional.StageGluing.Nonlinear.Estimate.SubBall
public import JainFirst.Floer.V4.PairExistence.SpatialStripUniformValue
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection

/-!
# The framed remainder estimate from the uniform fibre Lipschitz bounds (package N1c)

`framedRemainderEstimate_of_fibreLipschitz : FramedFibreLipschitz G φ → FramedRemainderEstimate G φ`,
exactly on the frozen statements of `Nonlinear/Interfaces.lean`.

Choice of constants, for given `(P, δ, s, a, Λ, r₀)`: `FramedFibreLipschitz` gives a fibre radius
`0 < r ≤ r₀` and a Lipschitz constant `K₀ ≥ 0`; the uniform Sobolev value bound
`SpatialStripTube.exists_uniform_spatialStripTube_value_norm` gives `C > 0` depending only on `δ` and
the fibre and model types (valid for every spatial strip tube with any trace planes). Then
`ρ := r / (2 C)` and `K := 2 K₀ C`. For every framed restored preglue `B` the source ball of radius
`ρ` is mapped by the value reader into the fibre ball of radius `C ρ = r / 2 < r ≤ r₀ ≤ radius`, so it
lies in the coordinate region and the sub-ball estimate applies. The derivative used is the actual
`fderiv ℝ B.nativeChart.sectionMap 0`, and the remainder of the restored equation is that of the
section (the offset `B.offset` cancels).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Nonlinear

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **The estimate at one framed restored preglue.** If the two actual coefficient maps of the
restored preglue `B` are `K₀`-Lipschitz along its retained background on the fibre ball of radius
`r` at every point of the open strip, the value reader of its tube is bounded by `C`, `C ρ < r` and
`r ≤` the retained tube radius, then the literal restored equation of `B` satisfies the remainder
estimate on the ball of radius `ρ` with constant `2 K₀ C`. -/
theorem remainderEstimateAt_of_fibreLipschitz {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
    (B : RestoredPreglue G φ P u v R δ) {ρ r C K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hValue : ‖B.coefficientSection.tube.fullBoundedValue‖ ≤ C) (hρ : C * ρ < r)
    (hr : r ≤ B.coefficientSection.tube.radius)
    (hLipschitz : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r,
      ∀ y ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r,
      ‖mixedStageCompatibleCoreSpatialPrincipal G φ B.auxiliaryAxes
          (FullPhysicalPreglue.core G (B.construction.physical G φ P))
          (P.data s).complexStructure (B.coefficientSection.background z, x) -
        mixedStageCompatibleCoreSpatialPrincipal G φ B.auxiliaryAxes
          (FullPhysicalPreglue.core G (B.construction.physical G φ P))
          (P.data s).complexStructure (B.coefficientSection.background z, y)‖ ≤
        K₀ * ‖x - y‖ ∧
      ‖fiberHadamardFactor (mixedStageCompatibleCoreSpatialZerothResidual G φ
          B.auxiliaryAxes (FullPhysicalPreglue.core G (B.construction.physical G φ P))
          (P.data s).complexStructure) (B.coefficientSection.background z, x) -
        fiberHadamardFactor (mixedStageCompatibleCoreSpatialZerothResidual G φ
          B.auxiliaryAxes (FullPhysicalPreglue.core G (B.construction.physical G φ P))
          (P.data s).complexStructure) (B.coefficientSection.background z, y)‖ ≤
        K₀ * ‖x - y‖) :
    RemainderEstimateAt G φ B ρ (2 * K₀ * C) := by
  obtain ⟨hReg, hQuad⟩ := Estimate.spatialOffsetSection_quadratic_of_subBall
    B.coefficientSection.tube B.coefficientSection.background B.coefficientSection.domain
    B.coefficientSection.domain_open _ _ B.coefficientSection.principal_smooth
    B.coefficientSection.residual_smooth B.coefficientSection.background_mem B.offset hK₀
    hValue hρ hr hLipschitz
  exact ⟨hReg, hQuad⟩

/-- **Package N1c.** The uniform fibre Lipschitz bounds of the two actual coefficient maps of every
framed restored preglue give the framed nonlinear remainder estimate, with `ρ = r / (2 C)` and
`K = 2 K₀ C`, where `(r, K₀)` are the constants of `FramedFibreLipschitz` and `C` is the uniform
Sobolev value bound of the weight `δ`. -/
theorem framedRemainderEstimate_of_fibreLipschitz {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    FramedFibreLipschitz G φ → FramedRemainderEstimate G φ := by
  intro hLip axes ε F aL P δ hw s a Λ r₀ hr₀
  obtain ⟨r, hr, hrr₀, K₀, hK₀, hBound⟩ := hLip P hw s a Λ r₀ hr₀
  obtain ⟨C, hC, hValue⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm
    (E := Dart E → EuclideanSpace ℝ (Fin 2)) (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) δ hw.1.le
  have hρ : C * (r / (2 * C)) < r := by
    rw [← mul_div_assoc, mul_comm (2 : ℝ) C, mul_div_mul_left r 2 hC.ne']
    exact half_lt_self hr
  refine ⟨r / (2 * C), by positivity, 2 * K₀ * C, by positivity, ?_⟩
  intro input middle output u v R B hB
  exact remainderEstimateAt_of_fibreLipschitz G φ B hK₀ (hValue _ _) hρ (hrr₀.trans hB.2.1)
    (hBound input middle output u v R B hB)

end JainFirst.Unconditional.StageGluing.Nonlinear
