module

public import JainFirst.Floer.RoundDiscProductEquatorOffShell
public import JainFirst.Floer.RoundDiscProductTrineEquatorFredholm
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscProductEquatorOffShell
import all JainFirst.Floer.RoundDiscProductTrineEquatorFredholm
import all JainFirst.Floer.RoundTrineDiscOffShellChart
import all JainFirst.Floer.RoundDiscProductLinearization

/-! Attach the actual product Fredholm derivative to the exact finite physical
tube, nonlinear section, and represented smooth states of trine × equator. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 120000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "V₁" => RoundTrineAmbientModel
local notation "V₂" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "Iₚ" => triangleModel.prod (𝓡 2)
local notation "Jₚ" => discProductStructure triangleProductStructure TiltedTorus.sphereStructure
local notation "W(" i ")" => RoundTrineEquatorNativeGraph (q := q) i
local notation "E(" i ")" => roundDiscProductDomainEquiv (p := (q : ℝ≥0∞))
  (roundTrineAmbientPlanes i) roundDiscEquatorNativePlanes
local notation "m(" hq "," d "," a ")" =>
  roundDiscProductMap (RoundTrineDiscOffShellChart.map d) (roundDiscEquatorNativeMap hq a)
local notation "f(" hq "," i "," d ")" =>
  roundDiscProductResidual (roundTrineDiscAmbientResidual hq i (RoundTrineDiscOffShellChart.e d)) roundDiscEquatorNativeResidual

/-- The actual product inverse vertical frame reads both literal factor maps. -/
def roundTrineEquatorNativeFrame (hq : 2 < q) (i : Fin 3) {g : TriangleRotationGroup}
    (d : RoundTrineDiscOffShellChart hq i g) (a : Circle) (x : W(i)) (z : ℂ) :
    TangentSpace Iₚ (m(hq,d,a) x z) ≃L[ℝ] (V₁ × V₂) :=
  roundDiscProductTangentFrame (I := triangleModel) (J := 𝓡 2)
    (d.frame (E(i) x).1 z) (roundDiscEquatorNativeFrame hq a (E(i) x).2 z)

/-- The exact nonlinear product equation is realized on a true dense smooth
core of the same original physical tube, with the actual Fredholm derivative. -/
theorem exists_roundTrineEquatorPhysicalSection (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup)
    (d : RoundTrineDiscOffShellChart hq i g) (a : Circle) :
    ∃ U core : Set W(i),
      IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
      U ⊆ E(i) ⁻¹' (d.U ×ˢ roundDiscEquatorNativeRegion hq) ∧
      core ⊆ E(i) ⁻¹' (d.core ×ˢ roundDiscEquatorNativeCore hq) ∧
      TubularChartRealization (I := Iₚ) closedDisc μ (q : ℝ≥0∞) jet
        (ContinuousLinearMap.id ℝ _) (W(i)).subtypeL (fun _ ↦ (0 : Fin 0 → ℝ)) U core m(hq,d,a) ∧
      ContDiffOn ℝ ∞ f(hq,i,d) U ∧ f(hq,i,d) 0 = 0 ∧
      (∀ x ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) Iₚ ∞ (m(hq,d,a) x) closedDisc ∧
        f(hq,i,d) x =ᵐ[μ] fun z ↦ roundDiscPhysicalResidual
          (m(hq,d,a) x) z (roundTrineEquatorNativeFrame hq i d a x z) Jₚ) ∧
      HasFDerivAt f(hq,i,d) (roundTrineEquatorNativeDerivative (q := q) i) 0 := by
  let E := E(i)
  let A := roundTrineDiscAmbientResidual hq i d.e
  let B := roundDiscEquatorNativeResidual (q := q)
  obtain ⟨hU₂, h0₂, hC₂, hD₂, hT₂⟩ := roundDiscEquatorNative_tubularRealization hq a
  obtain ⟨U, core, hU, h0, hC, hD, hUE, hCE, hT⟩ := exists_roundDiscProduct_tubularRealization
    d.open_U hU₂ d.zero_core h0₂ d.core_subset hC₂ d.core_dense hD₂ d.tube hT₂
  refine ⟨U, core, hU, h0, hC, hD, hUE, hCE, hT, ?_, ?_, ?_,
    roundTrineEquatorNativeResidual_derivative hq i g d⟩
  · exact (roundDiscProductResidual_contDiffOn d.residual_smooth B.contDiff.contDiffOn).mono hUE
  · apply (roundDiscProductResidual_eq_zero A B 0).2
    change A (E 0).1 = 0 ∧ B (E 0).2 = 0
    rw [E.map_zero]
    exact ⟨d.residual_zero, B.map_zero⟩
  · intro x hx
    have hx₀ := hCE hx
    let v := E x
    have hma := d.core_smooth v.1 hx₀.1
    have hmb := roundDiscEquatorNativeCore_smooth hq a hx₀.2
    refine ⟨hma.prodMk hmb, ?_⟩
    have hA := d.residual_physical v.1 hx₀.1
    have hB := roundDiscEquatorNativeResidual_ae_physical hq a hx₀.2
    have hz : ∀ᵐ z ∂μ, z ∈ closedDisc := by
      unfold surfaceMeasure
      exact (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hz ↦ ball_subset_closedBall hz
    filter_upwards [roundDiscProductResidual_ae A B x, hA, hB, hz] with z hres ha hb hclosed
    rw [hres, ha, hb]
    exact (roundDiscProductPhysicalResidual_apply triangleProductStructure TiltedTorus.sphereStructure
      (d.map v.1) (roundDiscEquatorNativeMap hq a v.2) z hclosed (d.frame v.1 z)
      (roundDiscEquatorNativeFrame hq a v.2 z) hma hmb).symm

end JainFirst.NativeInterface.V2
