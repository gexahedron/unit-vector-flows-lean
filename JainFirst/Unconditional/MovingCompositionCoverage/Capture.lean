module

public import JainFirst.Unconditional.MovingCompositionCoverage.Correction
public import JainFirst.Unconditional.MovingCompositionCoverage.Nearby

/-! At every sufficiently accurate centre there is an actual corrected state, and it represents all native strips sufficiently close in the uniform metric. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.MovingCompositionCoverage

open ContinuationNearbyCoordinates

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingTraces

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}


theorem uniform_capture
    (A : FixedCoefficients incl F) (δ : ℝ) (hδ : 0 ≤ δ) (hIncl : Isometry incl)
    {r : ℝ} (hr : 0 < r) (hle : r ≤ A.radius)
    (hActual : ∀ a ∈ A.featureSet, ∃ x : M, A.readout (a, 0) = incl x ∧
        ∃ e : X ≃L[ℝ] TangentSpace I x,
          fiberDerivative A.readout (a, 0) =
            (mfderiv I 𝓘(ℝ, Amb) incl x).comp e.toContinuousLinearMap)
    {B : ℝ} (hB : 0 < B) :
    ∃ d > (0 : ℝ), ∃ b > (0 : ℝ), ∃ ν > (0 : ℝ),
      ∀ {K : ContinuationData form} {lower upper : ChordInterval → Set M}
        {lowerBrane upperBrane : ChordInterval → BraneData I M}
        {input output : C(ChordInterval, M)} {centre : C(Square,M)}
        (Ws : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
        (e : StripW1p δ Ws.planes 4 ≃L[ℝ] StripLp (E := X) 4),
        e.toContinuousLinearMap = fderiv ℝ Ws.sectionMap 0 →
        ‖e.symm.toContinuousLinearMap‖ ≤ B → 2 * B * ‖Ws.sectionMap 0‖ ≤ b →
        (∀ s, ∀ w ∈ ball (0 : X) r,
          Ws.tube.tube ((s,0),w) ∈ lower (stripParameter s) ↔ w ∈ Ws.planes false s) →
        (∀ s, ∀ w ∈ ball (0 : X) r,
          Ws.tube.tube ((s,1),w) ∈ upper (stripParameter s) ↔ w ∈ Ws.planes true s) →
        ∃ x, SmallCorrection Ws B b ν x ∧
          ∀ v : ContinuationStrip K lower upper input output,
            MemLp (stripJet δ (fun z : Point ↦
              incl (stripMap v.map z) - incl (stripMap centre z))) 4 μ →
            dist v.map centre < d → Ws.tube.map x = v.map := by
  obtain ⟨b,hb,ν,hν,hcorr⟩ := uniform_correction (form := form) A hδ hB
  obtain ⟨η,hη,C,hC,hnear⟩ := moving_nearby_zero (form := form) A δ hδ hIncl hr hle hActual
  refine ⟨min η (ν / C),lt_min hη (div_pos hν hC),b,hb,ν,hν,?_⟩
  intro K l u L₀ L₁ i o p S e he hQ h0 hlo hhi
  obtain ⟨x,hx⟩ := hcorr S e he hQ h0
  refine ⟨x,hx,?_⟩
  intro v hj hd
  obtain ⟨y,hy,hm,hz,hbound⟩ := hnear S hlo hhi v hj (lt_min_iff.mp hd).1
  have hb' : C * dist v.map p < ν := (lt_div_iff₀' hC).mp (lt_min_iff.mp hd).2
  have heq := hx.2.2.2.2 y hy hz (.inr (hbound.trans hb'.le))
  exact heq ▸ hm

end JainFirst.Unconditional.MovingCompositionCoverage
