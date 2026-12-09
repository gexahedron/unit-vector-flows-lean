module

public import JainFirst.Unconditional.ContinuationFiniteEnergy.FramedEnergy
public import JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueComponents
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper

/-! Finite energy for both signs of the original compact continuation
breaking frames.  The centre estimate and ambient normalization are
proved internally from the original end data and actual embedding. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationFiniteEnergy

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable {D : Type} [Fintype D]

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures Fibre Amb)

local instance compactEnergyJetProper : ProperSpace (Feature × (Point →L[ℝ] Feature)) := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Feature × (Point →L[ℝ] Feature))

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every smooth physical solution in the unchanged negative compact
frame has finite original continuation energy.  The centre is the literal
negative preglue, and is not assumed to be a solution. -/
theorem negativeCompact_finiteEnergy
    {input : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord Pm L₀m L₁m}
    {C : ChordFlowCoordinates Pm L₀m L₁m x.val V}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip Pm x y}
    (T : NegativeCompactFrames lowerBrane upperBrane δ C w u)
    (hδ : 0 < δ) (hRates : BreakingRateSuppliers Pm Pp L₀m L₁m L₀p L₁p δ)
    (hLevels : ContinuationChordEnds.LimitLevelsComplete K lower upper Pm Pp L₀m L₁m L₀p L₁p)
    (hm : NegativeExactCollar K lower upper Pm L₀m L₁m)
    (hp : PositiveExactCollar K lower upper Pp L₀p L₁p)
    (R : ℝ) (hR : T.start ≤ R)
    (b : StripW1p δ (T.frames R hR).planes 4) (hb : b ∈ (T.frames R hR).tube.region)
    (hSmooth : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞
      (stripMap ((T.frames R hR).tube.map b)) Floer.closedStrip)
    (hEquation : ∀ z ∈ Floer.openStrip,
      mfderiv 𝓘(ℝ, Point) (sphereProductModel D)
        (stripMap ((T.frames R hR).tube.map b)) z (1, 0) +
        K.complexStructure.tangentEndomorphism (z, stripMap ((T.frames R hR).tube.map b) z)
          (continuationTimeDerivative K ((T.frames R hR).tube.map b) z) = 0) :
    IntegrableOn (continuationDensity K ((T.frames R hR).tube.map b)) Floer.openStrip := by
  exact framedSection_finiteEnergy_of_exactEnds (T.frames R hR) hm.coefficients hp.coefficients
    hδ b hb hSmooth hEquation
    (negativePreglue_longitudinal_memLp_two_of_rates hδ.le hRates hLevels hm hp C w u
      (T.preglue_at.at_length R hR) (cobordismFixedBoundary_sphereProductInclusion D)
      (cobordismFixedBoundary_sphereProductInclusion D).contMDiff)

/-- The corresponding statement for every original positive compact
breaking and every state in its full retained coordinate region. -/
theorem positiveCompact_finiteEnergy
    {output : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord Pp L₀p L₁p}
    {C : ChordFlowCoordinates Pp L₀p L₁p x.val V}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip Pp y x}
    (T : PositiveCompactFrames lowerBrane upperBrane δ C w u)
    (hδ : 0 < δ) (hRates : BreakingRateSuppliers Pm Pp L₀m L₁m L₀p L₁p δ)
    (hLevels : ContinuationChordEnds.LimitLevelsComplete K lower upper Pm Pp L₀m L₁m L₀p L₁p)
    (hm : NegativeExactCollar K lower upper Pm L₀m L₁m)
    (hp : PositiveExactCollar K lower upper Pp L₀p L₁p)
    (R : ℝ) (hR : T.start ≤ R)
    (b : StripW1p δ (T.frames R hR).planes 4) (hb : b ∈ (T.frames R hR).tube.region)
    (hSmooth : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞
      (stripMap ((T.frames R hR).tube.map b)) Floer.closedStrip)
    (hEquation : ∀ z ∈ Floer.openStrip,
      mfderiv 𝓘(ℝ, Point) (sphereProductModel D)
        (stripMap ((T.frames R hR).tube.map b)) z (1, 0) +
        K.complexStructure.tangentEndomorphism (z, stripMap ((T.frames R hR).tube.map b) z)
          (continuationTimeDerivative K ((T.frames R hR).tube.map b) z) = 0) :
    IntegrableOn (continuationDensity K ((T.frames R hR).tube.map b)) Floer.openStrip := by
  exact framedSection_finiteEnergy_of_exactEnds (T.frames R hR) hm.coefficients hp.coefficients
    hδ b hb hSmooth hEquation
    (positivePreglue_longitudinal_memLp_two_of_rates hδ.le hRates hLevels hm hp C w u
      (T.preglue_at.at_length R hR) (cobordismFixedBoundary_sphereProductInclusion D)
      (cobordismFixedBoundary_sphereProductInclusion D).contMDiff)

variable {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Finite energy on the full retained regions of both original compact
breaking families, with recovery inputs about the very same physical map. -/
def CompactFiniteEnergy
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ input x y w u R (hR : (T.negative input x y w u).start ≤ R),
    let S := (T.negative input x y w u).frames R hR
    ∀ (b : StripW1p δ S.planes 4), b ∈ S.tube.region →
      ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞
        (stripMap (S.tube.map b)) Floer.closedStrip →
      (∀ z ∈ Floer.openStrip,
        mfderiv 𝓘(ℝ, Point) (sphereProductModel D) (stripMap (S.tube.map b)) z (1, 0) +
          K.complexStructure.tangentEndomorphism (z, stripMap (S.tube.map b) z)
            (continuationTimeDerivative K (S.tube.map b) z) = 0) →
      IntegrableOn (continuationDensity K (S.tube.map b)) Floer.openStrip) ∧
  (∀ output x y w u R (hR : (T.positive output x y w u).start ≤ R),
    let S := (T.positive output x y w u).frames R hR
    ∀ (b : StripW1p δ S.planes 4), b ∈ S.tube.region →
      ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞
        (stripMap (S.tube.map b)) Floer.closedStrip →
      (∀ z ∈ Floer.openStrip,
        mfderiv 𝓘(ℝ, Point) (sphereProductModel D) (stripMap (S.tube.map b)) z (1, 0) +
          K.complexStructure.tangentEndomorphism (z, stripMap (S.tube.map b) z)
            (continuationTimeDerivative K (S.tube.map b) z) = 0) →
      IntegrableOn (continuationDensity K (S.tube.map b)) Floer.openStrip)

/-- Original rate suppliers, complete original chord limits and the exact
end collars prove the complete compact-family energy property. -/
theorem compactFiniteEnergy
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp)
    (hδ : 0 < δ) (hRates : BreakingRateSuppliers Pm Pp L₀m L₁m L₀p L₁p δ)
    (hLevels : ContinuationChordEnds.LimitLevelsComplete K lower upper Pm Pp L₀m L₁m L₀p L₁p)
    (hm : NegativeExactCollar K lower upper Pm L₀m L₁m)
    (hp : PositiveExactCollar K lower upper Pp L₀p L₁p) :
    CompactFiniteEnergy T := by
  constructor
  · intro input x y w u R hR
    dsimp only
    intro b hb hSmooth hEquation
    exact negativeCompact_finiteEnergy (T.negative input x y w u) hδ hRates hLevels hm hp
      R hR b hb hSmooth hEquation
  · intro output x y w u R hR
    dsimp only
    intro b hb hSmooth hEquation
    exact positiveCompact_finiteEnergy (T.positive output x y w u) hδ hRates hLevels hm hp
      R hR b hb hSmooth hEquation

end JainFirst.Unconditional.ContinuationFiniteEnergy
