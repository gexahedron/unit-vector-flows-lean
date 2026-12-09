module

public import JainFirst.Unconditional.ContinuationFiniteEnergy.FramedEnergy
public import JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueComponents
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper

/-! Finite energy for both signs of the original moving continuation
breaking frames.  The full ambient embedding retains the planar and every
sphere component.  The original forward/backward choice and all source
data remain fixed. -/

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
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => (Point × (ℝ × Base))
local notation "Jet" => (Feature × (Point →L[ℝ] Feature))

local instance movingEnergyBaseNormedGroup : NormedAddCommGroup Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingEnergyBaseNormedSpace : NormedSpace ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingEnergyFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance movingEnergyFeatureDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingEnergyJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance movingEnergyJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every smooth physical solution in the original negative moving frame
has finite continuation energy in the full original target. -/
theorem negativeMoving_finiteEnergy
    {input : C(ChordInterval, Target)} {x y : HamiltonianChord Pm L₀m L₁m}
    {C : ChordFlowCoordinates Pm L₀m L₁m x.val V}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip Pm x y}
    (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u)
    (hδ : 0 < δ) (hRates : BreakingRateSuppliers Pm Pp L₀m L₁m L₀p L₁p δ)
    (hLevels : ContinuationChordEnds.LimitLevelsComplete K lower upper Pm Pp L₀m L₁m L₀p L₁p)
    (hm : NegativeExactCollar K lower upper Pm L₀m L₁m)
    (hp : PositiveExactCollar K lower upper Pp L₀p L₁p)
    (R : ℝ) (hR : T.start ≤ R)
    (b : StripW1p δ (T.frames R hR).planes 4) (hb : b ∈ (T.frames R hR).tube.region)
    (hSmooth : ContMDiffOn 𝓘(ℝ, Point) IM ∞
      (stripMap ((T.frames R hR).tube.map b)) Floer.closedStrip)
    (hEquation : ∀ z ∈ Floer.openStrip,
      mfderiv 𝓘(ℝ, Point) IM (stripMap ((T.frames R hR).tube.map b)) z (1, 0) +
        K.complexStructure.tangentEndomorphism (z, stripMap ((T.frames R hR).tube.map b) z)
          (continuationTimeDerivative K ((T.frames R hR).tube.map b) z) = 0) :
    IntegrableOn (continuationDensity K ((T.frames R hR).tube.map b)) Floer.openStrip := by
  exact framedSection_finiteEnergy_of_exactEnds (T.frames R hR) hm.coefficients hp.coefficients
    hδ b hb hSmooth hEquation
    (negativePreglue_longitudinal_memLp_two_of_rates hδ.le hRates hLevels hm hp C w u
      (T.preglue_at.at_length R hR) (cobordismFixedBoundary_fullAmbientInclusion D)
      (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff)

/-- The corresponding statement for an original positive moving frame;
the same theorem covers both original moving directions. -/
theorem positiveMoving_finiteEnergy
    {output : C(ChordInterval, Target)} {x y : HamiltonianChord Pp L₀p L₁p}
    {C : ChordFlowCoordinates Pp L₀p L₁p x.val V}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip Pp y x}
    (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u)
    (hδ : 0 < δ) (hRates : BreakingRateSuppliers Pm Pp L₀m L₁m L₀p L₁p δ)
    (hLevels : ContinuationChordEnds.LimitLevelsComplete K lower upper Pm Pp L₀m L₁m L₀p L₁p)
    (hm : NegativeExactCollar K lower upper Pm L₀m L₁m)
    (hp : PositiveExactCollar K lower upper Pp L₀p L₁p)
    (R : ℝ) (hR : T.start ≤ R)
    (b : StripW1p δ (T.frames R hR).planes 4) (hb : b ∈ (T.frames R hR).tube.region)
    (hSmooth : ContMDiffOn 𝓘(ℝ, Point) IM ∞
      (stripMap ((T.frames R hR).tube.map b)) Floer.closedStrip)
    (hEquation : ∀ z ∈ Floer.openStrip,
      mfderiv 𝓘(ℝ, Point) IM (stripMap ((T.frames R hR).tube.map b)) z (1, 0) +
        K.complexStructure.tangentEndomorphism (z, stripMap ((T.frames R hR).tube.map b) z)
          (continuationTimeDerivative K ((T.frames R hR).tube.map b) z) = 0) :
    IntegrableOn (continuationDensity K ((T.frames R hR).tube.map b)) Floer.openStrip := by
  exact framedSection_finiteEnergy_of_exactEnds (T.frames R hR) hm.coefficients hp.coefficients
    hδ b hb hSmooth hEquation
    (positivePreglue_longitudinal_memLp_two_of_rates hδ.le hRates hLevels hm hp C w u
      (T.preglue_at.at_length R hR) (cobordismFixedBoundary_fullAmbientInclusion D)
      (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff)

variable {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Finite energy on both original moving breaking families, retaining
the same direction, frame at each neck, full endpoints and coordinate region. -/
def MovingFiniteEnergy
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ input x y w u R (hR : (T.negative input x y w u).start ≤ R),
    let S := (T.negative input x y w u).frames R hR
    ∀ (b : StripW1p δ S.planes 4), b ∈ S.tube.region →
      ContMDiffOn 𝓘(ℝ, Point) IM ∞ (stripMap (S.tube.map b)) Floer.closedStrip →
      (∀ z ∈ Floer.openStrip,
        mfderiv 𝓘(ℝ, Point) IM (stripMap (S.tube.map b)) z (1, 0) +
          K.complexStructure.tangentEndomorphism (z, stripMap (S.tube.map b) z)
            (continuationTimeDerivative K (S.tube.map b) z) = 0) →
      IntegrableOn (continuationDensity K (S.tube.map b)) Floer.openStrip) ∧
  (∀ output x y w u R (hR : (T.positive output x y w u).start ≤ R),
    let S := (T.positive output x y w u).frames R hR
    ∀ (b : StripW1p δ S.planes 4), b ∈ S.tube.region →
      ContMDiffOn 𝓘(ℝ, Point) IM ∞ (stripMap (S.tube.map b)) Floer.closedStrip →
      (∀ z ∈ Floer.openStrip,
        mfderiv 𝓘(ℝ, Point) IM (stripMap (S.tube.map b)) z (1, 0) +
          K.complexStructure.tangentEndomorphism (z, stripMap (S.tube.map b) z)
            (continuationTimeDerivative K (S.tube.map b) z) = 0) →
      IntegrableOn (continuationDensity K (S.tube.map b)) Floer.openStrip)

/-- Both moving directions use the same original rate, chord and exact
collar facts; no compactness of the entire moving target is required. -/
theorem movingFiniteEnergy
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp)
    (hδ : 0 < δ) (hRates : BreakingRateSuppliers Pm Pp L₀m L₁m L₀p L₁p δ)
    (hLevels : ContinuationChordEnds.LimitLevelsComplete K lower upper Pm Pp L₀m L₁m L₀p L₁p)
    (hm : NegativeExactCollar K lower upper Pm L₀m L₁m)
    (hp : PositiveExactCollar K lower upper Pp L₀p L₁p) :
    MovingFiniteEnergy T := by
  constructor
  · intro input x y w u R hR
    dsimp only
    intro b hb hSmooth hEquation
    exact negativeMoving_finiteEnergy (T.negative input x y w u) hδ hRates hLevels hm hp
      R hR b hb hSmooth hEquation
  · intro output x y w u R hR
    dsimp only
    intro b hb hSmooth hEquation
    exact positiveMoving_finiteEnergy (T.positive output x y w u) hδ hRates hLevels hm hp
      R hR b hb hSmooth hEquation

end JainFirst.Unconditional.ContinuationFiniteEnergy
