module

public import JainFirst.Unconditional.ContinuationCoherentCorrections.Framed
public import JainFirst.Unconditional.ContinuationPreglueResidual.Main

/-!
# Original compact and moving families of Newton corrections

Both breaking signs are read from the supplied retained family. The centre
residual is proved by the original preglue theorem and the nonlinear
estimate by the fixed coefficient theorem. Only the original slice inverse
remains a premise. No source, weight, frame or selected member is changed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

section Generic

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {input output : C(ChordInterval, M)} {preglue : ℝ → C(Square, M)}

variable
  (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)

/-- Actual per-breaking construction from the preceding inverse action;
this proposition contains the whole zero conclusion, not supplied zeros. -/
def FramedNewtonConstruction : Prop :=
  ∀ (phase : ∀ R : Ici T.start, framedSource T R →L[ℝ] ℝ)
    (A : FramedSliceInverse T phase), FramedZeroConclusion T phase A

/-- The fixed-coefficient estimate and original residual construct every
zero family in this contract. -/
theorem framedNewtonConstruction (hδ : 0 ≤ δ) (hResidual : ResidualDecay T) :
    FramedNewtonConstruction T :=
  fun phase A ↦ exists_framed_slice_zeros T hδ phase A hResidual

end Generic

section Compact

variable {D : Type} [Fintype D]

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures Fibre Amb)

local instance compactNewtonJetProper : ProperSpace (Feature × (Point →L[ℝ] Feature)) := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Feature × (Point →L[ℝ] Feature))

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Every negative and positive matched breaking of the supplied compact
family admits the actual Newton construction from its retained inverse. -/
def CompactNewtonConstruction
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ input x y w u, FramedNewtonConstruction (T.negative input x y w u).toBreakingFrameFamily) ∧
  (∀ output x y w u, FramedNewtonConstruction (T.positive output x y w u).toBreakingFrameFamily)

/-- The previously proved original compact residuals discharge every
preglue estimate in the construction. -/
theorem compactNewtonConstruction
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp)
    (hδ : 0 ≤ δ) (hResidual : CompactResidualBounds T) : CompactNewtonConstruction T := by
  constructor
  · intro input x y w u
    exact framedNewtonConstruction _ hδ (hResidual.1 input x y w u)
  · intro output x y w u
    exact framedNewtonConstruction _ hδ (hResidual.2 output x y w u)

end Compact

section Moving

variable {D : Type} [Fintype D]

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => (Point × (ℝ × Base))
local notation "Jet" => (Feature × (Point →L[ℝ] Feature))

local instance movingNewtonBaseNormedGroup : NormedAddCommGroup Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingNewtonBaseNormedSpace : NormedSpace ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingNewtonFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance movingNewtonFeatureDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingNewtonJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance movingNewtonJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- The same construction for both directions and both breaking signs of
the given original moving family. -/
def MovingNewtonConstruction
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ input x y w u, FramedNewtonConstruction (T.negative input x y w u).toBreakingFrameFamily) ∧
  (∀ output x y w u, FramedNewtonConstruction (T.positive output x y w u).toBreakingFrameFamily)

/-- No compactness of the moving target or per-neck choice is introduced. -/
theorem movingNewtonConstruction
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp)
    (hδ : 0 ≤ δ) (hResidual : MovingResidualBounds T) : MovingNewtonConstruction T := by
  constructor
  · intro input x y w u
    exact framedNewtonConstruction _ hδ (hResidual.1 input x y w u)
  · intro output x y w u
    exact framedNewtonConstruction _ hδ (hResidual.2 output x y w u)

end Moving

end JainFirst.Unconditional.ContinuationCoherentCorrections
