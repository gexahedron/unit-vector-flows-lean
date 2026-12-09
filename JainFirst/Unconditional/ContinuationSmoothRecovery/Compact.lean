module

public import JainFirst.Unconditional.ContinuationSmoothRecovery.Interfaces
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Boundary
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper

/-!
# Smooth recovery for the retained compact breaking families

Every regional zero of every supplied negative or positive retained family
recovers the same smooth physical map, with its original boundary tracks and
full chord limits. The geometry is that of the prescribed fixed branes.
The final adapter obtains that geometry from the existing nondegenerate end
presentation used by each of the paper's eight compact continuation classes.
No native centre, solution smoothness, or new choice of frames is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationSmoothRecovery

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ

section Compact

variable {D : Type} [Fintype D]

local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Amb" => D → Vec3
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre Amb
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

/-- The retained compact coefficient jet is finite dimensional. -/
local instance compactRecoveryJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Every original regional zero, in both breaking directions and at every
retained neck length, gives a smooth physical map with the original tracks
and complete chord limits. The retained families themselves are inputs. -/
def CompactSmoothRecovery
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ
      Pm Pp L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ (input : C(ChordInterval, D → UnitSphere)) (x y : HamiltonianChord Pm L₀m L₁m)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip Pm x y),
    FamilySmoothRecovery (T.negative input x y w u).toNegativeBreakingFrames.toBreakingFrameFamily) ∧
  (∀ (output : C(ChordInterval, D → UnitSphere)) (x y : HamiltonianChord Pp L₀p L₁p)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip Pp y x),
    FamilySmoothRecovery (T.positive output x y w u).toPositiveBreakingFrames.toBreakingFrameFamily)

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The fixed original Lagrangian geometry supplies recovery for any
retained compact breaking families, without changing their thresholds,
tubes, weights, sections, maps or states. -/
theorem compactSmoothRecovery
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ
      Pm Pp L₀m L₁m L₀p L₁p Cm Cp)
    (hδ : 0 ≤ δ) (hω : form.IsNondegenerate)
    (j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere))
    (j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))
    (hj₀ : hω.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hLower : ∀ s : ℝ, lower (stripParameter s) = range j₀)
    (hUpper : ∀ s : ℝ, upper (stripParameter s) = range j₁) :
    CompactSmoothRecovery T := by
  constructor
  · intro input x y w u R hR b hb hZero
    let B := T.negative input x y w u
    exact
      { smooth := (B.frames R hR).zero_smooth_closedStrip_fixed hδ hb hZero
          hω j₀ j₁ hj₀ hj₁ hLower hUpper
        boundary := B.toNegativeBreakingFrames.full_boundary R hR hb
        ends := (B.frames R hR).full_ends b
        limits := (B.frames R hR).full_chord_limits b }
  · intro output x y w u R hR b hb hZero
    let B := T.positive output x y w u
    exact
      { smooth := (B.frames R hR).zero_smooth_closedStrip_fixed hδ hb hZero
          hω j₀ j₁ hj₀ hj₁ hLower hUpper
        boundary := B.toPositiveBreakingFrames.full_boundary R hR hb
        ends := (B.frames R hR).full_ends b
        limits := (B.frames R hR).full_chord_limits b }

end Compact

section NondegenerateEnd

variable {E : Type} [Fintype E]

local notation "Mₛ" => Dart E → UnitSphere
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)

/-- The existing nondegenerate end presentation already carries every
fixed-boundary geometric premise. Thus the paper's compact retained families
need only the original nonnegative weight, with no further analytic input. -/
theorem compactSmoothRecovery_of_nondegenerateEnd
    {K : ContinuationData σ} {A Pm Pp : StripData σ}
    {L₀ L₁ : Set Mₛ} {δ : ℝ}
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
    {Cm : ∀ x : HamiltonianChord Pm L₀ L₁, ChordFlowCoordinates Pm L₀ L₁ x.val Wm}
    {Cp : ∀ x : HamiltonianChord Pp L₀ L₁, ChordFlowCoordinates Pp L₀ L₁ x.val Wp}
    (frame : NondegenerateEnd A L₀ L₁)
    (T : RetainedCompactBreakingFrames K (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun _ ↦ frame.low) (fun _ ↦ frame.high) δ Pm Pp L₀ L₁ L₀ L₁ Cm Cp)
    (hδ : 0 ≤ δ) : CompactSmoothRecovery T := by
  letI : frame.low.model.Boundaryless := frame.low_boundaryless
  letI : frame.high.model.Boundaryless := frame.high_boundaryless
  letI : IsManifold frame.low.model ∞ frame.low.carrier := frame.low_manifold
  letI : IsManifold frame.high.model ∞ frame.high.carrier := frame.high_manifold
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding frame.low.embedding
    frame.nondegenerate.1.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding frame.high.embedding
    frame.nondegenerate.2.1.isSmoothEmbedding
  apply compactSmoothRecovery T hδ (hσ).isNondegenerate j₀ j₁
  · simpa only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding] using frame.nondegenerate.1
  · simpa only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding] using frame.nondegenerate.2.1
  · intro _
    simpa only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
      using frame.low_support.symm
  · intro _
    simpa only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
      using frame.high_support.symm

end NondegenerateEnd

end JainFirst.Unconditional.ContinuationSmoothRecovery
