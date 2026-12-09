module

public import JainFirst.Pairwise.MixedStageCobordismRelativeActualPhase
public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedShiftFamily
public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedShiftDerivative
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionDerivative
import all JainFirst.NativeInterface.V2.StripSpaces

/-! The true original translation through a fixed zero-H strip lifts
locally into the same original weighted zero set. Its derivative is the
already retained physical orbit and pairs to one with the same phase. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 40000

local notation "Square" => ChordInterval × ChordInterval

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  (F : CobordismFixedBoundaryAmbientFrame i u.map)
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}

local notation "Point" => ℝ × ℝ
local notation "Maps" => C(Square,M)
local notation "planes[" h₀ "," h₁ "]" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁

local instance mixedStageCobordismRelativePhaseWeightedShiftOrbitP4 : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩


local notation "ds" => ((1,0) : Point)
local notation "ν" => (volume.restrict openStrip : Measure Point)

/-- The literal compactified physical shift has a differentiable weighted
lift at the actual original zero. Its derivative is the retained physical
translation vector, lies in the same kernel, and has derivative one
under the normalized original phase. This is not a smooth action on the
completed space or smoothness of a quotient. -/
theorem exists_mixedStageCobordismRelativePhaseWeightedShiftOrbit
    (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁)
    {δ rate : ℝ} (hδ₀ : 0 ≤ δ) (hRate : δ < rate)
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes[h₀,h₁])
    (hFred : C.linearization.IsFredholm)
    (x : Bool → M)
    (hEnds : ∀ (v : Strip A input output) (b : Bool),
      CobordismFixedBoundaryEndReadoutJets I (stripMap v.map) (x b) b rate)
    (orbit : StripW1p δ planes[h₀,h₁] 4)
    (hRaw : (orbit.val : Point → E × E × E) =ᵐ[ν]
      stripJet δ (fun z ↦ (F.frame (stripParameter z.1,chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds)))
    (P : MixedStageCobordismRelativeActualPhase u C orbit) :
    ∃ f : ℝ → StripW1p δ planes[h₀,h₁] 4,
      f 0 = 0 ∧ HasDerivAt f orbit 0 ∧ C.linearization orbit = 0 ∧ P.slice orbit = 1 ∧
      HasDerivAt (fun a ↦ P.slice (f a)) 1 0 ∧
      ∀ᶠ a in 𝓝 (0 : ℝ), f a ∈ P.window ∧ f a ∈ C.S.region ∧
        C.S.map (f a) = compactStripShift a u.map ∧ C.sectionMap (f a) = 0 ∧
        P.slice (f a) = P.phase a u.map := by
  obtain ⟨f,hf₀,hC,hFamily⟩ := exists_mixedStageCobordismRelativePhaseWeightedShiftFamily u F hZero
    hRange₀ hRange₁ h₀ h₁ hδ₀ hRate C hFred x hEnds P.window P.window_open P.window_zero
  have hf : HasDerivAt f orbit 0 := mixedStageCobordismRelativePhaseWeightedShift_hasDerivAt u F C hδ₀ hRate
    x (hEnds u) f hf₀ hC (hFamily.mono fun _ ha ↦ ⟨ha.2.1,ha.2.2.1⟩) orbit hRaw
  have hSec := C.section_hasFDerivAt_zero.comp_hasDerivAt_of_eq 0 hf hf₀.symm
  have hSec₀ : HasDerivAt (C.sectionMap ∘ f) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : StripLp (E := E) 4)).congr_of_eventuallyEq
      (hFamily.mono fun _ ha ↦ ha.2.2.2)
  have hPhase : ∀ᶠ a in 𝓝 (0 : ℝ), P.slice (f a) = P.phase a u.map :=
    hFamily.mono fun a ha ↦ calc
      P.slice (f a) = P.phase 0 (C.S.map (f a)) := (P.reads_slice _ ha.1).symm
      _ = P.phase 0 (compactStripShift a u.map) := congrArg (P.phase 0) ha.2.2.1
      _ = P.phase a u.map := (P.phase_shift a u.map).symm
  have hSlope : HasDerivAt (fun a ↦ P.slice (f a)) 1 0 :=
    P.phase_slope.congr_of_eventuallyEq hPhase
  have hPair : P.slice orbit = 1 := (P.slice.hasFDerivAt.comp_hasDerivAt 0 hf).unique hSlope
  refine ⟨f,hf₀,hf,hSec.unique hSec₀,hPair,hSlope,?_⟩
  filter_upwards [hFamily,hPhase] with a ha hp
  exact ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hp⟩

end JainFirst.Pairwise
