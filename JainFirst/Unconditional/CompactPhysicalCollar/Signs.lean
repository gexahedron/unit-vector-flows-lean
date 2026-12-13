module

public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
public import JainFirst.Unconditional.CompactPhysicalCollar.Window
import all JainFirst.Floer.StripDomain

/-! Both physical preglues enter the smooth splice region with their given cutoff. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CompactPhysicalCollar
open JainFirst.Unconditional.CompactEndFrames

open JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt norm_le_three_of_mem
  stripParameter_zero)

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Λ" => HilbertParameters
local notation "eL" => PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.CompactCompositionError
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Native.BlockG2 (lengthShift)
open JainFirst.Unconditional.StageGluing.Frames.Transport (uniqueDiffOn_closedStrip')

local notation "S₀" => Floer.closedStrip
variable {D : Type} [Fintype D]
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)


variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)} {γ : C(ChordInterval, D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Floer.ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {x y : HamiltonianChord P L₀ L₁} (C : ChordFlowCoordinates P L₀ L₁ x.val V)

open StageGluing.Frames.Transport ContinuationEquationContinuity
  CompactEndPhase
local notation "c₀" => x.val chordStart
local notation "Fr" m:max => CobordismFixedBoundaryAmbientFrame incl m

theorem negative_valid {input : C(ChordInterval,Target)}
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)
    (U : Transports C u.map w.map) (hc : NegativeExactCollar K lower upper P L₀ L₁) :
    ∀ᶠ R in atTop, validInput C u.map w.map U (negativeBreakingPreglue C w u)
      (fun R ↦ -(R / 2)) R := by
  refine eventually_valid C u.map w.map U _ _ u.atInput w.atOutput ?_ ?_
  · obtain ⟨start,hAt⟩ := exists_negativeBreakingPreglueAt C w u hc
    filter_upwards [eventually_ge_atTop start] with R hR
    have hA := hAt.at_length R hR
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun d ↦ ?_⟩
    · change C.back (q.2 : ℝ) (negativeBreakingPreglue C w u R q) =
        C.back (q.2 : ℝ) (u.map (lengthShift (R / 2 - -(R / 2)) q.1, q.2))
      rw [hA.beyond_compact q hq, compactStripShift_apply,
        show R / 2 - -(R / 2) = R by ring]
    · change C.back (q.2 : ℝ) (negativeBreakingPreglue C w u R q) =
        C.back (q.2 : ℝ) (w.map (lengthShift (-(R / 2) - -(R / 2)) q.1, q.2))
      rw [hA.central_compact q hq, sub_self, lengthShift_zero]
    · refine ((rawProj d).contDiff.comp_contDiffOn
        (contDiffOn_straight_ambient C incl _ hA.smooth)).congr fun z hz ↦ ?_
      simp only [Function.comp_apply, rawProj_sphereIncl, C.stripMap_straightC _ hz]
  intro η hη
  simpa only [sub_neg_eq_add] using eventually_negative_neck_close C w u hc hη

theorem positive_valid {output : C(ChordInterval,Target)}
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)
    (U : Transports C w.map u.map) (hc : PositiveExactCollar K lower upper P L₀ L₁) :
    ∀ᶠ R in atTop, validInput C w.map u.map U (positiveBreakingPreglue C w u)
      (fun R ↦ R / 2) R := by
  refine eventually_valid C w.map u.map U _ _ w.atInput u.atOutput ?_ ?_
  · obtain ⟨start,hAt⟩ := exists_positiveBreakingPreglueAt C w u hc
    filter_upwards [eventually_ge_atTop start] with R hR
    have hA := hAt.at_length R hR
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun d ↦ ?_⟩
    · change C.back (q.2 : ℝ) (positiveBreakingPreglue C w u R q) =
        C.back (q.2 : ℝ) (w.map (lengthShift (R / 2 - R / 2) q.1, q.2))
      rw [hA.central_compact q hq, sub_self, lengthShift_zero]
    · change C.back (q.2 : ℝ) (positiveBreakingPreglue C w u R q) =
        C.back (q.2 : ℝ) (u.map (lengthShift (-(R / 2) - R / 2) q.1, q.2))
      rw [hA.beyond_compact q hq, compactStripShift_apply,
        show -(R / 2) - R / 2 = -R by ring]
    · refine ((rawProj d).contDiff.comp_contDiffOn
        (contDiffOn_straight_ambient C incl _ hA.smooth)).congr fun z hz ↦ ?_
      simp only [Function.comp_apply, rawProj_sphereIncl, C.stripMap_straightC _ hz]
  intro η hη
  exact eventually_positive_neck_close C w u hc hη


end JainFirst.Unconditional.CompactPhysicalCollar
