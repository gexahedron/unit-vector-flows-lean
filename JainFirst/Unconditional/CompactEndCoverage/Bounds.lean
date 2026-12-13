module
import all JainFirst.Native.BlockF2TraceBound
public import JainFirst.Unconditional.CompactEndCoverage.Extend
public import JainFirst.Unconditional.CompactEndPhase.Paper
public import JainFirst.Unconditional.MovingEndCoverage.Core
public import JainFirst.Unconditional.MovingEndCoverage.Newton
public import JainFirst.Unconditional.CompactEndFrames.Equation

public import JainFirst.Unconditional.CompactEndFrames.Restored
public import JainFirst.Unconditional.CompactEndResidual.Breaking
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesNaturality
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Joint difference estimates with one radius and constants before the gluing length is chosen. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndCoverage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactCoverBoundsFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters


open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Param" => ℝ × HilbertParameters

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)

local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactCoverBoundsDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactCoverBoundsDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactCoverBoundsJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

open JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CompactEndResidual

local notation "J" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)
local notation "ν" => (volume.restrict openStrip : Measure Point)


open JainFirst.Unconditional.CompactEndFrames
  JainFirst.Unconditional.CompactEndPhase
  JainFirst.Unconditional.MovingEndCoverage
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.CompactCompositionFrames
  JainFirst.Unconditional.ContinuationEndJets

variable {R : RoundTrip E} {m : NondegenerateEnd R.base R.lower R.upper} {e : Breaking R}
  {δ : ℝ} (W : JainFirst.Unconditional.CompactEndFrames.Family m e δ)

local notation "S₀" => Floer.closedStrip
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "cut" => (|e.length|+2)
local notation "jetP" => (Jet × (Fibre × ℝ))
local notation "Tgt" => StripLp (E := Fibre) 4
variable (L : ℝ) (hL : W.start ≤ L)
set_option quotPrecheck false
local notation "eqn" => (W.equation L hL)
local notation "State" => StripW1p δ (W.equation L hL).planes 4


theorem joint_control (B : Fields W) (hδ : 0 ≤ δ) :
    ∃ r > (0 : ℝ), r < W.coefficients.radius ∧ r ≤ 1 ∧ ∃ C > (0 : ℝ), ∃ k ≥ (0 : ℝ),
      ∀ l hl, Control (W.joint l hl) (localizedJet δ cut (W.equation l hl).planes)
        (atPoint W l hl) (symbolAt W l hl B) r C k := by
  obtain ⟨k,hk,hLip⟩ := jointFactor_lipschitz B.principal B.zeroth
    W.coefficients.backgroundSet_compact B.isOpen B.contains B.pos B.principal_smooth B.zeroth_smooth
  obtain ⟨a,ha,ha'⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm
    (E := Fibre) («I» := Iₛ) (M := Target) δ hδ
  let r := min (B.r/2) 1
  let C := max ‖jointJet (E := Fibre) δ cut‖ (max a 1)
  have hr : 0 < r := lt_min (half_pos B.pos) zero_lt_one
  have hr' : r ≤ B.r/2 := min_le_left _ _
  have hr₁ : r ≤ 1 := min_le_right _ _
  have hrt := hr'.trans_lt (half_lt_self B.pos)
  have hCa : a ≤ C := (le_max_left a 1).trans (le_max_right _ _)
  have hC₁ : 1 ≤ C := (le_max_right a 1).trans (le_max_right _ _)
  have hC := ha.trans_le hCa
  refine ⟨r,hr,hrt.trans_le B.le,hr₁,C,hC,k,hk,?_⟩
  intro l hl
  let T := W.equation l hl
  let G := symbolAt W l hl B
  have hLip' : ∀ᵐ z ∂ν, ∀ u ∈ ball (0 : Fibre × ℝ) r, ∀ v ∈ ball 0 r,
      ‖G z u - G z v‖ ≤ k * ‖u - v‖ := by
    filter_upwards with z u hu v hv
    have hm (w : Fibre × ℝ) (hw : w ∈ ball 0 r) : mask cut z w ∈ ball 0 (B.r/2) :=
      mem_ball_zero_iff.mpr (((mask_norm cut z w).trans_lt (mem_ball_zero_iff.mp hw)).trans_le hr')
    exact (hLip _ (T.background_mem z) _ (hm u hu) _ (hm v hv)).trans
        (mul_le_mul_of_nonneg_left (mask_sub cut z u v) hk)
  refine ⟨?_,(localizedJet_norm δ cut T.planes).trans (le_max_left _ _),?_,hLip',
    factor_extend W l hl B hr hr₁ hrt hLip'⟩
  · have h₀ : (0 : StripW1p δ T.planes 4 × ℝ) ∈ T.tube.region ×ˢ (univ : Set ℝ) :=
      ⟨T.tube.zero_mem_region,mem_univ _⟩
    exact (((W.smooth l hl) _ h₀).contDiffAt ((T.tube.region_isOpen.prod isOpen_univ).mem_nhds h₀)
      ).differentiableAt (by simp)
  · intro z
    refine ContinuousLinearMap.opNorm_le_bound _ hC.le fun x ↦ ?_
    change ‖(T.tube.fullBoundedValue x.1 z,x.2)‖ ≤ C * ‖x‖
    rw [Prod.norm_def]
    refine max_le ?_ ((norm_snd_le x).trans (le_mul_of_one_le_left (norm_nonneg x) hC₁))
    exact ((T.tube.fullBoundedValue x.1).norm_coe_le_norm z).trans
      ((T.tube.fullBoundedValue.le_of_opNorm_le ((ha' _ T.tube).trans hCa) x.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le x) hC.le))

end JainFirst.Unconditional.CompactEndCoverage
