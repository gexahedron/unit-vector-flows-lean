module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly
public import JainFirst.Unconditional.CompactCompositionFrames.Matrix
import all JainFirst.Floer.StripDomain
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity

/-! A uniform derivative bound survives return from the fixed middle chord. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt norm_le_three_of_mem
  stripParameter_zero)

set_option autoImplicit false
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
  {C : ChordFlowCoordinates P L₀ L₁ γ V}

theorem matrixField_jet (c : Target) (ρ : AmbientFlow C) (B : ℝ) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ A : C(Square,D → M₃), (∀ q d, A q d ∈ SO₃) →
      ContDiffOn ℝ ∞ (stripMap A) S₀ →
      (∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap A) S₀ z‖ ≤ B) →
      ContDiffOn ℝ ∞ (stripMap (matrixField c ρ A)) S₀ ∧
        ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap (matrixField c ρ A)) S₀ z‖ ≤ B' := by
  obtain ⟨Cm, hCm, h⟩ := exists_fderiv_bound_of_compact (physicalMatrix_smooth c ρ)
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_rotationFamilies (D := D)))
  refine ⟨Cm * max 1 B, mul_nonneg hCm (le_max_of_le_left zero_le_one), ?_⟩
  intro A hA hS hB
  let tC : C(Square, ℝ) := ⟨fun q ↦ (q.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
  have tSmooth : ContDiffOn ℝ ∞ (stripMap tC) Floer.closedStrip :=
    contDiff_snd.contDiffOn.congr fun z hz ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have htB (z : Point) (hz : z ∈ Floer.closedStrip) :
      ‖fderivWithin ℝ (stripMap tC) Floer.closedStrip z‖ ≤ 1 := by
    let L := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hD : HasFDerivWithinAt (stripMap tC) L Floer.closedStrip z :=
      (L.hasFDerivAt.hasFDerivWithinAt).congr
        (fun w hw ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hw))
        (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
    rw [hD.fderivWithin (uniqueDiffOn_closedStrip_sections z hz)]
    exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  let G := stripMap (tC.prodMk A)
  have hG : ContDiffOn ℝ ∞ G S₀ := tSmooth.prodMk hS
  have he : stripMap (matrixField c ρ A) = physicalMatrix c ρ ∘ G := rfl
  rw [he]
  refine ⟨(physicalMatrix_smooth c ρ).comp_contDiffOn hG, ?_⟩
  intro z hz
  have hm : G z ∈ Width ×ˢ rotationFamilies D := ⟨(chordParameter z.2).property, hA _⟩
  have hh := (((physicalMatrix_smooth c ρ).differentiable (by simp) (G z)).hasFDerivAt.comp_hasFDerivWithinAt
    z (hG.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_closedStrip_sections z hz)
  rw [hh]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (h _ hm)
    (norm_fderivWithin_stripMap_prodMk_le tC A tSmooth hS hz (htB z hz) (hB z hz))
    (norm_nonneg _) hCm)

end JainFirst.Unconditional.CompactCompositionFrames
