module

public import JainFirst.Pairwise.CobordismFixedBoundaryRestrictedJointRealization
public import JainFirst.Pairwise.CobordismFixedBoundaryNormedJointSection
import all JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily

/-!
# S1, part G1: an onto original section derivative is realized-chart regularity

Agent `sta` (5 Dec 2026), package S1 of `research/agents/cyl_regularity/survey/PLAN.md`.

`actualStripStateRegular_of_surjective_linearization`: for a zero-Hamiltonian datum, a strip `u` between the
literal embedded sides `range j₀`, `range j₁`, and an original weighted spatial section `C` of `u` (any physical
frame `F`, its compact tube `T`, the trace planes of `F`) whose centre is a zero with derivative
`C.linearization`, surjectivity of `C.linearization` at a positive weight gives
`ActualStripStateRegular` with the two literal embedding branes.

The realized chart is the original chart of `C`, restricted to the smaller ball on which the physical side
tangents and the frame norm bounds hold (`cobordismFixedBoundary_originalWeightedTube_sideTangents`,
`CobordismFixedBoundaryCompactTube.exists_uniform_weightedFrameNorm`), with the residual slot given by the
normed joint section of the **constant** one-parameter family `fun _ : ℝ ↦ A`
(`exists_cobordismFixedBoundary_normedJointSection_at`, `restrictedSectionRealized`); its slice at the parameter
`0` is `C.sectionMap` near the centre. No Sard–Smale argument and no parameter derivative is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CylindricalRegularity.Stationary

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Pairwise

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local instance stationaryRealizationFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
  {input output : HamiltonianChord A (range j₀) (range j₁)} {u : Strip A input output}
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}

/-- **G1.** For a zero-Hamiltonian datum, an original weighted spatial section `C` of the strip `u` (any physical
frame, its compact tube, the trace planes of that frame) whose centre is a zero with derivative
`C.linearization`: if `C.linearization` is onto at the weight `δ > 0`, then `u` is regular in a realized native
chart with the two literal embedding branes. -/
theorem actualStripStateRegular_of_surjective_linearization
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hi : ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖)
    (hδ : 0 < δ)
    (C : CobordismFixedBoundarySpatialSectionData A T δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper))
    (hZeroSec : C.sectionMap 0 = 0)
    (hDeriv : HasFDerivAt C.sectionMap C.linearization 0)
    (hOnto : Surjective C.linearization) :
    ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) δ u := by
  classical
  -- The constant one-parameter family and its normed joint section.
  have hBs : JointStripComplexSmooth (fun _ : ℝ ↦ A.complexStructure) := by
    unfold JointStripComplexSmooth
    exact A.complexStructure.contMDiff_tangentEndomorphism.comp contMDiff_snd
  have hPae : ∀ a : ℝ, (0 : StripLp (E := E) 4) =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) •
      (F.frame (stripParameter z.1, chordParameter z.2)).symm
        (stripResidual ((fun _ : ℝ ↦ A) a) u.map z) := by
    intro a
    filter_upwards [Lp.coeFn_zero E 4 μ,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z h0 hz
    rw [h0]
    have hNative : stripResidual A u.map z = 0 := u.equation z hz
    change (0 : E) = Real.exp (δ * |z.1|) •
      (F.frame (stripParameter z.1, chordParameter z.2)).symm (stripResidual A u.map z)
    rw [hNative, map_zero, smul_zero]
  obtain ⟨J⟩ := exists_cobordismFixedBoundary_normedJointSection_at u C hZero
    (fun _ : ℝ ↦ A) 0 (fun _ ↦ rfl) hBs (K := (∅ : Set (ℝ × M))) isClosed_empty
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ Set.notMem_empty _)
    (fun _ ↦ 0) 0 (hasFDerivAt_const _ _) hPae one_pos
  -- Side tangents and frame bounds on a smaller ball.
  obtain ⟨rN, hrN, _, K₀, hK₀, hN⟩ := T.exists_uniform_weightedFrameNorm hi C.S C.compactTube_eq
  let r := min rN J.radius
  have hrJ : r ≤ J.radius := min_le_right _ _
  have hrS : r ≤ min C.S.radius T.radius :=
    le_min (hrJ.trans J.radius_state) (hrJ.trans J.radius_geometric)
  obtain ⟨hLeft, hRight⟩ := cobordismFixedBoundary_originalWeightedTube_sideTangents
    F T u.atLower u.atUpper hδ.le C.S C.compactTube_eq hrS
  have hNorm : ∃ K : ℝ, 0 < K ∧ ∀ b, C.S.fullBoundedValue b ∈ ball 0 r →
      ∀ w ∈ closedStrip, ∀ v,
        ‖C.S.frame b w v‖ ≤ K * ‖tangentSpaceCastModel I (stripMap (C.S.map b) w) v‖ ∧
        ‖tangentSpaceCastModel I (stripMap (C.S.map b) w) v‖ ≤ K * ‖C.S.frame b w v‖ :=
    ⟨K₀, hK₀, fun b hb ↦ hN b (ball_subset_ball (min_le_left _ _) hb)⟩
  have hReal := J.restrictedSectionRealized (a := (0 : ℝ)) input output
    (cobordismFixedBoundary_embeddingBrane j₀) (cobordismFixedBoundary_embeddingBrane j₁)
    rfl rfl hδ hrJ hLeft hRight hNorm
  -- The slice at the parameter `0` is `C.sectionMap` near the centre.
  have hU₀ : C.S.fullBoundedValue 0 ∈ ball 0 r := by
    rw [map_zero]
    exact mem_ball_self (lt_min hrN J.radius_pos)
  have hEq : (fun b ↦ J.sectionMap (b, (0 : ℝ))) =ᶠ[𝓝 0] C.sectionMap := by
    filter_upwards [J.open_slice.mem_nhds J.zero_mem_slice] with b hb
    exact J.state_reference b hb
  have hf : HasFDerivAt (fun b ↦ J.sectionMap (b, (0 : ℝ))) C.linearization 0 :=
    hDeriv.congr_of_eventuallyEq hEq
  unfold ActualStripStateRegular
  refine ⟨_, hReal, 0, ⟨C.S.zero_mem_core, hU₀⟩, C.centre, ?_, ?_⟩
  · exact (J.state_reference 0 J.zero_mem_slice).trans hZeroSec
  · change Surjective (fderiv ℝ (fun b ↦ J.sectionMap (b, (0 : ℝ))) 0)
    rw [hf.fderiv]
    exact hOnto

end JainFirst.Unconditional.CylindricalRegularity.Stationary
