module

public import JainFirst.Pairwise.MixedStageStationaryTube
public import JainFirst.Floer.HamiltonianStationaryStrip
public import JainFirst.Floer.V4.PairExistence.StationaryChordFlowResidual
public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateResidual
public import JainFirst.Floer.V4.PairExistence.StationarySectionChart
import all JainFirst.Floer.V4.PairExistence.StationaryNonlinearSection
public import JainFirst.Floer.V4.PairExistence.StationaryStripFrameBounds
public import JainFirst.Floer.V4.PairExistence.StationaryChordFlowTangents
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Ends

import all JainFirst.NativeInterface.V2.Application

import all JainFirst.Pairwise.StageBraneGeometry

/-!
# Actual stationary nonlinear derivatives at proper-stage chords

The zero of the genuine completed residual section is the original stationary
strip. The derivative, read in its normalized two-boundary chart, has a
bounded inverse and therefore Fredholm index zero at every small weight.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "Eₛ" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Mₛ" => (D → UnitSphere)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "hω" => sphereProductForm_isSymplectic D

local notation "J₀" => potentialProductStructure D
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "P" a:max => (mixedStageRoundData a)

/-- This is the literal geometric formula for the nonlinear section on a
smooth represented coordinate of the actual intermediate-stage tube. -/
theorem mixedStage_tube_frame_residual (a : D → Vec3)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Eₛ}
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞)
    (T : StripValueTube Iₛ (M := Mₛ) δ planes)
    (hball : ball (0 : Eₛ) T.radius ⊆ ψ.target)
    (hT : T.tube = chordFlowChartTube (P a) ψ)
    (hFrame : ∀ t, ∀ (q : Eₛ) (hq : q ∈ ball (0 : Eₛ) T.radius),
      (T.tube_frame t q hq : Eₛ ≃L[ℝ] Eₛ) =
        chordFlowChartTubeFrame (P a) (hω).isNondegenerate ψ t q (hball hq))
    {b : StripW1p δ planes 4} (hb : b ∈ T.region) (ξ : ℝ × ℝ → Eₛ)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : ℝ × ℝ → Eₛ × Eₛ × Eₛ) =ᵐ[volume.restrict openStrip] stripJet δ ξ)
    {w : ℝ × ℝ} (hw : w ∈ openStrip) :
    T.frame b w (stripResidual (P a) (T.map b) w) =
      fderivWithin ℝ ξ closedStrip w (1, 0) +
        (J₀).chartPushforward ψ.toOpenPartialHomeomorph (ξ w)
          (fderivWithin ℝ ξ closedStrip w (0, 1)) := by
  let h := T.value_smooth ξ b hξ hjet
  have hξT : MapsTo ξ closedStrip ψ.target := by
    intro z hz
    exact h ⟨z, hz⟩ ▸ hball (T.value_ball hb ⟨z, hz⟩)
  let v := ψ.symm ∘ ξ
  have hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iₛ ∞ v closedStrip :=
    ψ.symm.contMDiffOn.comp hξ.contMDiffOn hξT
  have hsource : MapsTo v closedStrip ψ.source := fun _ hz ↦ ψ.toPartialEquiv.map_target (hξT hz)
  have hcoord : EqOn (ψ ∘ v) ξ closedStrip :=
    fun _ hz ↦ ψ.toPartialEquiv.right_inv (hξT hz)
  have hEq : EqOn (fun z : ℝ × ℝ ↦ chordFlow (P a) 0 z.2 (v z))
      (stripMap (T.map b)) closedStrip := by
    intro z hz
    rw [T.stripMap_eq_tube hb hz, hT, h ⟨z, hz⟩]
    rfl
  have hwc : w ∈ closedStrip := Ioo_subset_Icc_self hw
  have hnear : closedStrip ∈ 𝓝 w := mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hw) (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hvd := (hv.mdifferentiableOn (by simp) w hwc).mdifferentiableAt hnear
  let e := chordFlowTangentTransport (P a) (hω).isNondegenerate (v w) w.2
  let A := partialChartFrame ψ (v w) (hsource hwc)
  have hFlow := chordFlow_movingFrame_stripResidual (P a) (hω).isNondegenerate (T.map b) v hvd
    (mem_of_superset hnear hEq)
  have hG : (e.symm (stripResidual (P a) (T.map b) w) : Eₛ) =
      Add.add (α := Eₛ) (mfderiv 𝓘(ℝ, ℝ × ℝ) Iₛ v w (1, 0))
        ((J₀).toEndomorphism (v w) (mfderiv 𝓘(ℝ, ℝ × ℝ) Iₛ v w (0, 1))) := by
    dsimp only at hFlow
    rw [mixedStageRoundData_pulledStructure] at hFlow
    exact hFlow
  have hframeChange (q : Eₛ) (hq : q ∈ ψ.target) (he : q = ξ w) :
      (chordFlowChartTubeFrame (P a) (hω).isNondegenerate ψ w.2 q hq : Eₛ ≃L[ℝ] Eₛ) =
        e.symm.trans A := by
    subst q
    rfl
  let q := T.value b ⟨w, hwc⟩
  have hq := T.value_ball hb ⟨w, hwc⟩
  have hF : (T.frame b w : Eₛ ≃L[ℝ] Eₛ) = e.symm.trans A :=
    (T.frame_eq_tubeFrame hb hwc).trans
      ((hFrame w.2 q hq).trans (hframeChange q (hball hq) (h ⟨w, hwc⟩)))
  have hFres : T.frame b w (stripResidual (P a) (T.map b) w) =
      A (e.symm (stripResidual (P a) (T.map b) w)) :=
    DFunLike.congr_fun hF (show Eₛ from stripResidual (P a) (T.map b) w)
  exact hFres.trans ((congrArg (fun z : Eₛ ↦ A z) hG).trans
    (partialChartFrame_stripResidual (J₀) ψ v ξ hv hsource hcoord hw))


/-- The actual section on the dense core is the weighted native residual in the
moving frame of the actual intermediate-stage tube. -/
theorem mixedStage_stationarySection_ae_residual (a : D → Vec3)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Eₛ}
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞)
    (T : StripValueTube Iₛ (M := Mₛ) δ planes)
    (hball : closedBall (0 : Eₛ) T.radius ⊆ ψ.target)
    (hT : T.tube = chordFlowChartTube (P a) ψ)
    (hF : ∀ τ : ℝ, ∀ (q : Eₛ) (hq : q ∈ ball (0 : Eₛ) T.radius),
      (T.tube_frame τ q hq : Eₛ ≃L[ℝ] Eₛ) =
        chordFlowChartTubeFrame (P a) (hω).isNondegenerate ψ τ q
          (hball (ball_subset_closedBall hq)))
    {b : StripW1p δ planes 4} (hb : b ∈ T.core) :
    (T.stationarySection (J₀) ψ hball b : ℝ × ℝ → Eₛ) =ᵐ[volume.restrict openStrip]
      fun w ↦ Real.exp (δ * |w.1|) • T.frame b w (stripResidual (P a) (T.map b) w) := by
  obtain ⟨ξ, hξ, hjet⟩ := T.core_realized hb
  have hread : ∀ w ∈ closedStrip, T.fullBoundedValue b w = ξ w :=
    fun _ hw ↦ T.fullBoundedValue_smooth ξ b hξ hjet hw
  have hnorm : ‖T.fullBoundedValue b‖ < T.radius := by
    rw [T.norm_fullBoundedValue]
    exact hb.1
  have hsec := Native.Slice.Block.stripNonlinearSection_smoothCore δ planes 4 T.fullBoundedValue
    ((J₀).chartPushforward ψ.toOpenPartialHomeomorph) T.radius
    (T.stationary_coefficient_smooth (J₀) ψ hball).continuousOn ξ b hnorm hread hjet
  have hopen : MeasurableSet openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
  filter_upwards [hsec, ae_restrict_mem hopen] with w hw hmem
  exact hw.trans (congrArg (Real.exp (δ * |w.1|) • ·)
    (mixedStage_tube_frame_residual a ψ T
      (ball_subset_closedBall.trans hball) hT hF hb.1 ξ hξ hjet hmem).symm)



variable [DecidableEq E]

/-- The actual native stationary section at a proper-stage chord has an
invertible derivative at every sufficiently small positive weight. No section
chart, Fredholm realization or inverse equality is assumed. -/
theorem exists_mixedStageStationaryRegularity (a : D → Vec3) {stage : Finset E}
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      (P a) (hω).isNondegenerate (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow (P a) 0))
    (g : mixedStageChord G (P a) stage) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < ε →
      ∃ c : StripSectionChart (P a) g g 4 δ,
        c.SectionRealized (P a) g g (B₀) (nativeStageBrane stage) ∧
        0 ∈ c.core ∧ c.map 0 = (chordStationaryStrip (P a) g).map ∧ c.sectionMap 0 = 0 ∧
        HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap 0) 0 ∧
        (fderiv ℝ c.sectionMap 0).IsInvertible ∧
        (fderiv ℝ c.sectionMap 0).IsFredholm ∧
        Surjective (fderiv ℝ c.sectionMap 0) ∧ (fderiv ℝ c.sectionMap 0).index = 0 := by
  obtain ⟨ψ, hx, Q₀, Q₁, h0, hFrame, hL₀, hL₁⟩ :=
    exists_normalized_mixedStageChordChart G φ hnd g
  obtain ⟨ε, hε, hInv⟩ :=
    exists_mixedStageChart_smallWeight_principal_isInvertible G φ hnd g ψ hx hFrame hL₀ hL₁
  refine ⟨ε, hε, fun δ hδ hsmall ↦ ?_⟩
  obtain ⟨T, hball, _, _, _, _, hT, hTF, hSide, hStationary, hNorm⟩ :=
    exists_mixedStage_stationaryStripTube_of_chart G φ hnd g ψ hx Q₀ Q₁ h0 hFrame hL₀ hL₁ δ hδ.le
  let c := T.stationarySectionChart (J₀) ψ hball (P a) g g
  have hReal : c.SectionRealized (P a) g g (B₀) (nativeStageBrane stage) :=
    T.stationarySectionChart_realized_of_residual (J₀) ψ hball (P a) g g
      (B₀) (nativeStageBrane stage) (graphBranes_support G φ Floer.V2.Label.vertex)
      (nativeStageBrane_support stage) hδ
      (fun b hb ↦ mixedStage_stationarySection_ae_residual a ψ T hball hT hTF hb)
      (fun b hb s v ↦ (hSide b hb.1 s v).1)
      (fun b hb s v ↦ (hSide b hb.1 s v).2) hNorm
  have hCoeff := mixedStage_normalizedChart_structure_zero G g ψ hx h0 hFrame
  have hD := T.stationarySection_hasFDerivAt_zero (J₀) ψ hball
  have hInvertible : (fderiv ℝ c.sectionMap 0).IsInvertible := by
    change (fderiv ℝ (T.stationarySection (J₀) ψ hball) 0).IsInvertible
    rw [hD.fderiv, hCoeff]
    exact hInv δ ((abs_of_pos hδ).symm ▸ hsmall)
  obtain ⟨hFredholm, hBijective⟩ :=
    ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.1 hInvertible
  refine ⟨c, hReal, T.zero_mem_core, ?_, T.stationarySection_zero (J₀) ψ hball,
    hD.differentiableAt.hasFDerivAt, hInvertible, hFredholm, hBijective.surjective,
    ContinuousLinearMap.index_eq_zero_of_bijective _ hBijective⟩
  exact hStationary g (chordStationaryStrip (P a) g) (by rintro ⟨s, s', t, h⟩; exact h rfl)


/-- A single actual height Hamiltonian and a single positive weight interval
work for the full nonlinear stationary section at every chord of every stage.
The weight is obtained from the finite union of the native chord carriers. -/
theorem exists_mixedStage_uniform_stationaryRegularity :
    ∃ a : D → Vec3, let Q := mixedStageRoundData a
      ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < ε → ∀ (stage : Finset E)
        (g : mixedStageChord G Q stage),
        ∃ c : StripSectionChart Q g g 4 δ,
          c.SectionRealized Q g g (B₀) (nativeStageBrane stage) ∧
          0 ∈ c.core ∧ c.map 0 = (chordStationaryStrip Q g).map ∧ c.sectionMap 0 = 0 ∧
          HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap 0) 0 ∧
          (fderiv ℝ c.sectionMap 0).IsInvertible ∧
          (fderiv ℝ c.sectionMap 0).IsFredholm ∧
          Surjective (fderiv ℝ c.sectionMap 0) ∧ (fderiv ℝ c.sectionMap 0).index = 0 := by
  classical
  obtain ⟨axes, hnd, hfinite⟩ :=
    exists_mixedStage_nondegenerate_finite_chords G φ (roundReferenceStripData D)
  let Q := mixedStageRoundData axes
  choose radius hpos hCharts using fun (stage : Finset E) (g : mixedStageChord G Q stage) ↦
    exists_mixedStageStationaryRegularity G φ axes (hnd stage) g
  let Chords := Σ stage : Finset E, mixedStageChord G Q stage
  let : ∀ stage : Finset E, Finite (mixedStageChord G Q stage) := hfinite
  let : ∀ stage : Finset E, Fintype (mixedStageChord G Q stage) := fun _ ↦ Fintype.ofFinite _
  let : Fintype Chords := inferInstance
  let r (g : Chords) : ℝ := radius g.1 g.2
  refine ⟨axes, ?_⟩
  by_cases hn : (Finset.univ : Finset Chords).Nonempty
  · let ε := Finset.univ.inf' hn r
    have hε : 0 < ε := (Finset.lt_inf'_iff hn).2 fun q _ ↦ hpos q.1 q.2
    refine ⟨ε, hε, fun δ hδ hsmall stage g ↦ ?_⟩
    exact hCharts stage g δ hδ (hsmall.trans_le
      (Finset.inf'_le r (Finset.mem_univ (⟨stage, g⟩ : Chords))))
  · refine ⟨1, by norm_num, fun _ _ _ stage g ↦ ?_⟩
    exact (hn ⟨⟨stage, g⟩, Finset.mem_univ _⟩).elim

end JainFirst.Pairwise
