module

public import JainFirst.Floer.V4.PairExistence.StationaryRoundGraphResidual
public import JainFirst.Floer.V4.PairExistence.StationaryRoundGraphWeight
public import JainFirst.Floer.V4.PairExistence.StationarySectionChart
import all JainFirst.Floer.V4.PairExistence.StationaryNonlinearSection
import all JainFirst.Floer.V4.PairExistence.StationarySectionChart
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip

/-!
# The stationary regularity obligation for the selected round graph pairs

The genuine completed nonlinear section realizes the native full-state chart.
Its derivative at the zero coordinate is the actual principal operator in the
same norm and at the common weight used for the end analysis.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold BoundedContinuousFunction

namespace JainFirst.Floer.V4

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {V D : Type} [Fintype V] [Fintype D] (G : Graph V D)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart D)
local notation "Eₛ" => (Dart D → EuclideanSpace ℝ (Fin 2))
local notation "Mₛ" => (Dart D → UnitSphere)
local notation "P" => roundGraphHeightPairData G φ
local notation "L" X => V2.decoratedLabels G X
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "C" => (fun X Y : Option V2.Label ↦ HamiltonianChord (P X Y) (L X) (L Y))
local notation "J₀" => potentialProductStructure (Dart D)
local notation "hσ" => sphereProductForm_isSymplectic (Dart D)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The actual section on the dense core is the weighted native residual in the
moving frame of the selected round graph tube. -/
theorem roundGraphHeight_stationarySection_ae_residual
    (X Y : Option V2.Label) {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Eₛ}
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞)
    (T : StripValueTube Iₛ (M := Mₛ) δ planes)
    (hball : closedBall (0 : Eₛ) T.radius ⊆ ψ.target)
    (hT : T.tube = chordFlowChartTube (P X Y) ψ)
    (hF : ∀ τ : ℝ, ∀ (q : Eₛ) (hq : q ∈ ball (0 : Eₛ) T.radius),
      (T.tube_frame τ q hq : Eₛ ≃L[ℝ] Eₛ) =
        chordFlowChartTubeFrame (P X Y) (hσ).isNondegenerate ψ τ q
          (hball (ball_subset_closedBall hq)))
    {b : StripW1p δ planes 4} (hb : b ∈ T.core) :
    (T.stationarySection (J₀) ψ hball b : ℝ × ℝ → Eₛ) =ᵐ[volume.restrict openStrip]
      fun w ↦ Real.exp (δ * |w.1|) • T.frame b w (stripResidual (P X Y) (T.map b) w) := by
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
    (roundGraphHeight_tube_frame_residual G φ X Y ψ T
      (ball_subset_closedBall.trans hball) hT hF hb.1 ξ hξ hjet hmem).symm)

/-- The literal stationary conjunct of V2 pair regularity holds for the selected
round graph family, with one positive weight for all actual end data and strips. -/
theorem exists_roundGraphHeight_stationaryRegularity :
    ∃ δ > (0 : ℝ), ∃ gap : ∀ X Y : Option V2.Label, C X Y → ℝ,
      (∀ X Y (g : C X Y), NativeInterface.AdmissibleWeight δ (gap X Y g) ∧
        EndSpectralRealization (P X Y) (B X) (B Y) (chordFlow (P X Y) 0) g (gap X Y g)) ∧
      (∀ X Y (input output : C X Y),
        ChordDecayAcceptance (P X Y) input output δ (min (gap X Y input) (gap X Y output))) ∧
      ∀ X Y (input output : C X Y) (u : Floer.Strip (P X Y) input output),
        ¬u.Nonstationary →
        ∃ c : StripSectionChart (P X Y) input output 4 δ,
          c.SectionRealized (P X Y) input output (B X) (B Y) ∧
          ∃ b ∈ c.core, c.map b = u.map ∧ c.sectionMap b = 0 ∧
            HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap b) b ∧
            (fderiv ℝ c.sectionMap b).IsFredholm ∧
            Surjective (fderiv ℝ c.sectionMap b) ∧ (fderiv ℝ c.sectionMap b).index = 0 := by
  obtain ⟨δ, hδ, gap, hend, hdecay, hinv⟩ :=
    exists_roundGraphHeight_commonWeight_decay_principalInverse G φ
  refine ⟨δ, hδ, gap, hend, hdecay, ?_⟩
  intro X Y input output u hu
  obtain ⟨ψ, hx, Q₀, Q₁, T, hball, h0, hframe, hL₀, hL₁, hT, hTF, hSide, hStationary, hNorm⟩ :=
    exists_roundGraphHeight_stationaryStripTube G φ X Y input δ hδ.le
  let c := T.stationarySectionChart (J₀) ψ hball (P X Y) input output
  have hReal : c.SectionRealized (P X Y) input output (B X) (B Y) :=
    T.stationarySectionChart_realized_of_residual (J₀) ψ hball (P X Y) input output
      (B X) (B Y) (graphBranes_support G φ (V2.decoration X))
      (graphBranes_support G φ (V2.decoration Y)) hδ
      (fun b hb ↦ roundGraphHeight_stationarySection_ae_residual G φ X Y ψ T hball hT hTF hb)
      (fun b hb s v ↦ (hSide b hb.1 s v).1)
      (fun b hb s v ↦ (hSide b hb.1 s v).2)
      hNorm
  have hCoeff := roundGraphHeight_normalizedChart_structure_zero G φ X Y input ψ hx h0 hframe
  have hD := T.stationarySection_hasFDerivAt_zero (J₀) ψ hball
  have hInv : (fderiv ℝ c.sectionMap 0).IsInvertible := by
    change (fderiv ℝ (T.stationarySection (J₀) ψ hball) 0).IsInvertible
    rw [hD.fderiv, hCoeff]
    exact hinv X Y input ψ hx hframe hL₀ hL₁
  obtain ⟨hFredholm, hBijective⟩ := ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.1 hInv
  refine ⟨c, hReal, 0, T.zero_mem_core, hStationary output u hu,
    T.stationarySection_zero (J₀) ψ hball, ?_, hFredholm,
    hBijective.surjective, ContinuousLinearMap.index_eq_zero_of_bijective _ hBijective⟩
  exact hD.differentiableAt.hasFDerivAt

end JainFirst.Floer.V4
