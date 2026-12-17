module

public import JainFirst.Pairwise.TrineHeightStationaryTube
public import JainFirst.Pairwise.TrineHeightFlowStructure
public import JainFirst.Pairwise.TrineHeightStationaryWeight
public import JainFirst.Floer.V4.PairExistence.StationaryChordFlowResidual
public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateResidual
public import JainFirst.Floer.V4.PairExistence.StationarySectionChart
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.V4.PairExistence.StationaryNonlinearSection
import all JainFirst.Floer.V4.PairExistence.StationarySectionChart
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip

/-!
# Native stationary regularity for the first-sphere height

The actual geometric residual, moved boundary tangents and growing Sobolev
completion define the nonlinear section. At each stationary chord its derivative
is the compatible constant strip operator on the genuine complementary planes.
One positive weight interval works for all four chords.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty BoundedContinuousFunction

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "hσ" => isSymplectic_trineProductForm
local notation "J₀" => triangleProductStructure
local notation "B" => trineArcBrane

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (D : StripData trineProductForm) (ε : ℝ)
  (hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)
  (hJ : ∀ t x (v : TangentSpace I₃ x),
    D.complexStructure.tangentEndomorphism (t, x) v = triangleProductStructure x v)

include hH hJ

local notation "C" => HamiltonianChord D globalTrine globalEquators

omit hH hJ in
/-- The nonlinear section in the actual moving-frame tube is the coordinate
Cauchy--Riemann residual wherever the pulled structure is round. -/
theorem trineChordFlow_tube_frame_residual
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ TrineArcFibre}
    (ψ : PartialDiffeomorph I₃ 𝓘(ℝ, TrineArcFibre) TrineProduct TrineArcFibre ∞)
    (hJψ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ ψ.source, ∀ v : TangentSpace I₃ x,
      chordFlowPulledStructure D ambientForm_nondegenerate x t v = (J₀).toEndomorphism x v)
    (T : StripValueTube I₃ (M := TrineProduct) δ planes)
    (hball : ball (0 : TrineArcFibre) T.radius ⊆ ψ.target)
    (hT : T.tube = chordFlowChartTube D ψ)
    (hFrame : ∀ t, ∀ (q : TrineArcFibre) (hq : q ∈ ball (0 : TrineArcFibre) T.radius),
      (T.tube_frame t q hq : TrineArcFibre ≃L[ℝ] TrineArcFibre) =
        chordFlowChartTubeFrame D (hσ).isNondegenerate ψ t q (hball hq))
    {b : StripW1p δ planes 4} (hb : b ∈ T.region) (ξ : ℝ × ℝ → TrineArcFibre)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (b.val : ℝ × ℝ → TrineArcFibre × TrineArcFibre × TrineArcFibre) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ)
    {w : ℝ × ℝ} (hw : w ∈ Floer.openStrip) :
    T.frame b w (stripResidual D (T.map b) w) =
      fderivWithin ℝ ξ Floer.closedStrip w (1, 0) +
        (J₀).chartPushforward ψ.toOpenPartialHomeomorph (ξ w)
          (fderivWithin ℝ ξ Floer.closedStrip w (0, 1)) := by
  let h := T.value_smooth ξ b hξ hjet
  have hξT : MapsTo ξ Floer.closedStrip ψ.target := by
    intro z hz
    exact h ⟨z, hz⟩ ▸ hball (T.value_ball hb ⟨z, hz⟩)
  let v := ψ.symm ∘ ξ
  have hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₃ ∞ v Floer.closedStrip :=
    ψ.symm.contMDiffOn.comp hξ.contMDiffOn hξT
  have hsource : MapsTo v Floer.closedStrip ψ.source := fun _ hz ↦ ψ.toPartialEquiv.map_target (hξT hz)
  have hcoord : EqOn (ψ ∘ v) ξ Floer.closedStrip :=
    fun _ hz ↦ ψ.toPartialEquiv.right_inv (hξT hz)
  have hEq : EqOn (fun z : ℝ × ℝ ↦ chordFlow D 0 z.2 (v z))
      (stripMap (T.map b)) Floer.closedStrip := by
    intro z hz
    rw [T.stripMap_eq_tube hb hz, hT, h ⟨z, hz⟩]
    rfl
  have hwc : w ∈ Floer.closedStrip := Ioo_subset_Icc_self hw
  have hnear : Floer.closedStrip ∈ 𝓝 w := mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hw) (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hvd := (hv.mdifferentiableOn (by simp) w hwc).mdifferentiableAt hnear
  let e := chordFlowTangentTransport D (hσ).isNondegenerate (v w) w.2
  let A := partialChartFrame ψ (v w) (hsource hwc)
  have hFlow := chordFlow_movingFrame_stripResidual D (hσ).isNondegenerate (T.map b) v hvd
    (mem_of_superset hnear hEq)
  have hG : (e.symm (stripResidual D (T.map b) w) : TrineArcFibre) =
      Add.add (α := TrineArcFibre) (mfderiv 𝓘(ℝ, ℝ × ℝ) I₃ v w (1, 0))
        ((J₀).toEndomorphism (v w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I₃ v w (0, 1))) := by
    dsimp only at hFlow
    rw [hJψ w.2 hwc (v w) (hsource hwc)] at hFlow
    exact hFlow
  have hframeChange (q : TrineArcFibre) (hq : q ∈ ψ.target) (he : q = ξ w) :
      (chordFlowChartTubeFrame D (hσ).isNondegenerate ψ w.2 q hq : TrineArcFibre ≃L[ℝ] TrineArcFibre) =
        e.symm.trans A := by
    subst q
    rfl
  let q := T.value b ⟨w, hwc⟩
  have hq := T.value_ball hb ⟨w, hwc⟩
  have hF : (T.frame b w : TrineArcFibre ≃L[ℝ] TrineArcFibre) = e.symm.trans A :=
    (T.frame_eq_tubeFrame hb hwc).trans
      ((hFrame w.2 q hq).trans (hframeChange q (hball hq) (h ⟨w, hwc⟩)))
  have hFres : T.frame b w (stripResidual D (T.map b) w) =
      A (e.symm (stripResidual D (T.map b) w)) :=
    DFunLike.congr_fun hF (show TrineArcFibre from stripResidual D (T.map b) w)
  exact hFres.trans ((congrArg (fun z : TrineArcFibre ↦ A z) hG).trans
    (partialChartFrame_stripResidual (J₀) ψ v ξ hv hsource hcoord hw))

omit hH hJ in
/-- On the dense smooth core the completed section is the weighted native residual. -/
theorem trineChordFlow_stationarySection_ae_residual
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ TrineArcFibre}
    (ψ : PartialDiffeomorph I₃ 𝓘(ℝ, TrineArcFibre) TrineProduct TrineArcFibre ∞)
    (hJψ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ ψ.source, ∀ v : TangentSpace I₃ x,
      chordFlowPulledStructure D ambientForm_nondegenerate x t v = (J₀).toEndomorphism x v)
    (T : StripValueTube I₃ (M := TrineProduct) δ planes)
    (hball : closedBall (0 : TrineArcFibre) T.radius ⊆ ψ.target)
    (hT : T.tube = chordFlowChartTube D ψ)
    (hF : ∀ τ : ℝ, ∀ (q : TrineArcFibre) (hq : q ∈ ball (0 : TrineArcFibre) T.radius),
      (T.tube_frame τ q hq : TrineArcFibre ≃L[ℝ] TrineArcFibre) =
        chordFlowChartTubeFrame D (hσ).isNondegenerate ψ τ q
          (hball (ball_subset_closedBall hq)))
    {b : StripW1p δ planes 4} (hb : b ∈ T.core) :
    (T.stationarySection (J₀) ψ hball b : ℝ × ℝ → TrineArcFibre) =ᵐ[volume.restrict Floer.openStrip]
      fun w ↦ Real.exp (δ * |w.1|) • T.frame b w (stripResidual D (T.map b) w) := by
  obtain ⟨ξ, hξ, hjet⟩ := T.core_realized hb
  have hread : ∀ w ∈ Floer.closedStrip, T.fullBoundedValue b w = ξ w :=
    fun _ hw ↦ T.fullBoundedValue_smooth ξ b hξ hjet hw
  have hnorm : ‖T.fullBoundedValue b‖ < T.radius := by
    rw [T.norm_fullBoundedValue]
    exact hb.1
  have hsec := Native.Slice.Block.stripNonlinearSection_smoothCore δ planes 4 T.fullBoundedValue
    ((J₀).chartPushforward ψ.toOpenPartialHomeomorph) T.radius
    (T.stationary_coefficient_smooth (J₀) ψ hball).continuousOn ξ b hnorm hread hjet
  have hopen : MeasurableSet Floer.openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
  filter_upwards [hsec, ae_restrict_mem hopen] with w hw hmem
  exact hw.trans (congrArg (Real.exp (δ * |w.1|) • ·)
    (trineChordFlow_tube_frame_residual D ψ hJψ T
      (ball_subset_closedBall.trans hball) hT hF hb.1 ξ hξ hjet hmem).symm)

omit hH hJ in
/-- At a prescribed positive weight the actual charts and principal inverses
realize every stationary strip as a regular zero of its nonlinear section. -/
private theorem trineHeight_stationaryRegularity_of_charts_at_weight
    (δ : ℝ) (hδ : 0 < δ)
    (hcharts : ∀ g : C,
      ∃ (ψ : PartialDiffeomorph I₃ 𝓘(ℝ, TrineArcFibre) TrineProduct TrineArcFibre ∞)
        (hx : g.val chordStart ∈ ψ.source) (Q₀ Q₁ : Submodule ℝ TrineArcFibre),
        ψ (g.val chordStart) = 0 ∧
        partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel I₃ (g.val chordStart) ∧
        ψ.toOpenPartialHomeomorph.IsImage globalTrine Q₀ ∧
        ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) Q₁ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ ψ.source, ∀ v : TangentSpace I₃ x,
          chordFlowPulledStructure D ambientForm_nondegenerate x t v = (J₀).toEndomorphism x v)
    (hinv : ∀ (g : C)
      (ψ : PartialDiffeomorph I₃ 𝓘(ℝ, TrineArcFibre) TrineProduct TrineArcFibre ∞)
      (hx : g.val chordStart ∈ ψ.source),
      partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel I₃ (g.val chordStart) →
      ∀ {Q₀ Q₁ : Submodule ℝ TrineArcFibre},
        ψ.toOpenPartialHomeomorph.IsImage globalTrine Q₀ →
        ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) Q₁ →
        (Native.Slice.Block.stripConstantPrincipal
          (prescribedHeight_stationaryStructure D g).toLinearMap.toContinuousLinearMap
          δ (fun side _ ↦ if side then Q₁ else Q₀) 4).IsInvertible) :
      ∀ (input output : C) (u : Floer.Strip D input output), ¬u.Nonstationary →
        ∃ c : StripSectionChart D input output 4 δ,
          c.SectionRealized D input output (B false) (B true) ∧
          0 ∈ c.core ∧ c.map 0 = u.map ∧ c.sectionMap 0 = 0 ∧
          HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap 0) 0 ∧
          (fderiv ℝ c.sectionMap 0).IsInvertible ∧
          (fderiv ℝ c.sectionMap 0).IsFredholm ∧
          Surjective (fderiv ℝ c.sectionMap 0) ∧ (fderiv ℝ c.sectionMap 0).index = 0 := by
  choose ψ hx Q₀ Q₁ h0 hframe hL₀ hL₁ hlocal using hcharts
  intro input output u hu
  obtain ⟨T, hball, hT, hTF, hSide, hStationary, hNorm⟩ :=
    exists_trineChordFlow_stationaryTube D input (ψ input) (hx input) (h0 input)
      (hL₀ input) (hL₁ input) δ hδ.le
  let c := T.stationarySectionChart J₀ (ψ input) hball D input output
  have hReal : c.SectionRealized D input output (B false) (B true) :=
    T.stationarySectionChart_realized_of_residual J₀ (ψ input) hball D input output
      (B false) (B true) (trineArcBrane_support false) (trineArcBrane_support true) hδ
      (fun b hb ↦ trineChordFlow_stationarySection_ae_residual D
        (ψ input) (hlocal input) T hball hT hTF hb)
      (fun b hb s v ↦ (hSide b hb.1 s v).1)
      (fun b hb s v ↦ (hSide b hb.1 s v).2) hNorm
  have hCoeff := prescribedHeight_normalizedChart_structure_zero D input
    (ψ input) (hx input) (h0 input) (hframe input)
  have hD := T.stationarySection_hasFDerivAt_zero J₀ (ψ input) hball
  have hInv : (fderiv ℝ c.sectionMap 0).IsInvertible := by
    change (fderiv ℝ (T.stationarySection J₀ (ψ input) hball) 0).IsInvertible
    rw [hD.fderiv, hCoeff]
    exact hinv input (ψ input) (hx input) (hframe input) (hL₀ input) (hL₁ input)
  exact ⟨c, hReal, T.zero_mem_core, hStationary output u hu,
    T.stationarySection_zero J₀ (ψ input) hball, hD.differentiableAt.hasFDerivAt,
    hInv, hInv.isFredholm, hInv.bijective.surjective,
    ContinuousLinearMap.index_eq_zero_of_bijective _ hInv.bijective⟩

omit hJ in
/-- Simultaneous charts with round pulled structure give the actual stationary
native sections at one common interval of growing weights. -/
private theorem exists_prescribedHeight_stationaryRegularity_of_charts
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hcharts : ∀ g : C,
      ∃ (ψ : PartialDiffeomorph I₃ 𝓘(ℝ, TrineArcFibre) TrineProduct TrineArcFibre ∞)
        (hx : g.val chordStart ∈ ψ.source) (Q₀ Q₁ : Submodule ℝ TrineArcFibre),
        ψ (g.val chordStart) = 0 ∧
        partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel I₃ (g.val chordStart) ∧
        ψ.toOpenPartialHomeomorph.IsImage globalTrine Q₀ ∧
        ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) Q₁ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ ψ.source, ∀ v : TangentSpace I₃ x,
          chordFlowPulledStructure D ambientForm_nondegenerate x t v = (J₀).toEndomorphism x v) :
    ∃ η > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ (input output : C) (u : Floer.Strip D input output), ¬u.Nonstationary →
        ∃ c : StripSectionChart D input output 4 δ,
          c.SectionRealized D input output (B false) (B true) ∧
          0 ∈ c.core ∧ c.map 0 = u.map ∧ c.sectionMap 0 = 0 ∧
          HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap 0) 0 ∧
          (fderiv ℝ c.sectionMap 0).IsInvertible ∧
          (fderiv ℝ c.sectionMap 0).IsFredholm ∧
          Surjective (fderiv ℝ c.sectionMap 0) ∧ (fderiv ℝ c.sectionMap 0).index = 0 := by
  obtain ⟨η, hη, hinv⟩ := exists_trineHeight_uniform_smallWeight_principal_isInvertible ε hε hπ
  refine ⟨η, hη, fun δ hδ hsmall ↦ ?_⟩
  apply trineHeight_stationaryRegularity_of_charts_at_weight D δ hδ hcharts
  intro g ψ hx hF Q₀ Q₁ hQ₀ hQ₁
  exact hinv D hH g ψ hx hF hQ₀ hQ₁ δ (by rwa [abs_of_pos hδ])

/-- The actual stationary native section is regular for every globally round
height datum, at one common interval of positive growing weights. -/
theorem exists_prescribedHeight_stationaryRegularity (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ η > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ (input output : C) (u : Floer.Strip D input output), ¬u.Nonstationary →
        ∃ c : StripSectionChart D input output 4 δ,
          c.SectionRealized D input output (B false) (B true) ∧
          0 ∈ c.core ∧ c.map 0 = u.map ∧ c.sectionMap 0 = 0 ∧
          HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap 0) 0 ∧
          (fderiv ℝ c.sectionMap 0).IsInvertible ∧
          (fderiv ℝ c.sectionMap 0).IsFredholm ∧
          Surjective (fderiv ℝ c.sectionMap 0) ∧ (fderiv ℝ c.sectionMap 0).index = 0 := by
  apply exists_prescribedHeight_stationaryRegularity_of_charts D ε hH hε hπ
  intro g
  obtain ⟨ψ, hx, Q₀, Q₁, h0, hframe, hL₀, hL₁⟩ :=
    exists_normalized_prescribedHeightChordChart D ε hH hε hπ g
  exact ⟨ψ, hx, Q₀, Q₁, h0, hframe, hL₀, hL₁,
    fun t _ x _ v ↦ prescribedHeight_pulledStructure D ε hH hJ t x v⟩

omit hH hJ in
/-- Stationary regularity for the concrete globally round height datum. -/
theorem exists_heightData_stationaryRegularity (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ η > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ (input output : HamiltonianChord (heightData ε) globalTrine globalEquators)
        (u : Floer.Strip (heightData ε) input output), ¬u.Nonstationary →
        ∃ c : StripSectionChart (heightData ε) input output 4 δ,
          c.SectionRealized (heightData ε) input output (B false) (B true) ∧
          0 ∈ c.core ∧ c.map 0 = u.map ∧ c.sectionMap 0 = 0 ∧
          HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap 0) 0 ∧
          (fderiv ℝ c.sectionMap 0).IsInvertible ∧
          (fderiv ℝ c.sectionMap 0).IsFredholm ∧
          Surjective (fderiv ℝ c.sectionMap 0) ∧ (fderiv ℝ c.sectionMap 0).index = 0 :=
  exists_prescribedHeight_stationaryRegularity (heightData ε) ε
    (heightData_hamiltonian ε) (heightData_structure ε) hε hπ

end JainFirst.Pairwise.TrineAmbient
