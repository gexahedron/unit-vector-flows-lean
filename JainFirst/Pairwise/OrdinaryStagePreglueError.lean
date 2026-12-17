module

public import JainFirst.Pairwise.OrdinaryStagePreglueBackground
public import JainFirst.Pairwise.OrdinaryStagePreglueResidual
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.OrdinaryStagePreglueBase
import all JainFirst.Pairwise.OrdinaryStagePreglue

/-!
# Restored original-weight error at the literal ordinary-stage preglue

The middle-chart estimate is transported into the actual completed
equation at the same physical preglue. The comparison constant is chosen
on the fixed middle-chart ball before the neck parameter. The geometric
centre frame is an isometry, even though its tube may depend on the neck.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.OrdinaryStagePreglue

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace CoefficientSection

variable {G φ} {axes : Dart E → Vec3} {s : Finset E}
  {m : MixedStageCompatibleCoreMap G s}
  {T : StripProductTransport (m.straightened axes)}
  {A : StripData (sphereProductForm (Dart E))} {δ : ℝ}
  (C : CoefficientSection G φ axes m T A δ)

local notation "Fp" => mixedStageCompatibleCoreSpatialZerothResidual G φ axes m A.complexStructure

/-- The centre coefficient is an actual continuous function, obtained
from the bounded geometric background and the smooth finite coefficients. -/
theorem continuous_centreResidual : Continuous (fun z : Point ↦ Fp (C.background z, 0)) :=
  C.residual_smooth.continuousOn.comp_continuous
    (C.background.continuous.prodMk continuous_const)
    (fun z ↦ ⟨C.background_mem (subset_closure (mem_range_self z)),
      mem_ball_self C.tube.radius_pos⟩)

/-- Construct the actual L4 centre term from pointwise domination by an
already constructed target element. No section or offset identity is assumed. -/
theorem exists_offset_of_ae_norm_bound
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : StripLp (E := Z) 4) {M : ℝ}
    (hBound : ∀ᵐ z ∂μ,
      ‖Real.exp (δ * |z.1|) • Fp (C.background z, 0)‖ ≤ M * ‖e z‖) :
    ∃ offset : StripLp (E := Fibre) 4,
      (offset : Point → Fibre) =ᵐ[μ]
        (fun z ↦ Real.exp (δ * |z.1|) • Fp (C.background z, 0)) ∧
      ‖C.equation offset 0‖ ≤ M * ‖e‖ := by
  let f (z : Point) := Real.exp (δ * |z.1|) • Fp (C.background z, 0)
  have hCont : Continuous f := by
    have h : Continuous (fun z : Point ↦ Real.exp (δ * |z.1|)) := by fun_prop
    exact h.smul C.continuous_centreResidual
  have hMem := ((Lp.memLp e).norm.const_mul M).of_le hCont.aestronglyMeasurable (by
    filter_upwards [hBound] with z hz
    exact hz.trans (le_abs_self _))
  refine ⟨hMem.toLp f, hMem.coeFn_toLp, ?_⟩
  rw [C.equation_zero]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hMem.coeFn_toLp, hBound] with z h₀ h₁
  rwa [h₀]

/-- Finite original factors give one actual centre offset and the sum of
their established error bounds, in the unchanged whole-product target. -/
theorem exists_offset_of_finite_norm_bound
    {ι Z : Type} [Fintype ι] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : ι → StripLp (E := Z) 4) (M : ι → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hBound : ∀ᵐ z ∂μ,
      ‖Real.exp (δ * |z.1|) • Fp (C.background z, 0)‖ ≤ ∑ j, M j * ‖e j z‖) :
    ∃ offset : StripLp (E := Fibre) 4,
      (offset : Point → Fibre) =ᵐ[μ]
        (fun z ↦ Real.exp (δ * |z.1|) • Fp (C.background z, 0)) ∧
      ‖C.equation offset 0‖ ≤ ∑ j, M j * ‖e j‖ := by
  classical
  let n (j : ι) : StripLp (E := ℝ) 4 :=
    (Lp.memLp (e j)).norm.toLp (fun z ↦ ‖e j z‖)
  have hn (j : ι) : (n j : Point → ℝ) =ᵐ[μ] fun z ↦ ‖e j z‖ :=
    (Lp.memLp (e j)).norm.coeFn_toLp
  have hnNorm (j : ι) : ‖n j‖ ≤ ‖e j‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hn j] with z hz
    rw [hz, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  let envelope : StripLp (E := ℝ) 4 := ∑ j, M j • n j
  have hComponent (j : ι) : ((M j • n j : StripLp (E := ℝ) 4) : Point → ℝ) =ᵐ[μ]
      fun z ↦ M j * ‖e j z‖ := by
    filter_upwards [Lp.coeFn_smul (M j) (n j), hn j] with z hz hj
    simpa only [Pi.smul_apply, smul_eq_mul, hj] using hz
  have hEnvelope : (envelope : Point → ℝ) =ᵐ[μ] fun z ↦ ∑ j, M j * ‖e j z‖ := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j ↦ M j • n j),
      Filter.eventually_all.2 hComponent] with z hz hj
    rw [Finset.sum_apply] at hz
    exact hz.trans (Finset.sum_congr rfl fun j _ ↦ hj j)
  have hDom : ∀ᵐ z ∂μ,
      ‖Real.exp (δ * |z.1|) • Fp (C.background z, 0)‖ ≤ 1 * ‖envelope z‖ := by
    filter_upwards [hBound, hEnvelope] with z hz he
    rw [one_mul, he, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM j) (norm_nonneg _))]
    exact hz
  obtain ⟨offset, hOffset, hNorm⟩ := C.exists_offset_of_ae_norm_bound envelope hDom
  refine ⟨offset, hOffset, ?_⟩
  rw [one_mul] at hNorm
  refine hNorm.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hM j)]
  exact mul_le_mul_of_nonneg_left (hnNorm j) (hM j)

end CoefficientSection

variable {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL)

/-- For each original height stage, the literal preglue carries the actual
restored native equation. Its value at zero is exponentially small at the
unchanged weight, with the rate and middle-chart comparison chosen before
the neck. Every displaced core state realizes the original physical PDE. -/
theorem exists_heightStage_restoredPreglue_error {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : HeightStage G s)
    (input middle output : mixedStageChord G (P.data s) s)
    (c : ChartAt G φ P s middle) :
    ∃ κ > (0 : ℝ), δ < κ ∧
      ∀ (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
      ∃ K > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∃ (m : C(Square, Pt)) (hm : PhysicalPreglue G φ P c u v R m)
        (T : StripProductTransport ((FullPhysicalPreglue.core G hm.2).straightened axes))
        (C : CoefficientSection G φ axes (FullPhysicalPreglue.core G hm.2) T (P.data s) δ)
        (offset : StripLp (E := Fibre) 4),
        (offset : Point → Fibre) =ᵐ[μ] (fun z ↦ Real.exp (δ * |z.1|) •
          mixedStageCompatibleCoreSpatialZerothResidual G φ axes
            (FullPhysicalPreglue.core G hm.2) (P.data s).complexStructure (C.background z, 0)) ∧
        ‖C.equation offset 0‖ ≤ K * Real.exp (-(κ * R)) ∧
        (C.chart input output offset).SectionRealized (P.data s) input output
          (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane s) := by
  obtain ⟨κ, hκ, hδκ, r, hr, hBall, hPreglue⟩ :=
    exists_weightedPhysicalPreglue G φ P hw hs input middle output c
  obtain ⟨M, hM, hFrame⟩ :=
    exists_chordFlowChartTube_frameNormBounds (P.data s) hω c.chart hBall
  refine ⟨κ, hκ, hδκ, fun u v ↦ ?_⟩
  obtain ⟨K, hK, hEventually⟩ := hPreglue u v
  refine ⟨M * K, mul_pos hM hK, ?_⟩
  filter_upwards [hEventually] with R hR
  obtain ⟨m, e, hm, _, hEtaBall, _, _, _, heNorm, hTarget, he⟩ := hR
  obtain ⟨T, ⟨C⟩⟩ := exists_preglueCoefficientSection G φ P hw hs hm.2
  have hBound : ∀ᵐ z ∂μ,
      ‖Real.exp (δ * |z.1|) •
        mixedStageCompatibleCoreSpatialZerothResidual G φ axes (FullPhysicalPreglue.core G hm.2)
          (P.data s).complexStructure (C.background z, 0)‖ ≤ M * ‖e z‖ := by
    filter_upwards [he, ae_restrict_mem
      (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hez hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), C.centreResidual_norm hz]
    by_cases hwz : z ∈ chordPreglueWindow
    · have hBuffer : z ∈ chordPreglueBuffer :=
        ⟨⟨by linarith [hwz.1.1], by linarith [hwz.1.2]⟩, Ioo_subset_Icc_self hwz.2⟩
      have hη := ball_subset_closedBall (hEtaBall hBuffer)
      have hB := (hFrame z.2 (Ioo_subset_Icc_self hwz.2)
        (chordFlowChartPreglueCoordinate (P.data s)
          (sphereProductForm_isSymplectic D) u v c.chart R z) hη
        (show Fibre from stripResidual (P.data s) m z)).2
      change ‖(show Fibre from stripResidual (P.data s) m z)‖ ≤ M *
        ‖chordFlowChartTubeFrame (P.data s) hω c.chart z.2
          (chordFlowChartPreglueCoordinate (P.data s)
            (sphereProductForm_isSymplectic D) u v c.chart R z) (hTarget hwz)
            (stripResidual (P.data s) m z)‖ at hB
      rw [hez, dite_eq_left hwz, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left hB (Real.exp_nonneg _)).trans_eq (by ring)
    · have hOut : 1 < |z.1| := by
        by_contra h
        have hle : |z.1| ≤ 1 := le_of_not_gt h
        exact hwz ⟨abs_le.mp hle, hz⟩
      have hZero := hm.2.2.2.2.2.2.2.2 z hz hOut
      change stripResidual (P.data s) m z = 0 at hZero
      change Real.exp (δ * |z.1|) * ‖(show Fibre from stripResidual (P.data s) m z)‖ ≤ _
      rw [hZero, norm_zero, mul_zero]
      exact mul_nonneg hM.le (norm_nonneg _)
  obtain ⟨offset, hOffset, hOffsetNorm⟩ := C.exists_offset_of_ae_norm_bound e hBound
  refine ⟨m, hm, T, C, offset, hOffset, ?_, C.chart_realized input output hw.1 offset hOffset⟩
  exact hOffsetNorm.trans ((mul_le_mul_of_nonneg_left heNorm hM.le).trans_eq (by ring))

end JainFirst.Pairwise.OrdinaryStagePreglue
