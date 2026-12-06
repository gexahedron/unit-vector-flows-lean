module

public import Mathlib.MeasureTheory.Function.Holder
public import JainFirst.Unconditional.Gluing.StripTranslationContinuity
public import JainFirst.Pairwise.TrineHeightGluingSplicedSource
public import JainFirst.Floer.V4.PairExistence.SpatialStripWeakEquation
public import JainFirst.Pairwise.TrineSpatialNativeTranslationField

/-! Compact phase tests on full raw splice jets. The test, not the
primal state, is translated in the conjugate integrability space. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis
  JainFirst.Unconditional.Gluing GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "qDual" => ENNReal.ofReal (4 / 3)
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ qDual) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
local instance : (qDual).HolderConjugate 4 := by
  rw [ENNReal.holderConjugate_iff, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (4 / 3)⁻¹)
      (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)]
  norm_num

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A fixed compact interior smooth covector in the original fibre
trivialization, presented as a fixed covector multiplied by a smooth bump. -/
structure InteriorPhaseTest (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  cutoff : Point → ℝ
  smooth : ContDiff ℝ ∞ cutoff
  compact : HasCompactSupport cutoff
  interior : tsupport cutoff ⊆ openStrip
  covector : E →L[ℝ] ℝ

local notation "Raw" => Lp (E × E × E) 4 ν

def scalarUnweightField (δ : ℝ) (z : Point) : ℝ →L[ℝ] ℝ :=
  Real.exp (-δ * |z.1|) • ContinuousLinearMap.id ℝ ℝ

theorem memLp_scalarUnweightField (δ : ℝ) (hδ : 0 ≤ δ) :
    MemLp (scalarUnweightField δ) ∞ ν := by
  have hc : Continuous (scalarUnweightField δ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).smul continuous_const
  refine memLp_top_of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
  rw [scalarUnweightField, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_id_le).trans ?_
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (abs_nonneg _))

def scalarUnweightCoefficient (δ : ℝ) (hδ : 0 ≤ δ) : Lp (ℝ →L[ℝ] ℝ) ∞ ν :=
  (memLp_scalarUnweightField δ hδ).toLp (scalarUnweightField δ)

/-- The first coordinate of the weighted jet, paired with a fixed model
covector and divided by exactly the growing weight. -/
def scalarRawRead (δ : ℝ) (hδ : 0 ≤ δ) (ℓ : E →L[ℝ] ℝ) : Raw →L[ℝ] Lp ℝ 4 ν :=
  (Lp.operatorMultiplication 4 (scalarUnweightCoefficient δ hδ)).comp
    ((ℓ.comp (ContinuousLinearMap.fst ℝ E (E × E))).compLpL 4 ν)

theorem scalarRawRead_ae (δ : ℝ) (hδ : 0 ≤ δ) (ℓ : E →L[ℝ] ℝ) (v : Raw) :
    scalarRawRead δ hδ ℓ v =ᵐ[ν]
      fun z ↦ Real.exp (-δ * |z.1|) * ℓ ((v z).1) := by
  let L := ℓ.comp (ContinuousLinearMap.fst ℝ E (E × E))
  let y := L.compLpL 4 ν v
  have hc := (memLp_scalarUnweightField δ hδ).coeFn_toLp
  filter_upwards [Lp.operatorMultiplication_ae (scalarUnweightCoefficient δ hδ) y,
    L.coeFn_compLpL v, hc] with z hmul hread hfield
  change (Lp.operatorMultiplication 4 (scalarUnweightCoefficient δ hδ) y) z = _
  rw [hmul]
  change ((memLp_scalarUnweightField δ hδ).toLp (scalarUnweightField δ)) z (y z) = _
  rw [hfield]
  have hy : y z = ℓ ((v z).1) := hread
  rw [hy]
  rfl

namespace InteriorPhaseTest

variable (K : InteriorPhaseTest E)

theorem cutoff_memLp : MemLp K.cutoff qDual ν :=
  K.smooth.continuous.memLp_of_hasCompactSupport K.compact

def shiftedTest (a : ℝ) : Lp ℝ qDual ν :=
  nativeStripTranslateLp qDual a (K.cutoff_memLp.toLp K.cutoff)

private theorem shiftedTest_ae (a : ℝ) :
    K.shiftedTest a =ᵐ[ν] fun z ↦ K.cutoff (z + (a, 0)) :=
  (nativeStripTranslateLp_ae qDual a _).trans
    ((measurePreserving_nativeStripShift a).quasiMeasurePreserving.ae_eq_comp
      K.cutoff_memLp.coeFn_toLp)

/-- On the fixed full jet space, the shifted test covector reads the
first, unweighted physical model coordinate; no trace-domain projection
or choice of one tube is involved. -/
def ambientFunctional (δ : ℝ) (hδ : 0 ≤ δ) (a : ℝ) (e : E ≃L[ℝ] E) : Raw →L[ℝ] ℝ :=
  (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).lpPairing ν qDual 4)
      (K.shiftedTest a)).comp (scalarRawRead δ hδ (K.covector.comp e.toContinuousLinearMap))

theorem ambientFunctional_apply (δ : ℝ) (hδ : 0 ≤ δ) (a : ℝ) (e : E ≃L[ℝ] E) (x : Raw) :
    K.ambientFunctional δ hδ a e x =
      ∫ z, K.cutoff (z + (a, 0)) *
        (Real.exp (-δ * |z.1|) * K.covector (e ((x z).1))) ∂ν := by
  unfold ambientFunctional
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [K.shiftedTest_ae a,
    scalarRawRead_ae δ hδ (K.covector.comp e.toContinuousLinearMap) x] with z htest hread
  rw [htest, hread]
  rfl

/-- Dual norm continuity at every neck comes from strong translation of
the test, not of all possible primal states in the source unit ball. -/
theorem continuous_ambientFunctional (δ : ℝ) (hδ : 0 ≤ δ) (e : E ≃L[ℝ] E) :
    Continuous (fun a ↦ K.ambientFunctional δ hδ a e) := by
  have hShift : Continuous K.shiftedTest :=
    continuous_nativeStripTranslateLp (by simp : qDual ≠ ⊤) _
  let pair : Lp ℝ qDual ν →L[ℝ] (Lp ℝ 4 ν →L[ℝ] ℝ) :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).lpPairing ν qDual 4
  let read : Raw →L[ℝ] Lp ℝ 4 ν :=
    scalarRawRead δ hδ (K.covector.comp e.toContinuousLinearMap)
  have hc : Continuous (fun _ : ℝ ↦ read) := continuous_const
  have hp : Continuous (fun a : ℝ ↦ pair (K.shiftedTest a)) := pair.continuous.comp hShift
  exact hp.clm_comp hc

/-- Read exactly the original tube's model coordinate on every state,
not just a smooth test state or a solution. -/
theorem ambientFunctional_apply_tube
    {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {δ : ℝ} (hδ : 0 ≤ δ) {planes : Bool → ℝ → Submodule ℝ E}
    (T : SpatialStripTube I (M := M) δ planes) (x : StripW1p δ planes 4)
    (a : ℝ) (e : E ≃L[ℝ] E) :
    K.ambientFunctional δ hδ a e x.val =
      ∫ z, K.cutoff (z + (a, 0)) * K.covector (e (T.fullBoundedValue x z)) ∂ν := by
  rw [K.ambientFunctional_apply]
  apply integral_congr_ae
  filter_upwards [T.fullBoundedValue_ae x] with z hz
  rw [hz, map_smul, map_smul, smul_eq_mul]

/-- The ambient pairing also reads the literal compact smooth test jets. -/
theorem ambientFunctional_apply_smoothJet
    {δ : ℝ} (hδ : 0 ≤ δ) {ξ : Point → E} {x : Raw}
    (hRaw : (x : Point → E × E × E) =ᵐ[ν] stripJet δ ξ)
    (a : ℝ) (e : E ≃L[ℝ] E) :
    K.ambientFunctional δ hδ a e x =
      ∫ z, K.cutoff (z + (a, 0)) * K.covector (e (ξ z)) ∂ν := by
  rw [K.ambientFunctional_apply]
  apply integral_congr_ae
  filter_upwards [hRaw] with z hz
  have hVal : (x z).1 = Real.exp (δ * |z.1|) • ξ z := congrArg Prod.fst hz
  rw [hVal, map_smul, map_smul, smul_eq_mul]
  have hCancel : Real.exp (-δ * |z.1|) * Real.exp (δ * |z.1|) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [← mul_assoc (Real.exp (-δ * |z.1|)), hCancel, one_mul]

/-- After identifying each varying source by its selected original gauge,
the two-variable expression is continuous in the dual of the fixed
source. Here the shift can be either original component sign. -/
theorem continuous_restricted_comp_sourceEquiv
    {A : Type} [TopologicalSpace A] [CompleteSpace E]
    {planes : A → Bool → ℝ → Submodule ℝ E} {a₀ : A}
    (G : ContinuousWeightedSourceGaugeFamily planes a₀) (δ : ℝ) (hδ : 0 ≤ δ)
    (shift : G.neighborhood → ℝ) (hShift : Continuous shift) (e : E ≃L[ℝ] E) :
    Continuous (fun a : G.neighborhood ↦
      ((K.ambientFunctional δ hδ (shift a) e).comp (StripW1p δ (planes a.val) 4).subtypeL).comp
        ((G.gauge a).sourceEquiv δ hδ 4).toContinuousLinearMap) := by
  have h := ((K.continuous_ambientFunctional δ hδ e).comp hShift).clm_comp
    (G.continuous_sourceEquiv_reader δ hδ 4)
  exact h.congr fun a ↦ (ContinuousLinearMap.comp_assoc _ _ _).symm

end InteriorPhaseTest

/-- Each original component admits a fixed, smooth interior covector
whose phase derivative on the physical translate is exactly one. -/
theorem exists_normalized_component_test
    {D : StripData trineProductForm} {i o : HamiltonianChord D globalTrine globalEquators}
    {δ : ℝ} (u : Strip D i o) (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (S : SpatialStripTube I₃ (M := TrineProduct) δ
      (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
    (hTube : S.compactTube = trineSpatialCompactTube u.map T) (hu : u.Nonstationary) :
    ∃ K : InteriorPhaseTest Fibre,
      (∀ z, 0 ≤ K.cutoff z) ∧
      (∫ z, K.cutoff z * K.covector (trineSpatialNativeTranslationField u T z)) = 1 := by
  obtain ⟨β, hβ, hβc, ℓ, hβi, hβn, h⟩ :=
    exists_trineSpatialNativeTranslationTest u T S hTube hu
  exact ⟨⟨β, hβ, hβc, hβi, ℓ⟩, hβn, h⟩

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
