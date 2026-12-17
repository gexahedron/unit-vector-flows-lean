module

public import JainFirst.Pairwise.TrineSpatialGluingStationaryComparison
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceThreeFrames
public import JainFirst.Native.StripAnalysis.StripExteriorSpliceWeight
public import JainFirst.Native.StripAnalysis.StripEdgeGauge
import all JainFirst.Native.BlockF2FibreFieldTransport

/-!
# The three weighted comparisons with a moving middle frame

Exact physical exterior conjugacy, the literal finite centre model and
vanishing finite stationary defects give all three weighted comparison
estimates. The scalar middle weight cancels exactly; the exterior weight
error decays along the two long patches.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise.TrineGluing

open Floer Floer.V4 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField stripWeightLogDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

local notation "Point" => ℝ × ℝ
local notation "Endo" => E →L[ℝ] E
local notation "Jet" => E × E × E
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Symbol" => Lp (Jet →L[ℝ] E) ∞ ν

omit [CompleteSpace E] in
private theorem eventually_actualExteriorSpliceWeight_small
    (δ : ℝ) (hδ : 0 ≤ δ) (e : Endo) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ s : ℝ, R/16 ≤ |s| →
      s ≠ 0 ∧ (δ/(|s|^2))*‖e‖ ≤ ε := by
  let q := δ*‖e‖/ε
  have hq : 0 ≤ q := by dsimp [q]; positivity
  filter_upwards [eventually_ge_atTop (16*(q+1))] with R hR s hs
  have hqS : q+1 ≤ |s| := (by linarith only [hR] : q+1 ≤ R/16).trans hs
  have hOne : 1 ≤ |s| := by linarith only [hq,hqS]
  have hN : 0 < |s| := zero_lt_one.trans_le hOne
  refine ⟨abs_pos.mp hN,?_⟩
  have hPow : |s| ≤ |s|^2 := by
    rw [pow_two]
    have he := mul_le_mul_of_nonneg_right hOne hN.le
    rwa [one_mul] at he
  have hE : q*ε = δ*‖e‖ := div_mul_cancel₀ _ hε.ne'
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos hN 2)).2
  rw [← hE,mul_comm ε]
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (hqS.trans hPow)) hε.le

omit [CompleteSpace E] in
/-- The actual finite centre tuple and its vanishing stationary defect
supply the weighted three-piece comparison, retaining all first jets of
the actual inverse middle frame. -/
theorem eventually_spatialSplice_modelCommutators_of_finiteDefect
    (δ : ℝ) (hδ : 0 ≤ δ) (eL eR : E ≃L[ℝ] E) (B : ℝ → Point → Endo)
    (A : ℝ → Symbol) (L R : Symbol)
    (Φ : Z × E → E) (𝒥 : E → Endo)
    (b : ℝ → Point → Z × (Point →L[ℝ] Z))
    (hLeft : ∀ᶠ ℓ : ℝ in atTop, ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ 0 →
      ∀ j : Jet, A ℓ z (eL.symm j.1,eL.symm j.2.1,eL.symm j.2.2) =
        eL.symm (L (z+(ℓ,0)) j))
    (hRight : ∀ᶠ ℓ : ℝ in atTop, ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ 2 →
      ∀ j : Jet, A ℓ z (eR.symm j.1,eR.symm j.2.1,eR.symm j.2.2) =
        eR.symm (R (z+(-ℓ,0)) j))
    (hMiddle : ∀ᶠ ℓ : ℝ in atTop, ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ 1 →
      ∃ J K : Endo, (∀ j : Jet, A ℓ z j = j.2.1+J j.2.2+K j.1) ∧
        compactSpliceCentreModel Φ 𝒥 (b ℓ z) =
          (J,K,(B ℓ z).inverse,fderiv ℝ (fun q ↦ (B ℓ q).inverse) z))
    (hDefect : ∀ ε > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop, ∀ z ∈ Floer.closedStrip,
      |z.1| ≤ ℓ/2 →
      ‖(compactSpliceStationaryDefect Φ 𝒥 (b ℓ z)).1‖ +
        ‖(compactSpliceStationaryDefect Φ 𝒥 (b ℓ z)).2‖ < ε) :
    let models := (![stripDirectionalSymbol L (-δ),stripSmoothWeightSpliceSymbol (constantStripJetSymbol (𝒥 0)) δ,
      stripDirectionalSymbol R δ] : Fin 3 → Symbol)
    ∀ ε > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop, ∀ i : Fin 3, ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ i →
      ‖(stripSmoothWeightSpliceSymbol (A ℓ) δ z).comp
        (stripFibreJetField (spatialSpliceToWholeFrame eL eR (B ℓ) i) z)-
       (spatialSpliceToWholeFrame eL eR (B ℓ) i z).comp (models i (z+((![ℓ,0,-ℓ] : Fin 3 → ℝ) i,0)))‖ ≤ ε := by
  dsimp only
  intro ε hε
  let aL := eL.symm.toContinuousLinearMap
  let aR := eR.symm.toContinuousLinearMap
  filter_upwards [hLeft,hRight,hMiddle,hDefect ε hε,eventually_ge_atTop (1 : ℝ),
    eventually_actualExteriorSpliceWeight_small δ hδ aL hε,
    eventually_actualExteriorSpliceWeight_small δ hδ aR hε]
    with ℓ hL hR hM hDef hℓ hOuterL hOuterR i
  let A' := stripSmoothWeightSpliceSymbol (A ℓ) δ
  have hA' := stripSmoothWeightSpliceSymbol_ae (A ℓ) δ
  fin_cases i
  · have he := (measurePreserving_nativeStripShift ℓ).quasiMeasurePreserving.tendsto_ae.eventually
      (stripDirectionalSymbol_ae L (-δ))
    filter_upwards [hA',hL,he] with z hA₀ hL₀ hL' hz
    have hzL : z.1 < -ℓ/16 := hz
    have hzn : z.1 < 0 := by linarith only [hℓ,hzL]
    have hLarge : ℓ/16 ≤ |z.1| := by
      rw [abs_of_neg hzn]
      linarith only [hzL]
    change ‖(A' z).comp (stripFibreJetField (fun _ : Point ↦ aL) z) -
      aL.comp (stripDirectionalSymbol L (-δ) (z+(ℓ,0)))‖ ≤ ε
    exact (norm_exteriorSpliceWeight_commutator_le z aL (A' z) (A ℓ z)
      (stripDirectionalSymbol L (-δ) (z+(ℓ,0))) (L (z+(ℓ,0))) hδ
      (hOuterL z.1 hLarge).1 (hL₀ hz) hA₀ (fun j ↦ by
        rw [ite_eq_right (not_le_of_gt hzn)]
        exact hL' j)).trans (hOuterL z.1 hLarge).2
  · filter_upwards [hA',hM,stripSmoothWeightSpliceSymbol_ae (constantStripJetSymbol (𝒥 0)) δ,
      constantStripJetSymbol_ae (𝒥 0),
      ae_restrict_mem ((isOpen_Ioo.preimage continuous_snd).measurableSet : MeasurableSet openStrip)]
      with z hA₀ hM₀ hStat hStat₀ hzo hz
    obtain ⟨J,K,hRead,hCentre⟩ := hM₀ hz
    let W (p : Point) := (B ℓ p).inverse
    change ‖(A' z).comp (stripFibreJetField W z)-
      (W z).comp (stripSmoothWeightSpliceSymbol (constantStripJetSymbol (𝒥 0)) δ (z+(0,0)))‖ ≤ ε
    rw [show ((0,0) : Point) = 0 from rfl,add_zero]
    have hCompare := norm_commonWeight_spliceSymbol_comparison_le W z (A' z)
      (stripSmoothWeightSpliceSymbol (constantStripJetSymbol (𝒥 0)) δ z) J (𝒥 0) K
      (stripWeightLogDerivative δ z.1)
      (fun j ↦ (hA₀ j).trans (by rw [hRead j]))
      (fun j ↦ (hStat j).trans (by rw [hStat₀ j]))
    have hSum : ‖(compactSpliceStationaryDefect Φ 𝒥 (b ℓ z)).1‖ +
        ‖(compactSpliceStationaryDefect Φ 𝒥 (b ℓ z)).2‖ =
        ‖fderiv ℝ W z (1,0) + J.comp (fderiv ℝ W z (0,1)) + K.comp (W z)‖ +
          ‖J.comp (W z) - (W z).comp (𝒥 0)‖ := by
      rw [compactSpliceStationaryDefect,hCentre]
    rw [← hSum] at hCompare
    have hs : |z.1| < 7*ℓ/16 := hz
    exact hCompare.trans (hDef z (Ioo_subset_Icc_self hzo) (by linarith)).le
  · have he := (measurePreserving_nativeStripShift (-ℓ)).quasiMeasurePreserving.tendsto_ae.eventually
      (stripDirectionalSymbol_ae R δ)
    filter_upwards [hA',hR,he] with z hA₀ hR₀ hR' hz
    have hzR : ℓ/16 < z.1 := hz
    have hzp : 0 < z.1 := by linarith only [hℓ,hzR]
    have hLarge : ℓ/16 ≤ |z.1| := hzR.le.trans_eq (abs_of_pos hzp).symm
    change ‖(A' z).comp (stripFibreJetField (fun _ : Point ↦ aR) z) -
      aR.comp (stripDirectionalSymbol R δ (z+(-ℓ,0)))‖ ≤ ε
    exact (norm_exteriorSpliceWeight_commutator_le z aR (A' z) (A ℓ z)
      (stripDirectionalSymbol R δ (z+(-ℓ,0))) (R (z+(-ℓ,0))) hδ
      (hOuterR z.1 hLarge).1 (hR₀ hz) hA₀ (fun j ↦ by
        rw [ite_eq_left hzp.le]
        exact hR' j)).trans (hOuterR z.1 hLarge).2


end JainFirst.Pairwise.TrineGluing
