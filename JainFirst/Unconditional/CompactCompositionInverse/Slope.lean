module

public import JainFirst.Unconditional.CompactCompositionInverse.Patches
public import JainFirst.Unconditional.CompactCompositionInverse.Directional

/-! On each exterior patch the weight commutator is scalar even for variable comparison frames. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Jet" => (V × V × V)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν
local notation "Endo" => (V →L[ℝ] V)


local notation "value" => (ContinuousLinearMap.fst ℝ V (V × V))

theorem variable_exterior_weight (z : Point) (B : Point → Endo)
    (A A₀ N N₀ : Jet →L[ℝ] V) {δ : ℝ} (hδ : 0 ≤ δ) (hz : z.1 ≠ 0)
    (hFrames : ∀ j : Jet, A₀ (stripFibreJetField B z j) = B z (N₀ j))
    (hA : ∀ j : Jet, A j = A₀ j-stripWeightLogDerivative δ z.1 • j.1)
    (hN : ∀ j : Jet, N j = N₀ j-(if 0 ≤ z.1 then δ else -δ) • j.1) :
    ‖A.comp (stripFibreJetField B z)-(B z).comp N‖ ≤
      (δ/(|z.1|^2))*‖B z‖ := by
  let a := if 0 ≤ z.1 then δ else -δ
  let b := stripWeightLogDerivative δ z.1
  have hId : A.comp (stripFibreJetField B z)-(B z).comp N =
      (a-b) • (B z).comp value := by
    apply ContinuousLinearMap.ext
    intro j
    have hV : value j = j.1 := rfl
    have hJ : (stripFibreJetField B z j).1 = B z j.1 := by rw [stripFibreJetField_apply]
    simp only [sub_apply,ContinuousLinearMap.comp_apply,hA,hFrames,hJ,hN,
      map_sub,map_smul,hV,smul_apply,sub_smul]
    change (B z (N₀ j)-b • B z j.1) - (B z (N₀ j)-a • B z j.1) =
      a • B z j.1-b • B z j.1
    abel
  rw [hId,norm_smul,Real.norm_eq_abs,abs_sub_comm]
  have hR := abs_stripWeightLogDerivative_sub_directional_le hδ hz
  have hB := (ContinuousLinearMap.opNorm_comp_le (B z) value).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))
  exact mul_le_mul hR hB (norm_nonneg _) (by positivity)

private theorem far_weight_le {δ ε R x : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hR : 16 * (δ / ε + 1) ≤ R)
    (hx : R / 16 ≤ |x|) : δ / |x| ^ 2 ≤ ε := by
  have hq : 0 ≤ δ / ε := div_nonneg hδ hε.le
  have h₁ : δ / ε + 1 ≤ |x| := by linarith
  have hx₁ : 1 ≤ |x| := by linarith
  have hpos : 0 < |x| := by linarith
  have hsq : |x| ≤ |x| ^ 2 := by nlinarith
  have hdε : δ ≤ ε * |x| := by
    have h := (div_le_iff₀ hε).1 (show δ / ε ≤ |x| by linarith)
    linarith [mul_comm (|x|) ε]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

open JainFirst.Floer.V4

theorem exterior_symbol_defect (S : ℝ → Symbol) (N : Symbol) {δ : ℝ} (hδ : 0 ≤ δ)
    (i : Fin 3) (a : ℝ) (B : ℝ → Point → Endo)
    {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ᶠ R : ℝ in atTop, ∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.openStrip,
      R/16 ≤ |z.1| ∧ a = (if 0 ≤ z.1 then δ else -δ) ∧ ‖B R z‖ ≤ C)
    (hCov : ∀ᶠ R : ℝ in atTop,
      ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch R i → ∀ j : Jet,
        S R z (stripFibreJetField (B R) z j) =
          B R z (N (z + ((![R, 0, -R] : Fin 3 → ℝ) i, 0)) j)) :
    ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch R i →
      ‖(stripSmoothWeightSpliceSymbol (S R) δ z).comp (stripFibreJetField (B R) z) -
        (B R z).comp (stripDirectionalSymbol N a (z+((![R,0,-R] : Fin 3 → ℝ) i,0)))‖ ≤ ε := by
  intro ε hε
  let η := ε/(C+1)
  have he : 0 < η := by dsimp [η]; positivity
  filter_upwards [hB,hCov,eventually_ge_atTop (16 * (δ / η + 1)),eventually_gt_atTop 0]
    with R hb hc hr hr'
  let r := (![R,0,-R] : Fin 3 → ℝ) i
  have hn := (measurePreserving_nativeStripShift r).quasiMeasurePreserving.tendsto_ae.eventually
    (stripDirectionalSymbol_ae N a)
  filter_upwards [stripSmoothWeightSpliceSymbol_ae (S R) δ,hn,hc,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hs hz hq ho hp
  obtain ⟨hl,ha,hbc⟩ := hb z ⟨hp,ho⟩
  have hnz : z.1 ≠ 0 := abs_pos.mp ((by positivity : 0 < R/16).trans_le hl)
  refine (variable_exterior_weight z (B R) _ (S R z) _ (N (z+(r,0))) hδ hnz
    (hq hp) hs (fun j ↦ ?_)).trans ?_
  · rw [← ha]
    exact hz j
  · have hc' : ‖B R z‖ ≤ C + 1 := hbc.trans (le_add_of_nonneg_right zero_le_one)
    refine (mul_le_mul (far_weight_le hδ he hr hl) hc' (norm_nonneg (B R z)) he.le).trans_eq ?_
    exact div_mul_cancel₀ ε (by positivity : C + 1 ≠ 0)

end JainFirst.Native.StripAnalysis
