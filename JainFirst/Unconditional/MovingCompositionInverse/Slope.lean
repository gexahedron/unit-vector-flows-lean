module

public import JainFirst.Unconditional.CompactCompositionInverse.Slope
import all JainFirst.Unconditional.CompactCompositionInverse.Slope

/-! The two translated Hamiltonians contribute a small zeroth-order operator
in addition to the signed weight error. The same change of frame handles both. -/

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

open JainFirst.Floer.V4

theorem perturbed_exterior_defect (S : ℝ → Symbol) (N : Symbol) {δ : ℝ} (hδ : 0 ≤ δ)
    (i : Fin 3) (a : ℝ) (B Z : ℝ → Point → Endo)
    {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ᶠ R : ℝ in atTop, ∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.openStrip,
      R/16 ≤ |z.1| ∧ a = (if 0 ≤ z.1 then δ else -δ) ∧ ‖B R z‖ ≤ C)
    (hZ : ∀ ε > (0 : ℝ), ∀ᶠ R in atTop,
      ∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.openStrip, ‖Z R z‖ ≤ ε)
    (hCov : ∀ᶠ R : ℝ in atTop,
      ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch R i → ∀ j : Jet,
        (S R z - (Z R z).comp value) (stripFibreJetField (B R) z j) =
          B R z (N (z + ((![R, 0, -R] : Fin 3 → ℝ) i, 0)) j)) :
    ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch R i →
      ‖(stripSmoothWeightSpliceSymbol (S R) δ z).comp (stripFibreJetField (B R) z) -
        (B R z).comp (stripDirectionalSymbol N a (z+((![R,0,-R] : Fin 3 → ℝ) i,0)))‖ ≤ ε := by
  intro ε hε
  let η := (ε/2)/(C+1)
  have he : 0 < η := by dsimp [η]; positivity
  filter_upwards [hB,hCov,hZ η he,eventually_ge_atTop (16 * (δ / η + 1)),eventually_gt_atTop 0]
    with R hb hc hzc hr hr'
  let r := (![R,0,-R] : Fin 3 → ℝ) i
  have hn := (measurePreserving_nativeStripShift r).quasiMeasurePreserving.tendsto_ae.eventually
    (stripDirectionalSymbol_ae N a)
  filter_upwards [stripSmoothWeightSpliceSymbol_ae (S R) δ,hn,hc,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hs hz hq ho hp
  obtain ⟨hl,ha,hbc⟩ := hb z ⟨hp,ho⟩
  have hnz : z.1 ≠ 0 := abs_pos.mp ((by positivity : 0 < R/16).trans_le hl)
  let f := (Z R z).comp value
  let L := stripSmoothWeightSpliceSymbol (S R) δ z
  let M := stripDirectionalSymbol N a (z+(r,0))
  let G := stripFibreJetField (B R) z
  have hw (j : Jet) : (L-f) j = (S R z-f) j-stripWeightLogDerivative δ z.1 • j.1 := by
    simp only [L,sub_apply,hs]
    abel
  have ht := variable_exterior_weight z (B R) (L-f) (S R z-f) M (N (z+(r,0))) hδ hnz
    (hq hp) hw (fun j ↦ by rw [← ha]; exact hz j)
  have hc' : ‖B R z‖ ≤ C + 1 := hbc.trans (le_add_of_nonneg_right zero_le_one)
  have hη : η * (C + 1) = ε/2 := div_mul_cancel₀ _ (by positivity : C + 1 ≠ 0)
  have hm := ht.trans ((mul_le_mul (far_weight_le hδ he hr hl) hc' (norm_nonneg (B R z))
    he.le).trans_eq hη)
  have hv : f.comp G = (Z R z).comp ((B R z).comp value) := by
    apply ContinuousLinearMap.ext
    intro j
    change Z R z (stripFibreJetField (B R) z j).1 = Z R z (B R z j.1)
    rw [stripFibreJetField_apply]
  have hv' : ‖f.comp G‖ ≤ ε/2 := by
    rw [hv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hb' := (ContinuousLinearMap.opNorm_comp_le (B R z) value).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))
    exact (mul_le_mul (hzc z ⟨hp,ho⟩) (hb'.trans hc') (norm_nonneg _) he.le).trans_eq hη
  change ‖L.comp G - (B R z).comp M‖ ≤ ε
  have hsum : L.comp G - (B R z).comp M =
      (L-f).comp G - (B R z).comp M + f.comp G := by
    rw [ContinuousLinearMap.sub_comp]
    abel
  rw [hsum]
  exact (norm_add_le _ _).trans ((add_le_add hm hv').trans_eq (add_halves ε))

end JainFirst.Native.StripAnalysis
