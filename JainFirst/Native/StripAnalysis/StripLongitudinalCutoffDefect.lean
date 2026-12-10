module

public import JainFirst.Native.StripAnalysis.StripCutoffSpliceSymbol
public import JainFirst.Native.StripAnalysis.FibreGaugeConjugacy
import all JainFirst.Native.StripAnalysis.FibreCutoff
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.BlockF2TraceBound

/-!
# Local coefficient comparisons through the actual longitudinal cutoff

UNCOMPILED RESEARCH CANDIDATE.

The local moving-frame defect and the derivative of the supplied scalar
cutoff give the global raw-symbol bound. Outside its actual closed
support, the localized frame and both frame derivatives vanish. The
completed operator estimate uses the same raw weighted source norm.
No translation is treated as an isometry of a growing weighted space.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.NativeInterface.V2
open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "Endo" => (E →L[ℝ] E)
local notation "Symbol" => (Jet →L[ℝ] E)
local notation "Planes" => (Bool → ℝ → Submodule ℝ E)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

/-- Any supplied smooth longitudinal cutoff, supported in its actual
comparison region, adds exactly its derivative budget times the local
frame bound to the full local coefficient defect. The coefficient
fields may already include their original weight corrections. -/
theorem norm_longitudinalCutoff_symbol_defect
    {P Q : Planes} (b : StripFibreMap P Q)
    (U : Set Point) (hU : IsOpen U) (B : Point → Endo)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hb : b.toFun = fun z ↦ χ z.1 • B z)
    (hSupp : tsupport (fun z : Point ↦ χ z.1) ⊆ U)
    (hB : ContDiffOn ℝ ∞ B (U ∩ Floer.closedStrip))
    (A N : Point → Symbol) {ε C k : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hχValue : ∀ s, |χ s| ≤ 1) (hχDeriv : ∀ s, |deriv χ s| ≤ k)
    (hBValue : ∀ z ∈ U ∩ Floer.openStrip, ‖B z‖ ≤ C)
    (hA : ∀ᵐ z ∂ν, ∀ v : E, A z (0, v, 0) = v)
    (hCompare : ∀ᵐ z ∂ν, z ∈ U →
      ‖(A z).comp (stripFibreJetField B z) - (B z).comp (N z)‖ ≤ ε) :
    ∀ᵐ z ∂ν,
      ‖(A z).comp (stripFibreJetField b.toFun z) - (b.toFun z).comp (N z)‖ ≤ ε + k * C := by
  filter_upwards [hA, hCompare,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hzA hzCompare hz
  by_cases hzU : z ∈ U
  · have hB' := ((hB z ⟨hzU, Ioo_subset_Icc_self hz⟩).contDiffAt
      (inter_mem (hU.mem_nhds hzU) (stripClosed_mem_nhds hz))).differentiableAt (by simp)
    let dt := (ContinuousLinearMap.inr ℝ E (E × E)).comp
      (ContinuousLinearMap.inr ℝ E E)
    let value := ContinuousLinearMap.inl ℝ E (E × E)
    have hForm (j : Jet) :
        A z j = j.2.1 + ((A z).comp dt) j.2.2 + ((A z).comp value) j.1 := by
      have hj : (0, j.2.1, 0) + (0, 0, j.2.2) + (j.1, 0, 0) = j := by
        rcases j with ⟨v, s, t⟩
        simp
      conv_lhs => rw [← hj, map_add, map_add, hzA]
      rfl
    rw [hb]
    exact norm_cutoff_spliceSymbol_commutator_le B χ z (A z) (N z)
      hB' (hχ.differentiable (by simp) z.1) ((A z).comp dt) ((A z).comp value)
      hForm hk (hχValue z.1) (hχDeriv z.1) (hBValue z ⟨hzU, hz⟩) (hzCompare hzU)
  · have hzχ : z ∉ tsupport (fun w : Point ↦ χ w.1) :=
      fun h ↦ hzU (hSupp h)
    have hzb : z ∉ tsupport b.toFun := by
      rw [hb]
      exact fun h ↦ hzχ (cutoff_mul_tsupport_subset _ _ h)
    have hb₀ := image_eq_zero_of_notMem_tsupport hzb
    have hb₁ := fderiv_of_notMem_tsupport ℝ hzb
    have hJet : stripFibreJetField b.toFun z = 0 := by
      apply ContinuousLinearMap.ext
      intro j
      simp [stripFibreJetField_apply, hb₀, hb₁]
    rw [hb₀, hJet, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp,
      sub_zero, norm_zero]
    exact add_nonneg hε (mul_nonneg hk hC)

/-- The full raw moving-frame defect controls the actual completed
operator commutator at the original supplied weight. Both derivatives
of the frame stay in the same three-slot jet. -/
theorem norm_stripJetOperator_fibreMap_commutator_le
    (δ : ℝ) (P Q : Planes) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (b : StripFibreMap P Q) (M N : Lp Symbol ∞ ν)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hSymbol : ∀ᵐ z ∂ν,
      ‖(M z).comp (stripFibreJetField b.toFun z) - (b.toFun z).comp (N z)‖ ≤ ε) :
    ‖(stripJetOperator δ Q p M).comp (b.sourceMap δ p) -
      (b.targetMap p).comp (stripJetOperator δ P p N)‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro x
  let u := b.sourceMap δ p x
  let y := stripJetOperator δ Q p M u
  let g := b.targetMap p (stripJetOperator δ P p N x)
  change ‖y - g‖ ≤ ε * ‖x.val‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul (f := y - g) (g := x.val)
  filter_upwards [Lp.coeFn_sub y g, stripJetOperator_ae δ Q p M u,
    stripFibreFieldTransport_ae b.toFun b.smooth b.jetBound δ P Q b.mapsPlanes p x,
    b.targetMap_ae p (stripJetOperator δ P p N x),
    stripJetOperator_ae δ P p N x, hSymbol] with z hsub hY hU hG hN hS
  change u.val z = stripFibreJetField b.toFun z (x.val z) at hU
  rw [hsub, Pi.sub_apply, hY, hU, hG, hN]
  exact (((M z).comp (stripFibreJetField b.toFun z) - (b.toFun z).comp (N z)).le_opNorm
    (x.val z)).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))

end JainFirst.Native.StripAnalysis
