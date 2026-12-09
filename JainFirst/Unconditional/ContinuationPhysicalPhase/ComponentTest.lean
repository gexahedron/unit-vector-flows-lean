module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentDerivative
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesAmbient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Physical tests of the original continuation end component

A nonstationary native autonomous strip has a nonzero longitudinal
derivative at an interior point. This statement is independent of the
target, boundary labels, Hamiltonian and full endpoint paths. In particular
it covers both compact and moving-boundary continuation end data.

Reading that actual derivative in any supplied smooth physical frame then
produces one compactly supported, normalized phase test in that frame.
Smoothness of the frame reading is an explicit geometric input;
nonvanishing and normalization are proved here. No weighted translation
vector, Fredholm index, regularity or correction is assumed.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)

/-- A nonzero smooth field admits one normalized compact interior test in
the original upstream `InteriorPhaseTest` type. This is the generic
normalization proof from `NativeOrdinaryPhysicalPhaseSlicesTest`, with its
statement and proof unchanged; no ordinary-stage splice assembly is needed. -/
theorem exists_normalized_componentPhaseTest
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {U : Set Point} (hU : IsOpen U) (hUi : U ⊆ Floer.openStrip)
    (hf : ContDiffOn ℝ ∞ f U) {z : Point} (hz : z ∈ U) (hn : f z ≠ 0) :
    ∃ K : InteriorPhaseTest E, tsupport K.cutoff ⊆ U ∧
      (∀ w, 0 ≤ K.cutoff w) ∧ (∫ w, K.cutoff w * K.covector (f w)) = 1 := by
  obtain ⟨ℓ,_,hℓ⟩ := exists_dual_vector ℝ (f z) (norm_ne_zero_iff.mpr hn)
  let g : Point → ℝ := fun w ↦ ℓ (f w)
  have hg : ContDiffOn ℝ ∞ g U := ℓ.contDiff.comp_contDiffOn hf
  let O := U ∩ {w | 0 < g w}
  have hO : IsOpen O := hg.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
  have hzO : z ∈ O := by
    refine ⟨hz,?_⟩
    change 0 < ℓ (f z)
    rw [hℓ]
    exact norm_pos_iff.mpr hn
  obtain ⟨β,hβO,hβc,hβ,hβrange,hβz⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hO.mem_nhds hzO)
  have hβnn (w : Point) : 0 ≤ β w := (hβrange (mem_range_self w)).1
  have hprod : ContDiff ℝ ∞ (fun w ↦ β w * g w) :=
    hg.contDiff_smul_of_tsupport_subset hU hβ.contDiffOn (hβO.trans inter_subset_left)
  let m : ℝ := ∫ w, β w * g w
  have hm : 0 < m := by
    refine hprod.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hβc.of_isClosed_subset isClosed_closure tsupport_mul_subset_left) (x := z) ?_ ?_
    · intro w
      by_cases hw : w ∈ tsupport β
      · exact mul_nonneg (hβnn w) (hβO hw).2.le
      · change 0 ≤ β w * g w
        rw [image_eq_zero_of_notMem_tsupport hw,zero_mul]
    · change β z * ℓ (f z) ≠ 0
      rw [hβz,hℓ,one_mul]
      exact norm_ne_zero_iff.mpr hn
  refine ⟨⟨β,hβ,hβc,(hβO.trans inter_subset_left).trans hUi,m⁻¹ • ℓ⟩,
    hβO.trans inter_subset_left,hβnn,?_⟩
  simp only [smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (β _) (m⁻¹)]
  rw [integral_const_mul]
  exact inv_mul_cancel₀ hm.ne'

section Native

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One normalized physical test and one bounded interior support window
are fixed before every later neck. Only the smoothness of the actual
supplied frame reading is required; its nonvanishing is derived from the
original strip's nonstationarity. -/
theorem exists_normalized_physical_component_test
    (u : Strip D input output) (hu : u.Nonstationary)
    (frame : ∀ z : Point, TangentSpace I (stripMap u.map z) ≃L[ℝ] F)
    (hframe : ContDiffOn ℝ ∞
      (fun z ↦ frame z (mfderiv IP I (stripMap u.map) z (1, 0))) openStrip) :
    ∃ B > (0 : ℝ), ∃ K : InteriorPhaseTest F,
      tsupport K.cutoff ⊆ (Ioo (-B) B ×ˢ Ioo (0 : ℝ) 1) ∧
      (∀ z, 0 ≤ K.cutoff z) ∧
      (∫ z, K.cutoff z * K.covector
        (frame z (mfderiv IP I (stripMap u.map) z (1, 0)))) = 1 := by
  obtain ⟨z, hz, hne⟩ := exists_framed_longitudinal_ne_zero u hu frame
  let B : ℝ := |z.1| + 1
  let U : Set Point := Ioo (-B) B ×ˢ Ioo (0 : ℝ) 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUi : U ⊆ openStrip := fun _ h ↦ h.2
  have hzU : z ∈ U := by
    refine ⟨?_, hz⟩
    constructor <;> dsimp [B] <;> linarith [le_abs_self z.1, neg_le_abs z.1]
  obtain ⟨K, hKU, hKnonneg, hKone⟩ :=
    exists_normalized_componentPhaseTest
      hU hUi (hframe.mono hUi) hzU hne
  exact ⟨B, hB, K, hKU, hKnonneg, hKone⟩

end Native

end JainFirst.Unconditional.ContinuationPhysicalPhase
