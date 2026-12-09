module

public import JainFirst.Native.StripAnalysis.StripWeightOperatorTransport
public import JainFirst.Native.StripAnalysis.Sobolev
import all JainFirst.Native.BlockF2WeightGauge
import all JainFirst.Native.StripAnalysis.Sobolev
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-! A positive-weight solution gives the same geometric solution in the
unweighted trace completion. Compactly localized target forcing is dense. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripScalarL stripScalarL_ae)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ E)

private theorem unweightRawL_mem_unweighted (δ : ℝ) (hδ : 0 ≤ δ) (P : Planes)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripW1p δ P p) :
    unweightRawL δ hδ p x.val ∈ StripW1p 0 P p := by
  let S := (StripW1p 0 P p).comap (unweightRawL (V := E) δ hδ p).toLinearMap
  have hS : IsClosed (S : Set (Lp Jet p ν)) :=
    (Submodule.isClosed_topologicalClosure _).preimage (unweightRawL δ hδ p).continuous
  have hspan : Submodule.span ℝ (stripCore δ P p) ≤ S := by
    apply Submodule.span_le.2
    rintro u ⟨ξ,hξ,hc,htrace,hu⟩
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    refine ⟨ξ,hξ,hc,htrace,?_⟩
    filter_upwards [unweightRawL_ae δ hδ p u,hu] with z h₁ h₂
    change unweightRawL δ hδ p u z = stripJet 0 ξ z
    have hExp : Real.exp (-δ * |z.1|) * Real.exp (δ * |z.1|) = 1 := by
      rw [← Real.exp_add,show -δ * |z.1| + δ * |z.1| = 0 by ring,Real.exp_zero]
    rw [h₁,h₂]
    simp only [stripJet,smul_smul,hExp,zero_mul,Real.exp_zero,one_smul]
  exact (Submodule.topologicalClosure_minimal _ hspan hS) x.property

/-- Keep the physical variation and both moving planes, removing the
growing factor from all three original raw slots. -/
def stripForgetWeightSource (δ : ℝ) (hδ : 0 ≤ δ) (P : Planes)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : StripW1p δ P p →L[ℝ] StripW1p 0 P p :=
  ((unweightRawL δ hδ p).comp (StripW1p δ P p).subtypeL).codRestrict _
    (unweightRawL_mem_unweighted δ hδ P p)

theorem stripForgetWeightSource_ae (δ : ℝ) (hδ : 0 ≤ δ) (P : Planes)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripW1p δ P p) :
    (stripForgetWeightSource δ hδ P p x).val =ᵐ[ν] fun z ↦ Real.exp (-δ * |z.1|) • x.val z :=
  unweightRawL_ae δ hδ p x.val

private theorem continuous_forgetWeight (δ : ℝ) :
    Continuous (fun z : Point ↦ Real.exp (-δ * |z.1|)) := by fun_prop

private theorem abs_forgetWeight_le_one {δ : ℝ} (hδ : 0 ≤ δ) (z : Point) :
    |Real.exp (-δ * |z.1|)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (abs_nonneg _))

/-- Keep the physical equation value, removing the original native weight. -/
def stripForgetWeightTarget (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripLp (E := E) p →L[ℝ] StripLp (E := E) p :=
  stripScalarL p (fun z ↦ Real.exp (-δ * |z.1|)) (continuous_forgetWeight δ) 1 (abs_forgetWeight_le_one hδ)

theorem stripForgetWeightTarget_ae (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : StripLp (E := E) p) :
    stripForgetWeightTarget δ hδ p x =ᵐ[ν] fun z ↦ Real.exp (-δ * |z.1|) • x z :=
  stripScalarL_ae p _ (continuous_forgetWeight δ) 1 (abs_forgetWeight_le_one hδ) x

/-- Dividing by the weight on raw jets commutes with the actual geometric
operator for any coefficient. There is no derivative of a displacement here. -/
theorem stripJetOperator_forgetWeight (δ : ℝ) (hδ : 0 ≤ δ) (P : Planes)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Lp (Jet →L[ℝ] E) ∞ ν) :
    (stripJetOperator 0 P p A).comp (stripForgetWeightSource δ hδ P p) =
      (stripForgetWeightTarget δ hδ p).comp (stripJetOperator δ P p A) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  let v := stripForgetWeightSource δ hδ P p x
  filter_upwards [stripJetOperator_ae 0 P p A v,stripForgetWeightSource_ae δ hδ P p x,
    stripJetOperator_ae δ P p A x,stripForgetWeightTarget_ae δ hδ p (stripJetOperator δ P p A x)]
    with z h₀ hv hD h₁
  change stripJetOperator 0 P p A v z = stripForgetWeightTarget δ hδ p (stripJetOperator δ P p A x) z
  change v.val z = _ at hv
  rw [h₀,hv,h₁,hD,map_smul]

/-- The range of raw unweighting is dense at every finite strip exponent. -/
theorem denseRange_stripForgetWeightTarget (δ : ℝ) (hδ : 0 ≤ δ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    DenseRange (stripForgetWeightTarget (E := E) δ hδ p) := by
  intro y
  let m (n : ℕ) (z : Point) := Real.exp (δ * min |z.1| (n : ℝ))
  have hm (n : ℕ) : Continuous (m n) := by
    unfold m
    fun_prop
  have hB (n : ℕ) (z : Point) : |m n z| ≤ Real.exp (δ * n) := by
    rw [abs_of_pos (show 0 < m n z from Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hδ)
  let x (n : ℕ) := stripScalarL p (m n) (hm n) (Real.exp (δ * n)) (hB n) y
  let f (n : ℕ) := stripForgetWeightTarget δ hδ p (x n)
  let c (n : ℕ) (z : Point) := Real.exp (-δ * |z.1|) * m n z
  have hAE (n : ℕ) : (f n : Point → E) =ᵐ[ν] fun z ↦ c n z • y z := by
    filter_upwards [stripForgetWeightTarget_ae δ hδ p (x n),
      stripScalarL_ae p (m n) (hm n) (Real.exp (δ * n)) (hB n) y] with z h₁ h₂
    change x n z = _ at h₂
    rw [h₁,h₂,smul_smul]
  have hC (n : ℕ) (z : Point) : c n z ≤ 1 := by
    unfold c m
    rw [← Real.exp_add,Real.exp_le_one_iff]
    have h := mul_le_mul_of_nonneg_left (min_le_left |z.1| (n : ℝ)) hδ
    linarith
  have hlim : Tendsto f atTop (𝓝 y) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := ν) (C := 1) hp
      (f := fun n z ↦ c n z • y z) (g := y)
      (Eventually.of_forall fun n ↦ (Lp.aestronglyMeasurable (f n)).congr (hAE n))
      (Lp.memLp y) ?_ ?_).congr fun n ↦
        eLpNorm_congr_ae ((hAE n).sub EventuallyEq.rfl).symm
    · apply Eventually.of_forall
      intro n
      apply ae_of_all
      intro z
      rw [ENNReal.coe_one,one_mul,← ofReal_norm,← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      have he : c n z • y z - y z = (c n z - 1) • y z := by rw [sub_smul,one_smul]
      rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hC n z))]
      have hc : 0 ≤ c n z := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    · apply ae_of_all
      intro z
      obtain ⟨N,hN⟩ := exists_nat_ge |z.1|
      apply tendsto_atTop_of_eventually_const (i₀ := N)
      intro n hn
      have hle : |z.1| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      unfold c m
      rw [min_eq_left hle,← Real.exp_add,show -δ * |z.1| + δ * |z.1| = 0 by ring,Real.exp_zero,one_smul]
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ mem_range_self (x n))

/-- For the same geometric coefficient and actual moving planes, regularity
at a nonnegative growing weight implies unweighted surjectivity if the
unweighted operator has closed range. -/
theorem stripJetOperator_surjective_unweighted {δ : ℝ} (hδ : 0 ≤ δ) (P : Planes)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (A : Lp (Jet →L[ℝ] E) ∞ ν)
    (hClosed : IsClosed (range (stripJetOperator 0 P p A)))
    (hOnto : Surjective (stripJetOperator δ P p A)) : Surjective (stripJetOperator 0 P p A) := by
  have hSub : range (stripForgetWeightTarget (E := E) δ hδ p) ⊆ range (stripJetOperator 0 P p A) := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨x,hx⟩ := hOnto y
    refine ⟨stripForgetWeightSource δ hδ P p x,?_⟩
    have h := DFunLike.congr_fun (stripJetOperator_forgetWeight δ hδ P p A) x
    change stripJetOperator 0 P p A (stripForgetWeightSource δ hδ P p x) =
      stripForgetWeightTarget δ hδ p (stripJetOperator δ P p A x) at h
    rw [hx] at h
    exact h
  intro y
  exact closure_minimal hSub hClosed (denseRange_stripForgetWeightTarget δ hδ p hp y)

end JainFirst.Native.StripAnalysis
