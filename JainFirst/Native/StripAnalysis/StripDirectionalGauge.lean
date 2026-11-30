module

public import JainFirst.Native.StripAnalysis.StripWeightOperatorTransport
public import JainFirst.Native.StripAnalysis.Sobolev
import all JainFirst.Native.BlockF2WeightGauge
import all JainFirst.Native.StripAnalysis.Sobolev
import all JainFirst.Floer.V5.Native.Fredholm2Weights
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-! A linear exponential changes both physical derivative slots in the
literal native completions and retains the two moving trace planes. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block
open JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 100000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ E)
local notation "Symbol" => (Lp (Jet →L[ℝ] E) ∞ ν)

/-- Ratio of the native raw weights after multiplying the physical
variation by the smooth linear exponential. -/
@[expose] def stripDirectionalRatio (δ₁ δ₂ a : ℝ) (z : Point) : ℝ :=
  Real.exp (a*z.1 + (δ₂-δ₁)*|z.1|)

private theorem continuous_directionalRatio (δ₁ δ₂ a : ℝ) :
    Continuous (stripDirectionalRatio δ₁ δ₂ a) := by unfold stripDirectionalRatio; fun_prop

theorem stripDirectionalRatio_le_one {δ₁ δ₂ a : ℝ} (h : |a| ≤ δ₁-δ₂) (z : Point) :
    |stripDirectionalRatio δ₁ δ₂ a z| ≤ 1 := by
  rw [stripDirectionalRatio,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  have he : a*z.1 ≤ (δ₁-δ₂)*|z.1| := calc
    _ ≤ |a*z.1| := le_abs_self _
    _ = |a| * |z.1| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right h (abs_nonneg _)
  nlinarith only [he]

private def directionalRawField (δ₁ δ₂ a : ℝ) (z : Point) : Jet →L[ℝ] Jet :=
  stripDirectionalRatio δ₁ δ₂ a z • weightJet a

private theorem directionalRawField_bound {δ₁ δ₂ a : ℝ} (h : |a| ≤ δ₁-δ₂) (z : Point) :
    ‖directionalRawField (E := E) δ₁ δ₂ a z‖ ≤ 1+|a| := by
  rw [directionalRawField,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (stripDirectionalRatio_le_one h z)).trans
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ norm_weightJet_le a x)

private theorem directionalRawField_memLp {δ₁ δ₂ a : ℝ} (h : |a| ≤ δ₁-δ₂) :
    MemLp (directionalRawField (E := E) δ₁ δ₂ a) ∞ ν := by
  have hC : Continuous (directionalRawField (E := E) δ₁ δ₂ a) :=
    (continuous_directionalRatio δ₁ δ₂ a).smul (continuous_const (y := weightJet (V := E) a))
  exact memLp_top_of_bound hC.aestronglyMeasurable (1+|a|)
    (ae_of_all _ (directionalRawField_bound (E := E) h))

private def directionalRawL (δ₁ δ₂ a : ℝ) (h : |a| ≤ δ₁-δ₂)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp Jet p ν →L[ℝ] Lp Jet p ν :=
  Lp.operatorMultiplication p ((directionalRawField_memLp h).toLp _)

private theorem directionalRawL_ae (δ₁ δ₂ a : ℝ) (h : |a| ≤ δ₁-δ₂)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Lp Jet p ν) :
    directionalRawL δ₁ δ₂ a h p x =ᵐ[ν] fun z ↦ directionalRawField δ₁ δ₂ a z (x z) := by
  filter_upwards [Lp.operatorMultiplication_ae ((directionalRawField_memLp h).toLp _) x,
    (directionalRawField_memLp (E := E) h).coeFn_toLp] with z hz hf
  unfold directionalRawL
  rw [hz,hf]

private theorem directionalRawField_stripJet {ξ : Point → E}
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip) (δ₁ δ₂ a : ℝ)
    {z : Point} (hz : z ∈ Floer.openStrip) :
    directionalRawField δ₁ δ₂ a z (stripJet δ₁ ξ z) =
      stripJet δ₂ (fun w ↦ Real.exp (a*w.1) • ξ w) z := by
  let f (w : Point) := Real.exp (a*w.1)
  have hf : HasFDerivAt f ((f z*a) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have hf₀ : HasDerivAt (fun t : ℝ ↦ Real.exp (a*t)) (f z*a) z.1 := by
      simpa only [f, id_eq, mul_one] using (((hasDerivAt_id z.1).const_mul a).exp)
    exact hf₀.comp_hasFDerivAt z (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hn : Floer.closedStrip ∈ 𝓝 z := mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz) (fun _ h ↦ Ioo_subset_Icc_self h)
  have hξz := ((hξ z (Ioo_subset_Icc_self hz)).contDiffAt hn).differentiableAt (by simp)
  have hd := (hf.smul hξz.hasFDerivAt).fderiv
  have hs : fderiv ℝ (fun w ↦ f w • ξ w) z (1,0) =
      f z • (fderiv ℝ ξ z (1,0) + a • ξ z) := by
    change fderiv ℝ (f • ξ) z (1,0) = _
    rw [hd]
    simp [ContinuousLinearMap.smulRight_apply,smul_add,smul_smul,add_comm]
  have ht : fderiv ℝ (fun w ↦ f w • ξ w) z (0,1) = f z • fderiv ℝ ξ z (0,1) := by
    change fderiv ℝ (f • ξ) z (0,1) = _
    rw [hd]
    simp [ContinuousLinearMap.smulRight_apply]
  have hRatio : stripDirectionalRatio δ₁ δ₂ a z * Real.exp (δ₁*|z.1|) =
      Real.exp (δ₂*|z.1|) * f z := by
    unfold stripDirectionalRatio f
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  change directionalRawField δ₁ δ₂ a z (stripJet δ₁ ξ z) =
    stripJet δ₂ (fun w ↦ f w • ξ w) z
  simp only [stripJet,fderivWithin_of_mem_nhds hn,hs,ht]
  rw [directionalRawField,smul_apply,map_smul,smul_smul,hRatio,mul_smul]
  rfl

private theorem directionalRawL_mem (δ₁ δ₂ a : ℝ) (h : |a| ≤ δ₁-δ₂)
    (P : Planes) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripW1p δ₁ P p) :
    directionalRawL δ₁ δ₂ a h p x.val ∈ StripW1p δ₂ P p := by
  let T := (StripW1p δ₂ P p).comap (directionalRawL (E := E) δ₁ δ₂ a h p).toLinearMap
  have hT : IsClosed (T : Set (Lp Jet p ν)) :=
    (Submodule.isClosed_topologicalClosure _).preimage (directionalRawL δ₁ δ₂ a h p).continuous
  have hs : Submodule.span ℝ (stripCore δ₁ P p) ≤ T := by
    apply Submodule.span_le.2
    rintro y ⟨ξ,hξ,hc,hTr,hY⟩
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    let f (w : Point) := Real.exp (a*w.1)
    have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
    refine ⟨fun w ↦ f w • ξ w,hf.contDiffOn.smul hξ,hc.smul_left,
      fun s ↦ ⟨(P false s).smul_mem _ (hTr s).1,(P true s).smul_mem _ (hTr s).2⟩,?_⟩
    filter_upwards [directionalRawL_ae δ₁ δ₂ a h p y,hY,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hJ hs
    change directionalRawL δ₁ δ₂ a h p y z = _
    rw [hz,hJ]
    exact directionalRawField_stripJet hξ δ₁ δ₂ a hs
  exact (Submodule.topologicalClosure_minimal _ hs hT) x.property

/-- Multiply the smooth physical variation by `exp(a*s)` while taking
it from the original native weight to the stated second native weight. -/
def stripDirectionalSource (δ₁ δ₂ a : ℝ) (h : |a| ≤ δ₁-δ₂)
    (P : Planes) (p : ℝ≥0∞) [Fact (1 ≤ p)] : StripW1p δ₁ P p →L[ℝ] StripW1p δ₂ P p :=
  ((directionalRawL δ₁ δ₂ a h p).comp (StripW1p δ₁ P p).subtypeL).codRestrict _
    (directionalRawL_mem δ₁ δ₂ a h P p)

theorem stripDirectionalSource_ae (δ₁ δ₂ a : ℝ) (h : |a| ≤ δ₁-δ₂)
    (P : Planes) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripW1p δ₁ P p) :
    (stripDirectionalSource δ₁ δ₂ a h P p x).val =ᵐ[ν] fun z ↦
      stripDirectionalRatio δ₁ δ₂ a z • ((x.val z).1,(x.val z).2.1 + a • (x.val z).1,(x.val z).2.2) :=
  directionalRawL_ae δ₁ δ₂ a h p x.val

theorem norm_stripDirectionalSource_le (δ₁ δ₂ a : ℝ) (h : |a| ≤ δ₁-δ₂)
    (P : Planes) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖stripDirectionalSource δ₁ δ₂ a h P p‖ ≤ 1+|a| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖(stripDirectionalSource δ₁ δ₂ a h P p x).val‖ ≤ (1+|a|)*‖x.val‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [stripDirectionalSource_ae δ₁ δ₂ a h P p x] with z hz
  change (stripDirectionalSource δ₁ δ₂ a h P p x).val z =
    directionalRawField δ₁ δ₂ a z (x.val z) at hz
  rw [hz]
  exact ((directionalRawField (E := E) δ₁ δ₂ a z).le_opNorm (x.val z)).trans
    (mul_le_mul_of_nonneg_right (directionalRawField_bound (E := E) h z) (norm_nonneg (x.val z)))

/-- Both trace spaces use the same multiplication by a nonzero scalar,
and the exact first-jet shear is invertible pointwise. -/
theorem stripDirectionalSource_injective (δ₁ δ₂ a : ℝ) (h : |a| ≤ δ₁-δ₂)
    (P : Planes) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Injective (stripDirectionalSource (E := E) δ₁ δ₂ a h P p) := by
  intro x y hxy
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [directionalRawL_ae δ₁ δ₂ a h p x.val,
    directionalRawL_ae δ₁ δ₂ a h p y.val] with z hx hy
  have hEq := congrArg (fun v : StripW1p δ₂ P p ↦ v.val z) hxy
  change directionalRawL δ₁ δ₂ a h p x.val z = directionalRawL δ₁ δ₂ a h p y.val z at hEq
  rw [hx,hy] at hEq
  have hF := congrArg (fun v : Jet ↦ weightJet (V := E) (-a)
    ((stripDirectionalRatio δ₁ δ₂ a z)⁻¹ • v)) hEq
  have hN : stripDirectionalRatio δ₁ δ₂ a z ≠ 0 := (Real.exp_pos _).ne'
  simpa only [directionalRawField,smul_apply,smul_smul,inv_mul_cancel₀ hN,
    one_smul,weightJet_inverse] using hF

def stripDirectionalTarget (δ₁ δ₂ a : ℝ) (h : |a| ≤ δ₁-δ₂)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : StripLp (E := E) p →L[ℝ] StripLp (E := E) p :=
  stripScalarL p _ (continuous_directionalRatio δ₁ δ₂ a) 1 (stripDirectionalRatio_le_one h)

theorem stripDirectionalTarget_ae (δ₁ δ₂ a : ℝ) (h : |a| ≤ δ₁-δ₂)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (y : StripLp (E := E) p) :
    stripDirectionalTarget δ₁ δ₂ a h p y =ᵐ[ν] fun z ↦ stripDirectionalRatio δ₁ δ₂ a z • y z :=
  stripScalarL_ae p _ (continuous_directionalRatio δ₁ δ₂ a) 1 (stripDirectionalRatio_le_one h) y

/-- The bounded multiplier is positive everywhere. Truncating its
reciprocal gives dense range in the native finite-exponent target. -/
theorem denseRange_stripDirectionalTarget (δ₁ δ₂ a : ℝ) (h : |a| ≤ δ₁-δ₂)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞)) :
    DenseRange (stripDirectionalTarget (E := E) δ₁ δ₂ a h p) := by
  intro y
  let R := stripDirectionalRatio δ₁ δ₂ a
  have hpR (z : Point) : 0 < R z := Real.exp_pos _
  let m (n : ℕ) (z : Point) := min (R z)⁻¹ (n : ℝ)
  have hm (n : ℕ) : Continuous (m n) :=
    ((continuous_directionalRatio δ₁ δ₂ a).inv₀ (fun z ↦ (hpR z).ne')).min continuous_const
  have hb (n : ℕ) (z : Point) : |m n z| ≤ (n : ℝ) := by
    rw [abs_of_nonneg (le_min (inv_nonneg.mpr (hpR z).le) (Nat.cast_nonneg n))]
    exact min_le_right _ _
  let x (n : ℕ) := stripScalarL p (m n) (hm n) (n : ℝ) (hb n) y
  let f (n : ℕ) := stripDirectionalTarget δ₁ δ₂ a h p (x n)
  let c (n : ℕ) (z : Point) := R z * m n z
  have hAE (n : ℕ) : (f n : Point → E) =ᵐ[ν] fun z ↦ c n z • y z := by
    filter_upwards [stripDirectionalTarget_ae δ₁ δ₂ a h p (x n),
      stripScalarL_ae p (m n) (hm n) (n : ℝ) (hb n) y] with z h₁ h₂
    change x n z = _ at h₂
    rw [h₁,h₂,smul_smul]
  have hc (n : ℕ) (z : Point) : c n z ≤ 1 := by
    calc c n z ≤ R z * (R z)⁻¹ := mul_le_mul_of_nonneg_left (min_le_left _ _) (hpR z).le
      _ = 1 := mul_inv_cancel₀ (hpR z).ne'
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
      have he : c n z • y z-y z = (c n z-1) • y z := by rw [sub_smul,one_smul]
      rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hc n z))]
      have hC : 0 ≤ c n z := mul_nonneg (hpR z).le
        (le_min (inv_nonneg.mpr (hpR z).le) (Nat.cast_nonneg n))
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    · apply ae_of_all
      intro z
      obtain ⟨N,hN⟩ := exists_nat_ge (R z)⁻¹
      apply tendsto_atTop_of_eventually_const (i₀ := N)
      intro n hn
      have hle : (R z)⁻¹ ≤ (n:ℝ) := hN.trans (Nat.cast_le.mpr hn)
      change (R z * min (R z)⁻¹ (n:ℝ)) • y z = y z
      rw [min_eq_left hle,mul_inv_cancel₀ (hpR z).ne',one_smul]
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ mem_range_self (x n))

/-- Constant value-slot coefficient on the actual native jet bundle. -/
def stripDirectionalSymbol (A : Symbol) (a : ℝ) : Symbol :=
  let M := a • ContinuousLinearMap.fst ℝ E (E × E)
  A - (memLp_top_const (μ := ν) M).toLp (fun _ ↦ M)

theorem stripDirectionalSymbol_ae (A : Symbol) (a : ℝ) :
    ∀ᵐ z ∂ν, ∀ j : Jet, stripDirectionalSymbol A a z j = A z j - a • j.1 := by
  let c := a • ContinuousLinearMap.fst ℝ E (E × E)
  let B := (memLp_top_const (μ := ν) c).toLp (fun _ ↦ c)
  filter_upwards [Lp.coeFn_sub A B,(memLp_top_const (μ := ν) c).coeFn_toLp] with z hz hc j
  change (A - B) z j = _
  rw [hz,Pi.sub_apply,hc]
  rfl

theorem stripDirectionalSymbol_neg_cancel (A : Symbol) (a : ℝ) :
    stripDirectionalSymbol (stripDirectionalSymbol A a) (-a) = A := by
  apply Lp.ext
  filter_upwards [stripDirectionalSymbol_ae A a,
    stripDirectionalSymbol_ae (stripDirectionalSymbol A a) (-a)] with z h₀ h₁
  apply ContinuousLinearMap.ext
  intro j
  rw [h₁,h₀,neg_smul,sub_neg_eq_add,sub_add_cancel]

/-- Exact conjugacy with the directional operator in the original
fixed trace spaces. The scalar correction is its actual longitudinal
product-rule term. -/
theorem stripJetOperator_directional (δ₁ δ₂ a : ℝ) (h : |a| ≤ δ₁-δ₂)
    (P : Planes) (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Symbol)
    (hA : ∀ᵐ z ∂ν, ∀ v : E, A z (0,v,0) = v) :
    (stripJetOperator δ₂ P p (stripDirectionalSymbol A a)).comp (stripDirectionalSource δ₁ δ₂ a h P p) =
      (stripDirectionalTarget δ₁ δ₂ a h p).comp (stripJetOperator δ₁ P p A) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  let y := stripDirectionalSource δ₁ δ₂ a h P p x
  let D₀ := stripJetOperator δ₁ P p A
  let D₁ := stripJetOperator δ₂ P p (stripDirectionalSymbol A a)
  let T := stripDirectionalTarget (E := E) δ₁ δ₂ a h p
  filter_upwards [stripJetOperator_ae δ₁ P p A x,
    stripJetOperator_ae δ₂ P p (stripDirectionalSymbol A a) y,
    stripDirectionalSource_ae δ₁ δ₂ a h P p x,
    stripDirectionalTarget_ae δ₁ δ₂ a h p (D₀ x),stripDirectionalSymbol_ae A a,hA]
    with z h₀ h₁ hy hT hS hU
  change D₁ y z = T (D₀ x) z
  change y.val z = _ at hy
  rw [h₁,hT,h₀,hS,hy]
  let j := x.val z
  have hJ : (j.1,j.2.1 + a • j.1,j.2.2) = j+a • (0,j.1,0) :=
    Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  change A z (stripDirectionalRatio δ₁ δ₂ a z • (j.1,j.2.1 + a • j.1,j.2.2)) -
      a • (stripDirectionalRatio δ₁ δ₂ a z • (j.1,j.2.1 + a • j.1,j.2.2)).1 = _
  rw [hJ]
  simp only [map_smul,map_add,Prod.smul_fst,Prod.fst_add,smul_zero,add_zero,hU]
  module

/-- Once the directional model is Fredholm, the original regular
component gives onto on that model without any small-perturbation
condition on the norm of a component inverse. -/
theorem exists_stripDirectional_rightInverse [CompleteSpace E] (δ a : ℝ) (ha : |a| ≤ δ)
    (P : Planes) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞)) (A : Symbol)
    (hA : ∀ᵐ z ∂ν, ∀ v : E, A z (0,v,0) = v)
    (hFred : (stripJetOperator 0 P p (stripDirectionalSymbol A a)).IsFredholm)
    (hOnto : Surjective (stripJetOperator δ P p A)) :
    ∃ Q : StripLp (E := E) p →L[ℝ] StripW1p 0 P p,
      (stripJetOperator 0 P p (stripDirectionalSymbol A a)).comp Q =
        ContinuousLinearMap.id ℝ _ := by
  have ha' : |a| ≤ δ-0 := by simpa only [sub_zero] using ha
  let D := stripJetOperator 0 P p (stripDirectionalSymbol A a)
  let S := stripDirectionalSource δ 0 a ha' P p
  let T := stripDirectionalTarget (E := E) δ 0 a ha' p
  have hSub : range T ⊆ range D := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨x,hx⟩ := hOnto y
    refine ⟨S x,?_⟩
    have h := DFunLike.congr_fun (stripJetOperator_directional δ 0 a ha' P p A hA) x
    change D (S x) = T (stripJetOperator δ P p A x) at h
    rwa [hx] at h
  have hD : Surjective D := fun y ↦ closure_minimal hSub hFred.isClosed_range
    (denseRange_stripDirectionalTarget δ 0 a ha' p hp y)
  exact StripGluing.exists_rightInverse_of_surjective_fredholm D hFred hD

end JainFirst.Native.StripAnalysis
