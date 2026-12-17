module

public import TauCeti.Analysis.Sobolev.Strip.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import Mathlib.Analysis.Calculus.FDeriv.Mul
import all TauCeti.Analysis.Sobolev.Strip.Basic

/-!
# Strip Sobolev completions and bounded cutoff maps

For `1 ≤ p < ∞` we complete the existing boundary test sections in their strip `Lᵖ` jet
norm. This gives a concrete Banach domain with fixed real boundary planes. Translation is
isometric. Multiplication by a smooth function of `s` preserves the completion and has norm
at most `sup (|β| + |β'|)`. The derivative term is included in the map on jets.

These are the closure and cutoff constructions of the newer Tau Ceti strip library,
specialized to its already available boundary test sections and backported to the pin.
For `p = ∞` the construction is only the closure of test sections in the jet norm.
Fredholmness, curved boundary frames, and nonlinear charts are not asserted here.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal Topology

namespace JainFirst.StripGluing.Sobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (F₀ F₁ : Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private theorem memLp_testJet (ξ : testSection F₀ F₁) :
    MemLp (jet (ξ : ℝ × ℝ → V)) p stripMeasure := by
  obtain ⟨_, _, _, R, hR⟩ := mem_testSection_iff.mp ξ.2
  exact memLp_jet_of_contDiff (contDiff_one_of_mem_testSection ξ.2) hR

private def testJet : testSection F₀ F₁ →ₗ[ℝ] Lp (V × V × V) p stripMeasure where
  toFun ξ := (memLp_testJet F₀ F₁ p ξ).toLp (jet (ξ : ℝ × ℝ → V))
  map_add' ξ η := by
    simp only [Submodule.coe_add, ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z ↦ by
      rw [jet_add ((contDiff_one_of_mem_testSection ξ.2).differentiable one_ne_zero)
        ((contDiff_one_of_mem_testSection η.2).differentiable one_ne_zero)])
  map_smul' c ξ := by
    simp only [SetLike.val_smul, RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z ↦ by rw [jet_smul])

omit [Fact (1 ≤ p)] in
private theorem testJet_ae (ξ : testSection F₀ F₁) :
    testJet F₀ F₁ p ξ =ᵐ[stripMeasure] jet (ξ : ℝ × ℝ → V) :=
  (memLp_testJet F₀ F₁ p ξ).coeFn_toLp

omit [Fact (1 ≤ p)] in
private theorem testJet_apply (ξ : testSection F₀ F₁) :
    testJet F₀ F₁ p ξ =
      (memLp_testJet F₀ F₁ p ξ).toLp (jet (ξ : ℝ × ℝ → V)) := rfl

/-- The strip Sobolev completion with fixed boundary planes, in the `Lᵖ` jet norm.
For finite `p` this is the completion of the smooth compactly supported test sections. -/
def W1p : Submodule ℝ (Lp (V × V × V) p stripMeasure) :=
  (LinearMap.range (testJet F₀ F₁ p)).topologicalClosure

/-- The strip Sobolev completion is a closed subspace of the `Lᵖ` jet space. -/
theorem isClosed_W1p : IsClosed (W1p F₀ F₁ p : Set (Lp (V × V × V) p stripMeasure)) :=
  Submodule.isClosed_topologicalClosure _

/-- The strip Sobolev completion is Banach when the fibre is complete. -/
instance [CompleteSpace V] : CompleteSpace (W1p F₀ F₁ p) :=
  Submodule.topologicalClosure.completeSpace _

private theorem testJet_mem (ξ : testSection F₀ F₁) :
    testJet F₀ F₁ p ξ ∈ W1p F₀ F₁ p :=
  Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ ξ)

/-- Include a boundary test section in the strip Sobolev completion. -/
def toW1p : testSection F₀ F₁ →ₗ[ℝ] W1p F₀ F₁ p :=
  (testJet F₀ F₁ p).codRestrict (W1p F₀ F₁ p) (testJet_mem F₀ F₁ p)

private theorem subset_of_isClosed {S : Set (Lp (V × V × V) p stripMeasure)}
    (hS : IsClosed S) (h : range (testJet F₀ F₁ p) ⊆ S) :
    (W1p F₀ F₁ p : Set _) ⊆ S := by
  change ((LinearMap.range (testJet F₀ F₁ p)).topologicalClosure : Set _) ⊆ S
  rw [Submodule.topologicalClosure_coe, LinearMap.coe_range]
  exact closure_minimal h hS

/-- The boundary test sections are dense in the strip Sobolev completion. -/
theorem denseRange_toW1p : DenseRange (toW1p F₀ F₁ p) := by
  rw [DenseRange, Subtype.dense_iff, ← range_comp]
  change (W1p F₀ F₁ p : Set _) ⊆ closure (range (testJet F₀ F₁ p))
  rw [W1p, Submodule.topologicalClosure_coe, LinearMap.coe_range]

/-- The `Lᵖ` value of a strip Sobolev jet. -/
def valueL : W1p F₀ F₁ p →L[ℝ] Lp V p stripMeasure :=
  ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p stripMeasure).comp
    (W1p F₀ F₁ p).subtypeL

/-- The `Lᵖ` longitudinal derivative of a strip Sobolev jet. -/
def derivSL : W1p F₀ F₁ p →L[ℝ] Lp V p stripMeasure :=
  (((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).compLpL
    p stripMeasure).comp (W1p F₀ F₁ p).subtypeL

/-- The `Lᵖ` transverse derivative of a strip Sobolev jet. -/
def derivTL : W1p F₀ F₁ p →L[ℝ] Lp V p stripMeasure :=
  (((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).compLpL
    p stripMeasure).comp (W1p F₀ F₁ p).subtypeL

private theorem testJet_translate (ξ : testSection F₀ F₁) (a : ℝ) :
    testJet F₀ F₁ p ⟨_, comp_add_mem_testSection ξ.2 a⟩ =
      translateLp a (testJet F₀ F₁ p ξ) := by
  rw [translateLp_apply, testJet_apply, testJet_apply, Lp.toLp_compMeasurePreserving]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun z ↦ jet_comp_add a z)

/-- Translation of the ambient jet preserves the closed boundary Sobolev submodule. -/
theorem translateLp_mem_W1p (a : ℝ) {x : Lp (V × V × V) p stripMeasure}
    (hx : x ∈ W1p F₀ F₁ p) : translateLp a x ∈ W1p F₀ F₁ p := by
  refine subset_of_isClosed F₀ F₁ p
    ((isClosed_W1p F₀ F₁ p).preimage (translateLp a).continuous) ?_ hx
  rintro _ ⟨ξ, rfl⟩
  rw [mem_preimage, ← testJet_translate]
  exact testJet_mem F₀ F₁ p _

/-- Translation in the longitudinal direction is an isometric equivalence of strip
Sobolev completions, for every `1 ≤ p ≤ ∞`. -/
@[expose] def translate (a : ℝ) : W1p F₀ F₁ p ≃ₗᵢ[ℝ] W1p F₀ F₁ p where
  toLinearEquiv := (translateLp a).toLinearEquiv.ofSubmodules _ _ <|
    le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ ↦ translateLp_mem_W1p F₀ F₁ p a)
      fun x hx ↦ ⟨translateLp (-a) x, translateLp_mem_W1p F₀ F₁ p (-a) hx, by simp⟩
  norm_map' x := (translateLp a).norm_map (x : Lp (V × V × V) p stripMeasure)

/-- Translation of a Sobolev element translates its whole `Lᵖ` jet. -/
@[simp]
theorem coe_translate (a : ℝ) (x : W1p F₀ F₁ p) :
    (translate F₀ F₁ p a x : Lp (V × V × V) p stripMeasure) = translateLp a x := rfl

/-- Successive strip translations add their lengths. -/
@[simp]
theorem translate_translate (a b : ℝ) (x : W1p F₀ F₁ p) :
    translate F₀ F₁ p a (translate F₀ F₁ p b x) = translate F₀ F₁ p (a + b) x :=
  Subtype.ext (translateLp_translateLp a b (x : Lp (V × V × V) p stripMeasure))

variable {F₀ F₁ p}

private theorem memLp_scalarCoeff {β : ℝ → ℝ} (hβ : Continuous β) {B : ℝ}
    (hB : ∀ s, |β s| ≤ B) :
    MemLp (fun z : ℝ × ℝ ↦ β z.1 • ContinuousLinearMap.id ℝ V) ∞ stripMeasure := by
  apply memLp_top_of_bound
    ((hβ.comp continuous_fst).smul continuous_const).aestronglyMeasurable B
  apply ae_of_all
  intro z
  change ‖β z.1 • ContinuousLinearMap.id ℝ V‖ ≤ B
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hB _)

/-- A bounded continuous scalar function of `s` acts on the strip equation `Lᵖ` space. -/
def scalarMultiply (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : ℝ → ℝ) (hβ : Continuous β)
    (B : ℝ) (hB : ∀ s, |β s| ≤ B) : Lp V p stripMeasure →L[ℝ] Lp V p stripMeasure :=
  Lp.operatorMultiplication p ((memLp_scalarCoeff hβ hB).toLp
    (fun z : ℝ × ℝ ↦ β z.1 • ContinuousLinearMap.id ℝ V))

/-- The scalar multiplier has its specified pointwise action almost everywhere. -/
theorem scalarMultiply_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : ℝ → ℝ) (hβ : Continuous β)
    (B : ℝ) (hB : ∀ s, |β s| ≤ B) (x : Lp V p stripMeasure) :
    scalarMultiply p β hβ B hB x =ᵐ[stripMeasure] fun z ↦ β z.1 • x z := by
  filter_upwards [Lp.operatorMultiplication_ae
    ((memLp_scalarCoeff hβ hB).toLp
      (fun z : ℝ × ℝ ↦ β z.1 • ContinuousLinearMap.id ℝ V)) x,
    (memLp_scalarCoeff (V := V) hβ hB).coeFn_toLp] with z hz hβz
  simpa only [scalarMultiply, hβz, smul_apply,
    ContinuousLinearMap.id_apply] using hz

/-- The equation-space multiplier has operator norm at most its scalar bound. -/
theorem norm_scalarMultiply_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : ℝ → ℝ)
    (hβ : Continuous β) (B : ℝ) (hB : ∀ s, |β s| ≤ B) :
    ‖scalarMultiply (V := V) p β hβ B hB‖ ≤ B := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hB₀ fun x ↦ ?_
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [scalarMultiply_ae p β hβ B hB x] with z hz
  rw [hz, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB z.1) (norm_nonneg _)

private def sSlot : V × V × V →L[ℝ] V × V × V :=
  (ContinuousLinearMap.inr ℝ V (V × V)).comp
    ((ContinuousLinearMap.inl ℝ V V).comp (ContinuousLinearMap.fst ℝ V (V × V)))

private def cutoffCoeff (β : ℝ → ℝ) (z : ℝ × ℝ) :
    V × V × V →L[ℝ] V × V × V :=
  β z.1 • ContinuousLinearMap.id ℝ (V × V × V) + deriv β z.1 • sSlot

private theorem cutoffCoeff_apply (β : ℝ → ℝ) (z : ℝ × ℝ) (x : V × V × V) :
    cutoffCoeff β z x = (β z.1 • x.1, β z.1 • x.2.1 + deriv β z.1 • x.1,
      β z.1 • x.2.2) := by
  obtain ⟨a, b, c⟩ := x
  simp [cutoffCoeff, sSlot]

private theorem norm_cutoffCoeff_le (β : ℝ → ℝ) (z : ℝ × ℝ) :
    ‖cutoffCoeff (V := V) β z‖ ≤ |β z.1| + |deriv β z.1| := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
  · exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  · refine mul_le_of_le_one_right (abs_nonneg _) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simp [sSlot, Prod.norm_def]

private theorem memLp_cutoffCoeff {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) {K : ℝ}
    (hK : ∀ s, |β s| + |deriv β s| ≤ K) :
    MemLp (cutoffCoeff (V := V) β) ∞ stripMeasure := by
  have hc : Continuous (cutoffCoeff (V := V) β) :=
    ((hβ.continuous.comp continuous_fst).smul continuous_const).add
      (((hβ.continuous_deriv (by norm_num)).comp continuous_fst).smul continuous_const)
  exact memLp_top_of_bound hc.aestronglyMeasurable K (ae_of_all _ fun z ↦
    (norm_cutoffCoeff_le β z).trans (hK z.1))

private def multiplier (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : ℝ → ℝ)
    (hβ : ContDiff ℝ 2 β) (K : ℝ) (hK : ∀ s, |β s| + |deriv β s| ≤ K) :
    Lp (V × V × V) p stripMeasure →L[ℝ] Lp (V × V × V) p stripMeasure :=
  Lp.operatorMultiplication p ((memLp_cutoffCoeff hβ hK).toLp (cutoffCoeff β))

private theorem multiplier_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : ℝ → ℝ)
    (hβ : ContDiff ℝ 2 β) (K : ℝ) (hK : ∀ s, |β s| + |deriv β s| ≤ K)
    (x : Lp (V × V × V) p stripMeasure) :
    multiplier p β hβ K hK x =ᵐ[stripMeasure] fun z ↦ cutoffCoeff β z (x z) := by
  filter_upwards [Lp.operatorMultiplication_ae
    ((memLp_cutoffCoeff hβ hK).toLp (cutoffCoeff (V := V) β)) x,
    (memLp_cutoffCoeff (V := V) hβ hK).coeFn_toLp] with z hz hβz
  simpa only [multiplier, hβz] using hz

private theorem smul_mem_testSection {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (ξ : testSection F₀ F₁) :
    (fun z : ℝ × ℝ ↦ β z.1 • ξ.1 z) ∈ testSection F₀ F₁ := by
  obtain ⟨hξ, hξ₀, hξ₁, R, hR⟩ := mem_testSection_iff.mp ξ.2
  exact ⟨(hβ.comp contDiff_fst).smul hξ, fun s ↦ F₀.smul_mem _ (hξ₀ s),
    fun s ↦ F₁.smul_mem _ (hξ₁ s), R, fun s t hs ↦ by simp only [hR s t hs, smul_zero]⟩

private theorem jet_smul {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (ξ : testSection F₀ F₁)
    (z : ℝ × ℝ) :
    jet (fun w ↦ β w.1 • ξ.1 w) z = cutoffCoeff β z (jet (ξ : ℝ × ℝ → V) z) := by
  have hd : HasFDerivAt (fun w ↦ β w.1 • ξ.1 w) _ z :=
    ((hβ.differentiable (by norm_num) z.1).hasDerivAt.hasFDerivAt.comp z
      hasFDerivAt_fst).smul
      ((contDiff_one_of_mem_testSection ξ.2).differentiable one_ne_zero z).hasFDerivAt
  simp only [jet_apply, hd.fderiv, cutoffCoeff_apply]
  ext <;> simp [add_comm]

private theorem multiplier_mem (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (K : ℝ)
    (hK : ∀ s, |β s| + |deriv β s| ≤ K) {x : Lp (V × V × V) p stripMeasure}
    (hx : x ∈ W1p F₀ F₁ p) : multiplier p β hβ K hK x ∈ W1p F₀ F₁ p := by
  refine subset_of_isClosed F₀ F₁ p
    ((isClosed_W1p F₀ F₁ p).preimage (multiplier p β hβ K hK).continuous) ?_ hx
  rintro _ ⟨ξ, rfl⟩
  change multiplier p β hβ K hK (testJet F₀ F₁ p ξ) ∈ W1p F₀ F₁ p
  have heq : multiplier p β hβ K hK (testJet F₀ F₁ p ξ) =
      testJet F₀ F₁ p ⟨_, smul_mem_testSection hβ ξ⟩ := by
    apply Lp.ext
    filter_upwards [multiplier_ae p β hβ K hK (testJet F₀ F₁ p ξ),
      testJet_ae F₀ F₁ p ξ, testJet_ae F₀ F₁ p ⟨_, smul_mem_testSection hβ ξ⟩]
      with z hm hξ hβξ
    rw [hm, hξ, hβξ, jet_smul hβ ξ z]
  rw [heq]
  exact testJet_mem F₀ F₁ p _

private theorem norm_multiplier_apply_le (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (K : ℝ)
    (hK : ∀ s, |β s| + |deriv β s| ≤ K) (x : Lp (V × V × V) p stripMeasure) :
    ‖multiplier p β hβ K hK x‖ ≤ K * ‖x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiplier_ae p β hβ K hK x] with z hz
  rw [hz]
  have hcoeff : ‖cutoffCoeff (V := V) β z‖ ≤ K :=
    (norm_cutoffCoeff_le (V := V) β z).trans (hK z.1)
  exact ((cutoffCoeff (V := V) β z).le_opNorm (x z)).trans
    (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg (x z)))

variable (F₀ F₁ p)

/-- Multiplication by a smooth scalar cutoff in the longitudinal direction, including its
derivative on jets. It preserves the completed fixed boundary conditions. -/
def multiply (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (K : ℝ)
    (hK : ∀ s, |β s| + |deriv β s| ≤ K) : W1p F₀ F₁ p →L[ℝ] W1p F₀ F₁ p :=
  ((multiplier p β hβ K hK).comp (W1p F₀ F₁ p).subtypeL).codRestrict (W1p F₀ F₁ p)
    (fun x ↦ multiplier_mem β hβ K hK x.2)

/-- The cutoff map acts on values and both derivatives by the product rule, almost
everywhere on the strip. -/
theorem multiply_ae (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (K : ℝ)
    (hK : ∀ s, |β s| + |deriv β s| ≤ K) (x : W1p F₀ F₁ p) :
    (multiply F₀ F₁ p β hβ K hK x : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure]
      fun z ↦ (β z.1 • (x.1 z).1, β z.1 • (x.1 z).2.1 + deriv β z.1 • (x.1 z).1,
        β z.1 • (x.1 z).2.2) :=
  (multiplier_ae p β hβ K hK x.1).trans (Eventually.of_forall fun z ↦ cutoffCoeff_apply β z _)

/-- Multiplication is bounded in the strip Sobolev norm by the sum of the scalar and
derivative bounds. In particular this estimate is independent of neck translation. -/
theorem norm_multiply_le (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (K : ℝ)
    (hK : ∀ s, |β s| + |deriv β s| ≤ K) : ‖multiply F₀ F₁ p β hβ K hK‖ ≤ K := by
  have hK₀ : 0 ≤ K := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hK 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hK₀ fun x ↦ ?_
  exact norm_multiplier_apply_le β hβ K hK x.1

end JainFirst.StripGluing.Sobolev
