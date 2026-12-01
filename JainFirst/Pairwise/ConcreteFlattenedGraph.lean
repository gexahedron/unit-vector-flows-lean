module

public import JainFirst.Pairwise.GraphCutoff
public import JainFirst.Pairwise.ConcreteGraphTrace
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace JainFirst.Pairwise.GraphTrace

noncomputable section

open RoundedAbsoluteValue Set
open scoped ContDiff

theorem scaled_lipschitz (R : ℝ) (hR : 0 < R) :
    LipschitzWith 1 (scaled R) := by
  apply lipschitzWith_of_nnNorm_deriv_le ((contDiff_scaled R).differentiable (by simp))
  intro t
  change ‖deriv (scaled R) t‖ ≤ (1 : ℝ)
  simpa only [Real.norm_eq_abs] using deriv_scaled_abs_le_one hR t

theorem scaled_sign (R σ t : ℝ) (hσ : σ ^ 2 = 1) :
    scaled R (σ * t) = scaled R t := by
  rcases sq_eq_one_iff.mp hσ with h | h
  · simp [h]
  · simpa [h] using scaled_even R t

/-- Actual uniform transverse bound for the explicit profile and the actual inverse. -/
theorem concrete_graphEta_bound {R : ℝ} (hR : 0 < R) (σ : ℝ) (hσ : σ ^ 2 = 1)
    (z : TraceBase) (hz : |z.1| < R / 4) :
    |graphEta (scaled R) σ z| ≤ 4 * z.1 ^ 2 / R := by
  let F := scaled R
  let τ := graphTau F σ z
  let r := graphR F σ z
  let s := radialRoot r
  have hr : r ^ 2 < 1 / 4 :=
    graphR_sq_lt_quarter (by positivity : 0 < R / 2) (scaled_lower hR) σ z (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 + r ^ 2 = 1 := by
    dsimp [s, radialRoot]
    rw [Real.sq_sqrt (by linarith)]
    ring
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg r]
  have hτ : σ * s * τ = z.2 :=
    graph_reconstruct_t (by positivity : 0 < R / 2) (scaled_lower hR)
      (contDiff_scaled R).continuous σ hσ z (by linarith)
  have hq : z.1 = r * F τ :=
    (graph_reconstruct_q (by positivity : 0 < R / 2) (scaled_lower hR) σ z).symm
  have hsig : |σ| = 1 := by
    rcases sq_eq_one_iff.mp hσ with h | h <;> simp [h]
  have hFeq : F z.2 = F (s * τ) := by
    rw [← hτ]
    simpa [F, mul_assoc] using scaled_sign R σ (s * τ) hσ
  have hdiff : |F τ - F z.2| ≤ (1 - s) * |τ| := by
    rw [hFeq]
    have h := (scaled_lipschitz R hR).dist_le_mul τ (s * τ)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
    have he : |τ - s * τ| = (1 - s) * |τ| := by
      rw [show τ - s * τ = (1 - s) * τ by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hs1)]
    exact h.trans_eq he
  have hb := collar_eta_bound (m := R / 2) (by positivity) (scaled_lower hR τ)
    (abs_le_scaled hR τ) hs0 hs1 hsq hdiff hq
  have he : graphEta F σ z = σ * (s * F τ - F z.2) := by
    dsimp [graphEta, s, r, τ]
    ring
  rw [he, abs_mul, hsig, one_mul]
  exact hb.trans_eq (by ring)

/-- The actual smooth isotopy of primitives used to flatten the edge collar. -/
def concreteFlattenedPrimitive (R σ δ v : ℝ) : TraceBase → ℝ :=
  flattenedPrimitive (concreteGeneratingFunction R σ) δ v

def concreteFlattenedGraph (R σ δ v : ℝ) : TraceBase → TraceCotangent :=
  differentialGraph (concreteFlattenedPrimitive R σ δ v)

theorem contDiffAt_concreteFlattenedPrimitive {R : ℝ} (hR : 0 < R)
    (σ δ v : ℝ) (z : TraceBase) (hz : |z.1| < R / 4) :
    ContDiffAt ℝ ∞ (concreteFlattenedPrimitive R σ δ v) z :=
  contDiffAt_flattenedPrimitive (contDiffAt_concreteGeneratingFunction hR σ z hz) δ v

theorem concreteFlattenedGraph_injective (R σ δ v : ℝ) :
    Function.Injective (concreteFlattenedGraph R σ δ v) :=
  differentialGraph_injective _

theorem contDiffAt_concreteFlattenedGraph {R : ℝ} (hR : 0 < R)
    (σ δ v : ℝ) (z : TraceBase) (hz : |z.1| < R / 4) :
    ContDiffAt ℝ ∞ (concreteFlattenedGraph R σ δ v) z :=
  contDiffAt_differentialGraph (contDiffAt_concreteFlattenedPrimitive hR σ δ v z hz)

theorem contDiffAt_concreteFlattenedGraph_family {R : ℝ} (hR : 0 < R)
    (σ δ v : ℝ) (z : TraceBase) (hz : |z.1| < R / 4) :
    ContDiffAt ℝ ∞
      (fun w : ℝ × TraceBase => concreteFlattenedGraph R σ δ w.1 w.2) (v, z) :=
  contDiffAt_flattenedGraph_family (contDiffAt_concreteGeneratingFunction hR σ z hz) δ v

theorem concreteFlattenedGraph_fderiv_injective {R : ℝ} (hR : 0 < R)
    (σ δ v : ℝ) (z : TraceBase) (hz : |z.1| < R / 4) :
    Function.Injective (fderiv ℝ (concreteFlattenedGraph R σ δ v) z) :=
  differentialGraph_fderiv_injective (contDiffAt_concreteFlattenedPrimitive hR σ δ v z hz)

theorem concreteFlattenedGraph_pullback_zero {R : ℝ} (hR : 0 < R)
    (σ δ v : ℝ) (z : TraceBase) (hz : |z.1| < R / 4) (u w : TraceBase) :
    traceCotangentForm (fderiv ℝ (concreteFlattenedGraph R σ δ v) z u)
      (fderiv ℝ (concreteFlattenedGraph R σ δ v) z w) = 0 :=
  differentialGraph_pullback_zero (contDiffAt_concreteFlattenedPrimitive hR σ δ v z hz) u w

theorem concreteFlattenedGraph_isEmbedding {R : ℝ} (hR : 0 < R) (σ δ v : ℝ) :
    Topology.IsEmbedding (fun z : {z : TraceBase // |z.1| < R / 4} =>
      concreteFlattenedGraph R σ δ v z) :=
  differentialGraph_isEmbedding (U := {z : TraceBase | |z.1| < R / 4})
    (fun z hz => contDiffAt_concreteFlattenedPrimitive hR σ δ v z hz)

theorem concreteFlattenedGraph_transverse {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (δ v : ℝ) (z : TraceBase) (hz : |z.1| < R / 4) :
    (concreteFlattenedGraph R σ δ v z).2 (0, 1) =
      collarFactor δ v z.1 * graphEta (scaled R) σ z := by
  change fderiv ℝ (flattenedPrimitive (concreteGeneratingFunction R σ) δ v) z (0, 1) = _
  rw [flattenedPrimitive_transverse
    ((contDiffAt_concreteGeneratingFunction hR σ z hz).differentiableAt (by simp)),
    (concreteGeneratingFunction_hasFDerivAt hR σ hσ z hz).fderiv]
  simp

/-- No quantitative derivative estimate for the cutoff is needed to keep the graph in its band. -/
theorem concreteFlattenedGraph_transverse_bound {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (δ : ℝ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (z : TraceBase) (hz : |z.1| < R / 4) :
    |(concreteFlattenedGraph R σ δ v z).2 (0, 1)| ≤ 4 * z.1 ^ 2 / R := by
  rw [concreteFlattenedGraph_transverse hR σ hσ δ v z hz, abs_mul,
    abs_of_nonneg (collarFactor_nonneg δ hv0 hv1 z.1)]
  exact ((mul_le_mul_of_nonneg_right (collarFactor_le_one δ hv0 z.1) (abs_nonneg _)).trans_eq
    (one_mul _)).trans (concrete_graphEta_bound hR σ hσ z hz)

theorem concreteFlattenedGraph_stays_in_band {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (δ : ℝ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (z : TraceBase) (hz : |z.1| < R / 4) :
    |(concreteFlattenedGraph R σ δ v z).2 (0, 1)| < R / 4 := by
  apply (concreteFlattenedGraph_transverse_bound hR σ hσ δ hv0 hv1 z hz).trans_lt
  apply (div_lt_iff₀ hR).mpr
  have hs := (sq_lt_sq₀ (abs_nonneg z.1) (by positivity : 0 ≤ R / 4)).mpr hz
  nlinarith [sq_abs z.1]

theorem concreteFlattenedGraph_zero_section {R σ δ : ℝ} (hδ : 0 < δ)
    {z : TraceBase} (hz : |z.1| < δ / 2) :
    concreteFlattenedGraph R σ δ 1 z = (z, 0) :=
  flattenedGraph_zero_section hδ hz

theorem concreteFlattenedGraph_at_start {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (δ : ℝ) (z : TraceBase) (hz : |z.1| < R / 4) :
    concreteFlattenedGraph R σ δ 0 z = concreteEdgeGraph R σ z := by
  unfold concreteFlattenedGraph concreteFlattenedPrimitive
  rw [flattenedPrimitive_at_start]
  exact congrArg (Prod.mk z) (concreteGeneratingFunction_hasFDerivAt hR σ hσ z hz).fderiv

theorem concreteFlattenedGraph_unchanged {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) {δ : ℝ} (hδ : 0 < δ) (v : ℝ)
    (z : TraceBase) (hz : |z.1| < R / 4) (hδz : δ < |z.1|) :
    concreteFlattenedGraph R σ δ v z = concreteEdgeGraph R σ z := by
  unfold concreteFlattenedGraph concreteFlattenedPrimitive
  rw [flattenedGraph_unchanged hδ v hδz]
  exact congrArg (Prod.mk z) (concreteGeneratingFunction_hasFDerivAt hR σ hσ z hz).fderiv

/-- The original transverse coordinate is exactly zero on the two straight tails. -/
theorem concrete_graphEta_zero_on_tail {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (z : TraceBase) (hz : |z.1| < R / 4)
    (htail : R ≤ |z.2|) : graphEta (scaled R) σ z = 0 := by
  let F := scaled R
  let τ := graphTau F σ z
  let r := graphR F σ z
  let s := radialRoot r
  have hr : r ^ 2 < 1 / 4 :=
    graphR_sq_lt_quarter (by positivity : 0 < R / 2) (scaled_lower hR) σ z (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 + r ^ 2 = 1 := by
    dsimp [s, radialRoot]
    rw [Real.sq_sqrt (by linarith)]
    ring
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg r]
  have ht : σ * s * τ = z.2 :=
    graph_reconstruct_t (by positivity : 0 < R / 2) (scaled_lower hR)
      (contDiff_scaled R).continuous σ hσ z (by linarith)
  have hsig : |σ| = 1 := by
    rcases sq_eq_one_iff.mp hσ with h | h <;> simp [h]
  have ha : |z.2| = s * |τ| := by
    rw [← ht, abs_mul, abs_mul, hsig, abs_of_nonneg hs0, one_mul]
  have hτ : R ≤ |τ| := htail.trans (by
    rw [ha]
    exact (mul_le_mul_of_nonneg_right hs1 (abs_nonneg τ)).trans_eq (one_mul _))
  change σ * s * F τ - σ * F z.2 = 0
  rw [show F τ = |τ| from scaled_eq_abs_of_radius_le hR hτ,
    show F z.2 = |z.2| from scaled_eq_abs_of_radius_le hR htail, ha]
  ring

theorem concreteFlattenedPrimitive_upper_tail {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (q δ v : ℝ) (hq : |q| < R / 4)
    {a b : ℝ} (ha : R < a) (hb : R < b) :
    concreteFlattenedPrimitive R σ δ v (q, a) =
      concreteFlattenedPrimitive R σ δ v (q, b) := by
  apply flattenedPrimitive_constant_on_tail isOpen_Ioi isPreconnected_Ioi q δ v
    (fun t _ => (contDiffAt_concreteGeneratingFunction hR σ (q, t) hq).differentiableAt (by simp))
    ?_ ha hb
  intro t ht
  rw [(concreteGeneratingFunction_hasFDerivAt hR σ hσ (q, t) hq).fderiv]
  simpa using concrete_graphEta_zero_on_tail hR σ hσ (q, t) hq
    (le_trans ht.le (le_abs_self t))

theorem concreteFlattenedPrimitive_lower_tail {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (q δ v : ℝ) (hq : |q| < R / 4)
    {a b : ℝ} (ha : a < -R) (hb : b < -R) :
    concreteFlattenedPrimitive R σ δ v (q, a) =
      concreteFlattenedPrimitive R σ δ v (q, b) := by
  apply flattenedPrimitive_constant_on_tail isOpen_Iio isPreconnected_Iio q δ v
    (fun t _ => (contDiffAt_concreteGeneratingFunction hR σ (q, t) hq).differentiableAt (by simp))
    ?_ ha hb
  intro t ht
  change t < -R at ht
  rw [(concreteGeneratingFunction_hasFDerivAt hR σ hσ (q, t) hq).fderiv]
  simpa using concrete_graphEta_zero_on_tail hR σ hσ (q, t) hq
    (le_trans (by linarith : R ≤ -t) (neg_le_abs t))

/-- Choose the collar width explicitly; no further smallness choice is required. -/
def canonicalFlattenedGraph (R σ v : ℝ) : TraceBase → TraceCotangent :=
  concreteFlattenedGraph R σ (R / 8) v

/-- The complete checked cotangent-coordinate collar deformation. Global manifold
gluing and the lifted cobordism are separate geometric attachments. -/
theorem canonicalFlattenedGraph_spec {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Topology.IsEmbedding (fun z : {z : TraceBase // |z.1| < R / 4} =>
      canonicalFlattenedGraph R σ v z) ∧
    (∀ z : TraceBase, |z.1| < R / 4 →
      ContDiffAt ℝ ∞
        (fun w : ℝ × TraceBase => canonicalFlattenedGraph R σ w.1 w.2) (v, z) ∧
      Function.Injective (fderiv ℝ (canonicalFlattenedGraph R σ v) z) ∧
      (∀ u w : TraceBase, traceCotangentForm
        (fderiv ℝ (canonicalFlattenedGraph R σ v) z u)
        (fderiv ℝ (canonicalFlattenedGraph R σ v) z w) = 0) ∧
      |(canonicalFlattenedGraph R σ v z).2 (0, 1)| < R / 4) ∧
    (∀ z : TraceBase, |z.1| < R / 16 →
      canonicalFlattenedGraph R σ 1 z = (z, 0)) ∧
    (∀ z : TraceBase, R / 8 < |z.1| → |z.1| < R / 4 →
      canonicalFlattenedGraph R σ v z = concreteEdgeGraph R σ z) := by
  refine ⟨concreteFlattenedGraph_isEmbedding hR σ (R / 8) v, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨contDiffAt_concreteFlattenedGraph_family hR σ (R / 8) v z hz,
      concreteFlattenedGraph_fderiv_injective hR σ (R / 8) v z hz,
      concreteFlattenedGraph_pullback_zero hR σ (R / 8) v z hz,
      concreteFlattenedGraph_stays_in_band hR σ hσ (R / 8) hv0 hv1 z hz⟩
  · intro z hz
    exact concreteFlattenedGraph_zero_section (by positivity : 0 < R / 8) (by linarith)
  · intro z houter hz
    exact concreteFlattenedGraph_unchanged hR σ hσ (by positivity) v z hz houter

end
end JainFirst.Pairwise.GraphTrace
