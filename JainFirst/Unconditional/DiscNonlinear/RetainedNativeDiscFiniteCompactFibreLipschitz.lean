module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscCompactFeatureClosure
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceCompactQuadratic

/-! One coefficient Lipschitz bound for a finite family of actual
compact fibre supports. This isolates the analytic and finite maximum
steps from any geometric choice of a row. -/

public noncomputable section

open Function Metric Set
open scoped BigOperators ContDiff

namespace JainFirst.Unconditional.DiscNonlinear

open JainFirst.Analysis JainFirst.Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1450000

variable {I Z E : Type}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Full fibre slices in compact true domains give one bound jointly
for both measured nonlinear coefficients. -/
theorem exists_finite_compact_spatial_fibre_lipschitz [Finite I] [FiniteDimensional ℝ E]
    (G : I → Z × E → E →L[ℝ] E) (F : I → Z × E → E)
    (S : I → Set Z) (K Ω : I → Set (Z × E)) {r : ℝ} (hr : 0 < r)
    (hK : ∀ i, IsCompact (K i)) (hΩ : ∀ i, IsOpen (Ω i))
    (hIn : ∀ i, K i ⊆ Ω i) (hProd : ∀ i, S i ×ˢ closedBall (0:E) r ⊆ K i)
    (hG : ∀ i, ContDiffOn ℝ ∞ (G i) (Ω i))
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (Ω i)) :
    ∃ C > (0:ℝ), ∀ i, ∀ q ∈ S i, ∀ x y : E,
      x ∈ ball 0 (r/2) → y ∈ ball 0 (r/2) →
      ‖G i (q,x)-G i (q,y)‖ ≤ C*‖x-y‖ ∧
        ‖fiberHadamardFactor (F i) (q,x)-fiberHadamardFactor (F i) (q,y)‖ ≤ C*‖x-y‖ := by
  classical
  let := Fintype.ofFinite I
  have hData (i : I) := exists_compact_feature_closure_open_fibre_domain hr.le
    (hK i) (hΩ i) (hIn i) (hProd i)
  have hC (i : I) : IsCompact (closure (S i)) := (hData i).1
  choose U hU hSU hDom using fun i ↦ (hData i).2
  have hEach (i : I) := exists_spatialSplice_fibre_lipschitz_of_compact (G i) (F i)
    (hC i) (hU i) (hSU i) hr ((hG i).mono (hDom i)) ((hF i).mono (hDom i))
  choose L hL hLip using hEach
  let C := 1 + ∑ i : I, L i
  have hS₀ : 0 ≤ ∑ i : I, L i := Finset.sum_nonneg fun i _ ↦ hL i
  have hC₀ : 0 < C := by dsimp [C]; linarith
  refine ⟨C,hC₀,?_⟩
  intro i q hq x y hx hy
  obtain ⟨hP,hZ⟩ := hLip i q (subset_closure hq) x y hx hy
  have hLC : L i ≤ C := by
    have hs : L i ≤ ∑ i : I, L i :=
      Finset.single_le_sum (fun j _ ↦ hL j) (Finset.mem_univ i)
    dsimp [C]
    linarith
  exact ⟨hP.trans (mul_le_mul_of_nonneg_right hLC (norm_nonneg _)),
    hZ.trans (mul_le_mul_of_nonneg_right hLC (norm_nonneg _))⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_finite_compact_spatial_fibre_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_finite_compact_spatial_fibre_lipschitz

end JainFirst.Unconditional.DiscNonlinear
