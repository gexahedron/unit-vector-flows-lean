module

public import JainFirst.Pairwise.CobordismFixedBoundaryEndCoordinates
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripSmallEnergy
public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryChartFree
import all JainFirst.Unconditional.Extraction.SmallEnergy.StripCharts

/-!
# Uniform graph-window bounds on one actual noncompact brane end

Only the image of the strip near its limiting intersection is used in the
boundary and interior small-energy estimates. The whole ambient manifold
and both literal cylindrical branes may be noncompact. The end reads the
actual time family, with different fixed structures on the two sides.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold OnePoint

namespace JainFirst.Pairwise

open Floer JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "Iₚ" => 𝓘(ℝ, Point)

variable {E H M B H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ B H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' (⊤ : ℕ∞) N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {A : StripData form} {j : N → M}

/-- The actual family read on the lower side, or after the half-turn that
reads the upper side. -/
def cobordismFixedBoundary_halfReadJ (A : StripData form) (upper : Bool) :
    Point → (x : M) → AlmostComplexStructure (TangentSpace I x) :=
  if upper then stripUpperJ (fun _ ↦ A) (∞ : OnePoint ℕ) else stripLowerJ (fun _ ↦ A) (∞ : OnePoint ℕ)

/-- The actual Hamiltonian in the same orientation as the side window. -/
def cobordismFixedBoundary_halfReadKt (A : StripData form) (upper : Bool) : Point → M → ℝ :=
  if upper then stripUpperKt (fun _ ↦ A) (∞ : OnePoint ℕ) else stripLowerKt (fun _ ↦ A) (∞ : OnePoint ℕ)

/-- A common window estimate at one given point of the actual immersed
boundary. Unlike the global mean-value theorem, this needs only pointwise
local Lagrangian geometry, not compactness of the ambient or the brane. -/
theorem exists_cobordismFixedBoundary_localHalfMeanValue
    (hω : form.IsNondegenerate) (hL : hω.IsLagrangianEmbedding I' j) (p : N)
    {ι : M → W} (hι : ContMDiff I 𝓘(ℝ, W) 1 ι) (upper : Bool) :
    let J := cobordismFixedBoundary_halfReadJ A upper
    let Kt := cobordismFixedBoundary_halfReadKt A upper
    ∃ (O : Set M) (δ C ρ : ℝ), IsOpen O ∧ j p ∈ O ∧ 0 < δ ∧ 0 ≤ C ∧ 0 < ρ ∧ ρ ≤ 1 / 4 ∧
      ∀ (u : Point → M) {t r : ℝ}, t ∈ Icc (0 : ℝ) (1 / 2) → 0 < r → r ≤ ρ →
        let S := ball ((0 : ℝ), t) r ∩ upperHalf
        let e := form.floerEnergyDensity (fun _ _ ↦ 0) Kt u
        ContMDiffOn Iₚ I 3 u S →
        (∀ y ∈ ball ((0 : ℝ), t) r, 0 < y.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J y (u y)) (form.perturbedMFDeriv (fun _ _ ↦ 0) Kt u y).toLinearMap) →
        (∀ y ∈ ball ((0 : ℝ), t) r, y.2 = 0 → u y ∈ range j) →
        IntegrableOn e S → MapsTo u S O →
        0 ≤ r ^ 2 + ∫ y in S, e y → r ^ 2 + ∫ y in S, e y < δ →
        r ^ 2 * ‖fderivWithin ℝ (ι ∘ u) upperHalf (0, t)‖ ^ 2 ≤
          C * (r ^ 2 + ∫ y in S, e y) := by
  let P : OnePoint ℕ → StripData form := fun _ ↦ A
  let J : OnePoint ℕ → Point → (x : M) → AlmostComplexStructure (TangentSpace I x) :=
    if upper then stripUpperJ P else stripLowerJ P
  let Kt : OnePoint ℕ → Point → M → ℝ := if upper then stripUpperKt P else stripLowerKt P
  let Ks : OnePoint ℕ → Point → M → ℝ := stripZero
  let U₀ := ball (0 : Point) 1
  let U := reflectDomain U₀
  let D := closedBall (0 : Point) (3 / 4) ∩ upperHalf
  let J₀ := A.complexStructure.freezeSmooth (if upper then 1 else 0)
  have hU : IsOpen U := isOpen_reflectDomain isOpen_ball
  have hDc : IsCompact D := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_snd)
  have hDH : D ⊆ upperHalf := inter_subset_right
  have hDU : D ⊆ U := fun z hz ↦ inter_upperHalf_subset_reflectDomain U₀
    ⟨closedBall_subset_ball (by norm_num) hz.1, hz.2⟩
  have hdata : HalfChartDataConverge form J Ks Kt U := by
    apply halfChartDataConverge_reflectDomain isOpen_ball
    cases upper
    · exact stripLower_halfChartDataConvergeWithin_const hω A U₀
    · exact stripUpper_halfChartDataConvergeWithin_const hω A U₀
  have hJt (b : OnePoint ℕ) (z : Point) (_ : z ∈ D) (x : M) :
      (hω.symplecticFormAt x).Tames (J b z x) := by
    intro v hv
    cases upper <;> simp only [J, P, Bool.false_eq_true, ite_false, ite_true, stripLowerJ, stripUpperJ,
      SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, domainStructure_apply]
    all_goals exact A.tame _ _ _ hv
  have hJb (b : OnePoint ℕ) (z : Point) (_ : z ∈ U) (hz : z.2 = 0) (x : M) :
      J b z x = J₀.almostComplexStructureAt x := by
    ext v
    cases upper
    · simp only [J, P, J₀, Bool.false_eq_true, ite_false, stripLowerJ, domainStructure_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply, StripData.freezeSmooth_endomorphism]
      exact congrArg (fun t : ℝ ↦ A.complexStructure.tangentEndomorphism (t, x) v) hz
    · have h1 : (stripTop + (-1 : ℝ) • z).2 = 1 := by simp [hz]
      simp only [J, P, J₀, ite_true, stripUpperJ, domainStructure_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply, StripData.freezeSmooth_endomorphism]
      exact congrArg (fun t : ℝ ↦ A.complexStructure.tangentEndomorphism (t, x) v) h1
  have h0U : Complex.equivRealProdCLM (0 : ℂ) ∈ U := by
    rw [map_zero]
    exact inter_upperHalf_subset_reflectDomain U₀ ⟨mem_ball_self zero_lt_one, by simp [upperHalf]⟩
  obtain ⟨V, hVo, hxV, δ₀, hδ₀, C₀, hC₀, hInterior⟩ :=
    exists_interior_local_bound hω hι hU hDc hDU hDH hdata hJt (j p)
  obtain ⟨B, hBo, hxB, ε, hε, δ₁, hδ₁, C₁, hC₁, hBoundary⟩ :=
    exists_boundary_local_bound hω hι (A.freezeSmooth_tames _) hL hU hDc hDU hDH hdata hJt hJb
      (fun _ _ _ _ _ ↦ rfl) p h0U (by simp)
  obtain ⟨b, hb⟩ := hBoundary.exists
  let O := V ∩ B
  let ρ := min (1 / 4 : ℝ) (ε / 4)
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ₄ : ρ ≤ 1 / 4 := min_le_left _ _
  have hρε : ρ ≤ ε / 4 := min_le_right _ _
  refine ⟨O, min δ₀ δ₁, max C₀ C₁, ρ, hVo.inter hBo, ⟨hxV, hxB⟩,
    lt_min hδ₀ hδ₁, hC₀.trans (le_max_left _ _), hρ, hρ₄, ?_⟩
  intro u t r ht hr hrρ
  let z : Point := (0, t)
  let S := ball z r ∩ upperHalf
  let e := form.floerEnergyDensity (Ks b) (Kt b) u
  have hJread : J b = cobordismFixedBoundary_halfReadJ A upper := by cases upper <;> rfl
  have hKtread : Kt b = cobordismFixedBoundary_halfReadKt A upper := by cases upper <;> rfl
  dsimp only
  rw [← hJread, ← hKtread]
  change ContMDiffOn Iₚ I 3 u S →
    (∀ y ∈ ball z r, 0 < y.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J b y (u y)) (form.perturbedMFDeriv (Ks b) (Kt b) u y).toLinearMap) →
    (∀ y ∈ ball z r, y.2 = 0 → u y ∈ range j) → IntegrableOn e S → MapsTo u S O →
    0 ≤ r ^ 2 + ∫ y in S, e y → r ^ 2 + ∫ y in S, e y < min δ₀ δ₁ →
    r ^ 2 * ‖fderivWithin ℝ (ι ∘ u) upperHalf z‖ ^ 2 ≤ max C₀ C₁ * (r ^ 2 + ∫ y in S, e y)
  intro hu hcr htrace he hmap hmass₀ hsmall
  have hr₄ := hrρ.trans hρ₄
  have hz : z ∈ upperHalf := mem_upperHalf.2 ht.1
  have hzn : ‖z‖ ≤ 1 / 2 := by
    simp only [z, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_nonneg ht.1, max_eq_right ht.1]
    exact ht.2
  have hSD : S ⊆ D := fun y hy ↦ ⟨by
    rw [mem_closedBall, dist_zero_right]
    have h := dist_triangle y z (0 : Point)
    rw [dist_zero_right, dist_zero_right] at h
    exact h.trans (add_le_add (mem_ball.1 hy.1).le hzn) |>.trans (by linarith), hy.2⟩
  have hres : r ^ 2 * ‖fderivWithin ℝ (ι ∘ u) upperHalf z‖ ^ 2 ≤
      max C₀ C₁ * (r ^ 2 + ∫ y in S, e y) := by
    by_cases hnear : t < r / 8
    · have hLoc (y : Point) (hy : y ∈ S) : dist (Complex.equivRealProdCLM.symm y) 0 < ε ∧ u y ∈ B := by
        refine ⟨?_, (hmap hy).2⟩
        have hdist := dist_triangle (Complex.equivRealProdCLM.symm y) (Complex.equivRealProdCLM.symm z) (0 : ℂ)
        have hdist₁ := (dist_equivRealProdCLM_symm_le y z).trans_lt (by linarith [mem_ball.1 hy.1] :
          2 * dist y z < 2 * r)
        have hdist₂ : dist (Complex.equivRealProdCLM.symm z) (0 : ℂ) = t := by
          have h := dist_equivRealProdCLM_symm_edge z ht.1
          change dist (Complex.equivRealProdCLM.symm z) (Complex.equivRealProdCLM.symm (0 : Point)) = t at h
          simpa only [map_zero] using h
        rw [hdist₂] at hdist
        linarith [hrρ.trans hρε]
      have h := hb (z₀ := z) (x' := z) hr le_rfl hz hnear inter_subset_left hSD hu hcr htrace he hLoc
        (hsmall.trans_le (min_le_right _ _))
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hmass₀)
    · have h := hInterior (p := b) (z₀ := z) (x' := z) hr le_rfl hz (le_of_not_gt hnear)
        inter_subset_left hSD hu hcr he (fun y hy ↦ (hmap hy).1) (hsmall.trans_le (min_le_left _ _))
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hmass₀)
  exact hres

end JainFirst.Pairwise
