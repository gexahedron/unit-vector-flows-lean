module

public import TauCeti.MeasureTheory.Function.Lp.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Module.Annihilator

/-!
# Duality for finite-dimensional real Hilbert-valued equation targets

In orthonormal coordinates, the scalar integral representation of the
`Lᵖ` dual gives the corresponding vector-valued annihilator criterion.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {A V : Type*} [MeasurableSpace A] {μ : Measure A} [SigmaFinite μ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

/-- Every real continuous functional on `Lᵖ(A, V)` pairs with a field in
the conjugate-exponent space when `V` is a finite-dimensional real Hilbert space. -/
theorem exists_dualLp_realInner_representation (hp : 1 < p) (hp_top : p ≠ ⊤)
    (Λ : Lp V p μ →L[ℝ] ℝ) :
    ∃ h : Lp V q μ, ∀ g : Lp V p μ, Λ g = ∫ x, ⟪h x, g x⟫ ∂μ := by
  let ι := Fin (Module.finrank ℝ V)
  let b : OrthonormalBasis ι ℝ V := stdOrthonormalBasis ℝ V
  let inc (i : ι) : ℝ →L[ℝ] V := ContinuousLinearMap.toSpanSingleton ℝ (b i)
  let coeff (i : ι) : V →L[ℝ] ℝ := innerSL ℝ (b i)
  let Λi (i : ι) := Λ.comp ((inc i).compLpL p μ)
  have hscalar (i : ι) : ∃ h : Lp ℝ q μ, Lp.toDual ℝ μ q p h = Λi i :=
    Lp.toDual_surjective hp hp_top (Λi i)
  choose f hf using hscalar
  let h : Lp V q μ := ∑ i, (inc i).compLpL q μ (f i)
  have hsum (r : ℝ≥0∞) [Fact (1 ≤ r)] (u : ι → Lp ℝ r μ) :
      (↑(∑ i, (inc i).compLpL r μ (u i)) : A → V) =ᵐ[μ]
        fun x ↦ ∑ i, u i x • b i := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have hi (i : ι) : ((inc i).compLpL r μ (u i) : A → V) =ᵐ[μ] fun x ↦ u i x • b i :=
      (inc i).coeFn_compLpL (u i)
    filter_upwards [Filter.eventually_all.2 hi] with x hx
    simp only [Finset.sum_apply, hx]
  refine ⟨h, fun g ↦ ?_⟩
  let gi (i : ι) : Lp ℝ p μ := (coeff i).compLpL p μ g
  have hgi (i : ι) : gi i =ᵐ[μ] fun x ↦ ⟪b i, g x⟫ :=
    (coeff i).coeFn_compLpL g
  have hrec : (∑ i, (inc i).compLpL p μ (gi i)) = g := by
    apply Lp.ext
    filter_upwards [hsum p gi, Filter.eventually_all.2 hgi] with x ha hb
    rw [ha]
    simp only [hb]
    exact b.sum_repr' (g x)
  have hint (i : ι) : Integrable (fun x ↦ f i x * gi i x) μ :=
    (Lp.memLp (f i)).integrable_mul (Lp.memLp (gi i))
  calc Λ g = ∑ i, Λi i (gi i) := by
        rw [← hrec, map_sum]
        rfl
    _ = ∑ i, ∫ x, f i x * gi i x ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hf i, Lp.toDual_apply]
    _ = ∫ x, ∑ i, f i x * gi i x ∂μ :=
        (integral_finsetSum _ (fun i _ ↦ hint i)).symm
    _ = ∫ x, ⟪h x, g x⟫ ∂μ := by
        apply integral_congr_ae
        filter_upwards [hsum q f, Filter.eventually_all.2 hgi] with x ha hb
        rw [show h x = ∑ i, f i x • b i from ha, sum_inner]
        simp only [hb, real_inner_smul_left]

/-- A dense-range criterion in terms of the exact conjugate-exponent integral pairing. -/
theorem denseRange_of_zero_realInner_annihilator {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (D : U →L[ℝ] Lp V p μ)
    (hD : ∀ η : Lp V q μ, (∀ u : U, (∫ x, ⟪η x, D u x⟫ ∂μ) = 0) → η = 0) :
    DenseRange D := by
  intro g
  let S := D.toLinearMap.range
  apply (S.mem_topologicalClosure_iff_forall_dual_eq_zero g).2
  intro Λ hΛ
  obtain ⟨η, hη⟩ := exists_dualLp_realInner_representation (q := q) hp hp_top Λ
  have hzero : η = 0 := hD η fun u ↦ (hη (D u)).symm.trans (hΛ (D u) ⟨u, rfl⟩)
  rw [hη g]
  have hfield := Lp.coeFn_zero V q μ
  rw [← hzero] at hfield
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [hfield] with x hx
  simp [hx]

end JainFirst.Native.Slice.Block
