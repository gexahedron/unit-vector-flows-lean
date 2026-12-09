module

public import JainFirst.NativeInterface.V2.PolygonMarkedIndex
public import TauCeti.Analysis.Fredholm.SmallPerturbation
public import TauCeti.Analysis.Normed.Operator.Surjective

/-!
# Regularity of a chart section near a regular centre

The native contract `PolygonChart.Realized` asks for Fredholmness, surjectivity and the sliced
index law at **every** zero of the chart region (its conjuncts 14 and 15). For a `C^∞` section on
an open region, all three are open conditions on the derivative, and the derivative depends
continuously on the point. Hence it suffices to know them at the chart centre and to shrink the
region:

* `eventually_surjective`: surjective operators between Banach spaces form a neighbourhood of
  each of their points (bounded nonlinear right inverse and the contraction perturbation bound).
* `exists_open_regular_of_centre`: a `C^∞` section on an open region whose derivative at a point
  `b₀` is surjective and whose restriction to the map directions (`∘ inl`) is Fredholm has an open
  neighbourhood of `b₀` on which all derivatives are surjective and Fredholm, with Fredholm
  restriction to the map directions of the same index as at `b₀`.
* `derivativeRegularity_and_index_of_centre`: the resulting conjuncts 14 and 15 of the native
  contract, for the polygon parameter space `Fin (n - 2) → ℝ`, from the centre data and the
  centre parity of the fixed-domain index.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped BigOperators ContDiff Topology

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Chart

/-- Surjectivity is an open condition on bounded operators between Banach spaces. -/
theorem eventually_surjective {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : E →L[ℝ] F} (hT : Surjective T) : ∀ᶠ S : E →L[ℝ] F in 𝓝 T, Surjective S := by
  obtain ⟨R, hR⟩ := T.exists_nonlinearRightInverse_of_surjective (LinearMap.range_eq_top.mpr hT)
  have hpos : (0 : ℝ) < ((R.nnNorm : ℝ))⁻¹ := inv_pos.mpr (by exact_mod_cast hR)
  filter_upwards [Metric.ball_mem_nhds T hpos] with S hS
  exact ContinuousLinearMap.surjective_of_norm_sub_lt_inv_rightInverse T S R
    (by simpa [dist_eq_norm] using hS)

/-- The full derivative is the coproduct of its restrictions to the two factors. -/
theorem coprod_comp_inl_inr {W P F : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : W × P →L[ℝ] F) :
    (A.comp (ContinuousLinearMap.inl ℝ W P)).coprod (A.comp (ContinuousLinearMap.inr ℝ W P)) =
      A := by
  apply ContinuousLinearMap.ext
  rintro ⟨v, t⟩
  change A (v, 0) + A (0, t) = A (v, t)
  rw [← map_add]
  simp

/-- **Regularity near a regular centre.** -/
theorem exists_open_regular_of_centre {W P F : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {N : W × P → F} {U : Set (W × P)} (hU : IsOpen U) (hN : ContDiffOn ℝ ∞ N U)
    {b₀ : W × P} (hb₀ : b₀ ∈ U)
    (hFixed : ((fderiv ℝ N b₀).comp (ContinuousLinearMap.inl ℝ W P)).IsFredholm)
    (hSurj : Surjective (fderiv ℝ N b₀)) :
    ∃ V : Set (W × P), IsOpen V ∧ b₀ ∈ V ∧ V ⊆ U ∧ ∀ b ∈ V,
      HasFDerivAt N (fderiv ℝ N b) b ∧ (fderiv ℝ N b).IsFredholm ∧
      Surjective (fderiv ℝ N b) ∧
      ((fderiv ℝ N b).comp (ContinuousLinearMap.inl ℝ W P)).IsFredholm ∧
      ((fderiv ℝ N b).comp (ContinuousLinearMap.inl ℝ W P)).index =
        ((fderiv ℝ N b₀).comp (ContinuousLinearMap.inl ℝ W P)).index := by
  have : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  have hc : ContinuousOn (fderiv ℝ N) U := hN.continuousOn_fderiv_of_isOpen hU (by simp)
  have hcA : ContinuousAt (fderiv ℝ N) b₀ := hc.continuousAt (hU.mem_nhds hb₀)
  have hcF : ContinuousAt (fun b ↦ (fderiv ℝ N b).comp (ContinuousLinearMap.inl ℝ W P)) b₀ :=
    hcA.clm_comp continuousAt_const
  have hA₀ : (fderiv ℝ N b₀).IsFredholm := by
    have h := (PolygonFredholm.fredholm_index_with_parameters _
      ((fderiv ℝ N b₀).comp (ContinuousLinearMap.inr ℝ W P)) hFixed).1
    rwa [coprod_comp_inl_inr] at h
  have h1 := hcA.eventually hA₀.eventually_isFredholm_and_index_eq
  have h2 := hcF.eventually hFixed.eventually_isFredholm_and_index_eq
  have h3 := hcA.eventually (eventually_surjective hSurj)
  have h4 : ∀ᶠ b in 𝓝 b₀, b ∈ U := hU.mem_nhds hb₀
  obtain ⟨V, hVsub, hVopen, hb₀V⟩ := mem_nhds_iff.mp (h1.and (h2.and (h3.and h4)))
  refine ⟨V, hVopen, hb₀V, fun b hb ↦ (hVsub hb).2.2.2, fun b hb ↦ ?_⟩
  obtain ⟨⟨hF, -⟩, ⟨hFF, hidx⟩, hS, hbU⟩ := hVsub hb
  have hdiff : DifferentiableAt ℝ N b :=
    ((hN b hbU).contDiffAt (hU.mem_nhds hbU)).differentiableAt (by simp)
  exact ⟨hdiff.hasFDerivAt, hF, hS, hFF, hidx⟩

open JainFirst.NativeInterface.V2 in
/-- **Conjuncts 14 and 15 of the native contract from the centre.** For the polygon parameter
space, regularity at the centre and the centre parity of the fixed-domain index give derivative
regularity and the sliced index law (with its parity) at every point of an open neighbourhood of
the centre, hence at every zero of every region inside it. -/
theorem derivativeRegularity_and_index_of_centre {W F : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {n : ℕ} (hn : 2 ≤ n)
    {N : W × (Fin (n - 2) → ℝ) → F} {U : Set (W × (Fin (n - 2) → ℝ))} (hU : IsOpen U)
    (hN : ContDiffOn ℝ ∞ N U) {b₀ : W × (Fin (n - 2) → ℝ)} (hb₀ : b₀ ∈ U)
    (input : Fin n → ZMod 2) (output : ZMod 2)
    (hFixed : ((fderiv ℝ N b₀).comp
      (ContinuousLinearMap.inl ℝ W (Fin (n - 2) → ℝ))).IsFredholm)
    (hParity : (((fderiv ℝ N b₀).comp
      (ContinuousLinearMap.inl ℝ W (Fin (n - 2) → ℝ))).index : ZMod 2) =
        (∑ i, input i) - output)
    (hSurj : Surjective (fderiv ℝ N b₀)) :
    ∃ V : Set (W × (Fin (n - 2) → ℝ)), IsOpen V ∧ b₀ ∈ V ∧ V ⊆ U ∧
      ∀ U' ⊆ V,
        SectionDerivativeRegularity N U' (fderiv ℝ N) ∧
        ∀ b ∈ U', N b = 0 →
          let A := fderiv ℝ N b
          let fixed := A.comp (ContinuousLinearMap.inl ℝ W (Fin (n - 2) → ℝ))
          PolygonIndexRealization hn fixed A A.index ∧
          (A.index : ZMod 2) = (∑ i, input i) - output + n := by
  obtain ⟨V, hV, hb₀V, hVU, hreg⟩ := exists_open_regular_of_centre hU hN hb₀ hFixed hSurj
  refine ⟨V, hV, hb₀V, hVU, fun U' hU' ↦ ⟨fun b hb _ ↦ ?_, fun b hb _ ↦ ?_⟩⟩
  · obtain ⟨hd, hF, hS, -⟩ := hreg b (hU' hb)
    exact ⟨hd, hF, hS⟩
  · obtain ⟨-, -, -, hFF, hidx⟩ := hreg b (hU' hb)
    refine ⟨polygonIndexRealization_of_fixed_fredholm hn _ hFF, ?_⟩
    rw [polygonIndex_mod_two_iff_fixed hn _ hFF, hidx]
    exact hParity

end JainFirst.Unconditional.Polygon.Chart
