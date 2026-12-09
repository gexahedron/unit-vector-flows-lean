module

public import JainFirst.Unconditional.ContinuationBubbles.MaximalPhysicalPacking

/-! Choose growing actual chart trims on a single further original
subsequence. Their disjoint original areas converge to the sum of the
whole physical bubble areas. What remains is the actual original measure
outside those moving footprints, not a newly assigned number. -/

@[expose] public noncomputable section

open BigOperators Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "R2" => (ℝ × ℝ)

variable {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

def PhysicalAffinePacking.covered
    (P : PhysicalAffinePacking u δ N) (m n : ℕ) : Set R2 :=
  ⋃ i, physicalBubbleFootprint (P.center i n) (P.scale i n)
    (trimmedBubbleDomain (P.domain i) (P.attachment i) m)

def PhysicalAffinePacking.coveredMass
    (P : PhysicalAffinePacking u δ N) (m n : ℕ) : ℝ :=
  ∫ q in P.covered m n, continuationDensity D (u (P.subsequence n)).map q

def PhysicalAffinePacking.physicalArea
    (P : PhysicalAffinePacking u δ N) : ℝ :=
  ∑ i, ∫ z in P.domain i, boundaryAreaDensity form (P.map i) (P.domain i) z

theorem PhysicalAffinePacking.domain_closed
    (P : PhysicalAffinePacking u δ N) (i : Fin N) : IsClosed (P.domain i) := by
  rcases P.domain_native i with h | h
  · exact h.symm ▸ isClosed_univ
  · exact h.symm ▸ (isClosed_le continuous_const continuous_im)

theorem PhysicalAffinePacking.eventually_covered_pairwise
    (P : PhysicalAffinePacking u δ N) (m : ℕ) :
    ∀ᶠ n in atTop, Pairwise (Disjoint on fun i ↦
      physicalBubbleFootprint (P.center i n) (P.scale i n)
        (trimmedBubbleDomain (P.domain i) (P.attachment i) m)) := by
  classical
  refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h ↦ (h hij).elim
  exact ((P.pair i j hij).eventually_disjoint_trimmed P.scale_nonzero P.domain P.domain_closed m).mono
    fun _ h _ ↦ physicalBubbleFootprint_disjoint h

/-- On one further genuine selection the accounted original mass converges
to the full physical area of the finite packing. By monotonicity every
fixed earlier trimmed test is eventually counted in that same union. -/
theorem PhysicalAffinePacking.exists_growing_native_residual
    (P : PhysicalAffinePacking u δ N) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧
      (∀ m, P.covered m (τ m) ⊆ closedStrip) ∧
      (∀ m n, m ≤ n → P.covered m (τ n) ⊆ P.covered n (τ n)) ∧
      Tendsto (fun n ↦ P.coveredMass n (τ n)) atTop (𝓝 P.physicalArea) ∧
      (∀ n, (∫ q in closedStrip \ P.covered n (τ n),
          continuationDensity D (u (P.subsequence (τ n))).map q) + P.coveredMass n (τ n) =
        ∫ q in closedStrip, continuationDensity D (u (P.subsequence (τ n))).map q) := by
  classical
  let A (m : ℕ) (i : Fin N) := trimmedBubbleDomain (P.domain i) (P.attachment i) m
  let E (m : ℕ) : ℝ := ∑ i, ∫ z in A m i, boundaryAreaDensity form (P.map i) (P.domain i) z
  have hE : Tendsto E atTop (𝓝 P.physicalArea) := tendsto_finsetSum _ fun i _ ↦
    tendsto_integral_trimmedBubbleDomain (P.domain_closed i) (P.attachment i) (P.area_integrable i)
  have hFixed (m : ℕ) : Tendsto (fun n ↦ P.coveredMass m n) atTop (𝓝 (E m)) := by
    have h := tendsto_finsetSum Finset.univ fun i _ ↦ P.native_test_area m i
    apply h.congr'
    filter_upwards [P.eventually_covered_pairwise m,eventually_all.2 (P.native_test m)] with n hp hs
    symm
    exact integral_iUnion_fintype
      (fun i ↦ (physicalBubbleFootprint_isCompact
        (trimmedBubbleDomain_isCompact (P.domain_closed i) (P.attachment i) m)
          (P.center i n) (P.scale i n)).measurableSet)
      hp (fun i ↦ (continuationDensity_integrable_closed (u (P.subsequence n))).mono_set (hs i))
  have hsmall (m : ℕ) : ∀ᶠ n in atTop, P.covered m n ⊆ closedStrip ∧
      dist (P.coveredMass m n) (E m) < 1/((m : ℝ)+1) := by
    have hr : 0 < (1 / ((m : ℝ)+1)) := by positivity
    filter_upwards [eventually_all.2 (P.native_test m),
      (hFixed m).eventually (ball_mem_nhds (E m) hr)] with n hn h
    exact ⟨iUnion_subset hn,mem_ball.1 h⟩
  choose T hT using fun m ↦ eventually_atTop.1 (hsmall m)
  let τ : ℕ → ℕ := Nat.rec (T 0) (fun n t ↦ max (t+1) (T (n+1)))
  have hτ : StrictMono τ := strictMono_nat_of_lt_succ fun n ↦ by
    change τ n < max (τ n+1) (T (n+1))
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hbound (n : ℕ) : T n ≤ τ n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hcov (n : ℕ) := (hT n (τ n) (hbound n)).1
  refine ⟨τ,hτ,P.strict.comp hτ,hcov,?_,?_,?_⟩
  · intro m n hmn
    exact iUnion_mono fun i ↦ image_mono (image_mono (trimmedBubbleDomain_mono _ _ hmn))
  · have hdist : Tendsto (fun n ↦ dist (P.coveredMass n (τ n)) (E n)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hT n (τ n) (hbound n)).2.le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hdiff : Tendsto (fun n ↦ P.coveredMass n (τ n) - E n) atTop (𝓝 0) :=
      (tendsto_zero_iff_abs_tendsto_zero (fun n ↦ P.coveredMass n (τ n) - E n)).2 (by simpa only [Real.dist_eq, Function.comp_def] using hdist)
    have hh := (hdiff.add hE).congr (fun n ↦ sub_add_cancel _ _)
    simpa only [zero_add] using hh
  · intro n
    have hm : MeasurableSet (P.covered n (τ n)) :=
      MeasurableSet.iUnion fun i ↦ (physicalBubbleFootprint_isCompact
        (trimmedBubbleDomain_isCompact (P.domain_closed i) (P.attachment i) n) _ _).measurableSet
    rw [setIntegral_sdiff hm (continuationDensity_integrable_closed (u (P.subsequence (τ n))))
      (hcov n)]
    change _ - P.coveredMass n (τ n) + P.coveredMass n (τ n) = _
    exact sub_add_cancel _ _

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.domain_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.domain_closed

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.eventually_covered_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.eventually_covered_pairwise

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_growing_native_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_growing_native_residual
