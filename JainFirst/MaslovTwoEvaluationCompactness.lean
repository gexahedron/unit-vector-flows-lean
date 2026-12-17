module

public import JainFirst.StableExtraction2Minimal
public import JainFirst.StableExtraction2Accounting
public import JainFirst.HolomorphicDiscEnergyGap
public import JainFirst.Floer.DiscPotential
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Minimal-area compactness with a boundary evaluation constraint

At the first positive disc area, conservation of area and a strict sphere-area bound leave
exactly one positive-area disc component. This is valid for any positive threshold, not just
the triangle's `2π`. In a monotone problem, positivity of area and a minimal positive Maslov
index at least two give the disc threshold from the energy-gap theorem.

The integrated minimal-disc compactness result also preserves a moving boundary mark. The
mark is transported by the inverse source automorphism and has a convergent subsequence on
the circle. Uniform convergence then preserves evaluation, and eventual class equality fixes
the relative class of the limit. This proves the sequential no-bubble assertion needed for
evaluation fibres. `MinimalDiscCompactness` remains an explicit analytic premise; its
reduction to C¹ extraction and higher-jet bounds is in `StableExtraction2Minimal`.

The strict sphere-area bound is essential to this energy-only argument. Minimal Maslov
number at least two alone does not imply that bound for an arbitrary ambient manifold.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst

/-- At a minimal positive disc area, the stable area identity forces one full-area disc,
zero area on all other discs, and zero area on every sphere. The sphere bound is strict. -/
theorem exists_single_disc_of_minimal_area {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {A : ℝ} (hA : 0 < A)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hdisc : ∀ i, 0 < a i → A ≤ a i) (hsphere : ∀ j, 0 < b j → A < b j)
    (harea : (∑ i, a i) + ∑ j, b j = A) :
    ∃ i, a i = A ∧ (∀ j ≠ i, a j = 0) ∧ ∀ j, b j = 0 := by
  classical
  have hs (j : κ) : b j = 0 := by
    by_contra hj
    have hpos := hsphere j (lt_of_le_of_ne (hb j) (Ne.symm hj))
    have hjle := Finset.single_le_sum (f := b) (fun k _ ↦ hb k) (Finset.mem_univ j)
    have hnonneg := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ ha i)
    linarith
  have hsum : ∑ i, a i = A := by simpa only [hs, Finset.sum_const_zero, add_zero] using harea
  obtain ⟨i, hi⟩ : ∃ i, 0 < a i := by
    by_contra! h
    have hz (i : ι) : a i = 0 := le_antisymm (h i) (ha i)
    simp only [hz, Finset.sum_const_zero] at hsum
    linarith
  obtain ⟨heq, -, hrest⟩ := StableExtraction.full_area_and_zero_complement_of_budget
    ha hsum.le (hdisc i hi)
  exact ⟨i, heq, hrest, hs⟩

namespace Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- No-bubble convergence is preserved by passing to a strict subsequence, with the same
limit and the restricted source automorphisms. -/
theorem DiscConvergesWithoutBubbles.subseq {L : Set M} {u : ℕ → Disc I L} {v : Disc I L}
    (h : DiscConvergesWithoutBubbles u v) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    DiscConvergesWithoutBubbles (u ∘ σ) v := by
  obtain ⟨ρ, hval, hder⟩ := h
  refine ⟨ρ ∘ σ, ?_, ?_⟩
  · exact hval.seq_tendstoUniformlyOn σ hσ.tendsto_atTop
  · intro x s hs hsub k
    exact (hder x s hs hsub k).seq_tendstoUniformlyOn σ hσ.tendsto_atTop

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M]
  {F H' N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M} {hform : form.IsNondegenerate} {j : N → M}

/-- For a tame structure on a compact pair, the actual monotonicity identity and a minimal
positive Maslov index at least two imply the `2τ` bound for every nonconstant disc. The
positivity input is the integrated geometric energy-gap theorem, not an extra hypothesis. -/
theorem HolomorphicDisc.two_mul_monotonicity_le_area
    (hL : hform.IsLagrangianEmbedding I' j) {J : SmoothAlmostComplexStructure I M}
    (hJ : form.Tames J) {τ : ℝ} (hτ : 0 < τ) (μ : DiscClass (range j) →+ ℤ)
    (hmin : ∀ B, 0 < μ B → 2 ≤ μ B)
    (harea : ∀ u : HolomorphicDisc I (range j) J,
      u.val.area form = τ * (μ u.val.relClass : ℝ))
    (u : HolomorphicDisc I (range j) J) (hu : u.val.Nonconstant) :
    2 * τ ≤ u.val.area form := by
  obtain ⟨ε, hε, hgap⟩ := exists_pos_disc_area_gap hJ hL
  have hpos : 0 < u.val.area form := hε.trans_le (u.le_area_of_gap hgap hu)
  have hμpos : 0 < (μ u.val.relClass : ℝ) := by
    rw [harea u] at hpos
    exact pos_of_mul_pos_right hpos hτ.le
  have hμpos' : 0 < μ u.val.relClass := by exact_mod_cast hμpos
  have hμ : 2 ≤ μ u.val.relClass := hmin u.val.relClass hμpos'
  rw [harea u, mul_comm 2 τ]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hμ) hτ.le

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ F]
  [I'.Boundaryless] [CompactSpace N] [IsManifold I' ∞ N] in
/-- Minimal-disc compactness preserves a fixed relative class and a converging boundary
evaluation constraint. The boundary mark is allowed to move and to approach any point of
the circle. The conclusion includes a smooth unbubbled disc limit in the original class. -/
theorem exists_marked_limit_of_minimalDiscCompactness
    (hL : hform.IsLagrangianEmbedding I' j) (hcompact : MinimalDiscCompactness hL)
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    {A : ℝ} (hJ : ∀ n, form.Compatible (J n)) (hJ₀ : form.Compatible J₀)
    (hJlim : StructuresConverge J J₀) (hA : 0 < A)
    (hdisc : ∀ v : HolomorphicDisc I (range j) J₀,
      v.val.Nonconstant → A ≤ v.val.area form)
    (hsphere : ∀ v : HolomorphicSphere J₀,
      (∃ x y, v.val x ≠ v.val y) → A < v.area form)
    (u : (n : ℕ) → HolomorphicDisc I (range j) (J n))
    (hu : ∀ n, (u n).val.area form = A) {B : DiscClass (range j)}
    (hB : ∀ n, (u n).val.relClass = B) (z : ℕ → discBoundary) {p : range j}
    (hp : Tendsto (fun n ↦ (u n).val (z n)) atTop (𝓝 (p : M))) :
    ∃ (σ : ℕ → ℕ) (v : HolomorphicDisc I (range j) J₀) (w : discBoundary),
      StrictMono σ ∧ v.val.area form = A ∧ v.val.relClass = B ∧
        DiscConvergesWithoutBubbles (fun n ↦ (u (σ n)).val) v.val ∧ v.val.eval w = p := by
  obtain ⟨σ, v, hσ, hvA, hv, hvB⟩ := hcompact J J₀ A hJ hJ₀ hJlim hA hdisc hsphere u hu
  have hvclass : v.val.relClass = B := by
    obtain ⟨n, hn⟩ := hvB.exists
    exact hn.symm.trans (hB (σ n))
  obtain ⟨ρ, hval, hder⟩ := hv
  let marks (n : ℕ) : ℂ := (ρ n).invFun (z (σ n))
  have hm (n : ℕ) : marks n ∈ discBoundary := (ρ n).boundary_inv (z (σ n)).property
  obtain ⟨w, hw, τ, hτ, hmark⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq hm
  have hwD : w ∈ closedDisc := sphere_subset_closedBall hw
  have hmarkD : Tendsto (marks ∘ τ) atTop (𝓝[closedDisc] w) :=
    tendsto_nhdsWithin_iff.2 ⟨hmark, Eventually.of_forall fun n ↦
      sphere_subset_closedBall (hm (τ n))⟩
  have hvalues := (hval.seq_tendstoUniformlyOn τ hτ.tendsto_atTop).tendsto_comp
    (v.val.smooth.continuousOn w hwD) hmarkD
  have heval : Tendsto (fun n ↦ (u (σ (τ n))).val (z (σ (τ n)))) atTop
      (𝓝 (v.val w)) := by
    convert hvalues using 1
    funext n
    exact congrArg (u (σ (τ n))).val ((ρ (τ n)).inverse.2
      (sphere_subset_closedBall (z (σ (τ n))).property)).symm
  have heq : v.val w = (p : M) := tendsto_nhds_unique heval
    (hp.comp (hσ.comp hτ).tendsto_atTop)
  exact ⟨σ ∘ τ, v, ⟨w, hw⟩, hσ.comp hτ, hvA, hvclass,
    (show DiscConvergesWithoutBubbles (fun n ↦ (u (σ n)).val) v.val from
      ⟨ρ, hval, hder⟩).subseq hτ, Subtype.ext heq⟩

/-- For a monotone pair with minimal positive Maslov index at least two, a fixed Maslov-two class
has an unbubbled limit with its boundary evaluation preserved. The remaining compactness
premise is the integrated minimal-disc compactness card, and the sphere bound is strict.
The monotonicity hypothesis equates the actual disc integral with the Maslov pairing. -/
theorem exists_marked_maslovTwo_limit
    (hL : hform.IsLagrangianEmbedding I' j) (hcompact : MinimalDiscCompactness hL)
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    (hJ : ∀ n, form.Compatible (J n)) (hJ₀ : form.Compatible J₀)
    (hJlim : StructuresConverge J J₀) {τ : ℝ} (hτ : 0 < τ)
    (μ : DiscClass (range j) →+ ℤ) (hmin : ∀ B, 0 < μ B → 2 ≤ μ B)
    (harea : ∀ K : SmoothAlmostComplexStructure I M, form.Compatible K →
      ∀ u : HolomorphicDisc I (range j) K,
        u.val.area form = τ * (μ u.val.relClass : ℝ))
    (hsphere : ∀ v : HolomorphicSphere J₀,
      (∃ x y, v.val x ≠ v.val y) → 2 * τ < v.area form)
    (u : (n : ℕ) → HolomorphicDisc I (range j) (J n)) {B : DiscClass (range j)}
    (hB : ∀ n, (u n).val.relClass = B) (hμB : μ B = 2)
    (z : ℕ → discBoundary) {p : range j}
    (hp : Tendsto (fun n ↦ (u n).val (z n)) atTop (𝓝 (p : M))) :
    ∃ (σ : ℕ → ℕ) (v : HolomorphicDisc I (range j) J₀) (w : discBoundary),
      StrictMono σ ∧ v.val.area form = 2 * τ ∧ v.val.relClass = B ∧
        DiscConvergesWithoutBubbles (fun n ↦ (u (σ n)).val) v.val ∧ v.val.eval w = p := by
  apply exists_marked_limit_of_minimalDiscCompactness hL hcompact hJ hJ₀ hJlim
    (mul_pos (by norm_num) hτ)
    (fun v hv ↦ v.two_mul_monotonicity_le_area hL hJ₀.tames hτ μ hmin
      (harea J₀ hJ₀) hv) hsphere u
    (fun n ↦ by rw [harea (J n) (hJ n), hB n, hμB]; norm_num; ring) hB z hp

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The marked no-bubble limit defines an element of the actual quotient evaluation fibre.
This is the final set-theoretic passage from the conclusion of the marked limit theorem to
the quotient. It requires only the displayed disc, class identity and evaluation identity. -/
theorem nonempty_evaluationFiber_of_marked_limit {L : Set M}
    {J : SmoothAlmostComplexStructure I M} {B : DiscClass L} {p : L}
    (v : HolomorphicDisc I L J) (hB : v.val.relClass = B) (w : discBoundary)
    (hw : v.val.eval w = p) : Nonempty (DiscEvaluationFiber J B p) := by
  let m : MarkedDisc (L := L) J 1 B :=
    ⟨v, hB, ⟨fun _ ↦ w, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  exact ⟨⟨Quotient.mk _ m, hw⟩⟩

end Floer

end JainFirst
