module

public import JainFirst.Pairwise.HamiltonianImageContinuationLocalRegularity
public import JainFirst.Pairwise.HamiltonianImageContinuationPerturbCurvature

/-!
# Selecting a small regular parameter and counting within a compact chart region

A nowhere dense exceptional set from local transversality never exhausts
a small parameter ball. An actual finite Hamiltonian parameter can be
selected inside any permitted curvature budget. A separate compact
confinement hypothesis in the realized state chart is enough to count its
zeros; this does not assert such global confinement for continuation strips.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- A compact region of the state chart contains only finitely many of the
isolated zeros of a continuous slice. Neither the carrier nor its closure
is changed: these are all zeros in that exact compact set. -/
theorem finite_chartContinuationZeros_of_compact_confinement
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {c : Y} {K : Set X} (hK : IsCompact K) (hF : ContinuousOn f K)
    (hIso : ∀ x ∈ K, f x = c →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, f y = c → y = x) :
    {x ∈ K | f x = c}.Finite := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : K → Y := fun x ↦ f x
  have hc : Continuous F := continuousOn_iff_continuous_domRestrict.1 hF
  have hC : IsCompact (F ⁻¹' ({c} : Set Y)) := (isClosed_singleton.preimage hc).isCompact
  have heq : (Subtype.val : K → X) '' (F ⁻¹' ({c} : Set Y)) = {x ∈ K | f x = c} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hfx⟩
      exact ⟨⟨x, hx⟩, hfx, rfl⟩
  have hZ : IsCompact {x ∈ K | f x = c} := heq ▸ hC.image continuous_subtype_val
  apply hZ.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro x ⟨hxK, hfx⟩
  obtain ⟨U, hUo, hxU, huniq⟩ := hIso x hxK hfx
  refine ⟨U, hUo, ?_⟩
  ext y
  exact ⟨fun hy ↦ huniq y hy.1 hy.2.2, fun hy ↦ by
    have e : y = x := hy
    subst y
    exact ⟨hxU, hxK, hfx⟩⟩

local notation "ρ" => Complex.equivRealProdCLM

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {W : Set ℂ} {n : ℕ}

/-- An actual Hamiltonian parameter avoids any nowhere dense exceptional
set and simultaneously satisfies the prescribed uniform curvature budget.
In particular the exceptional set may be the one obtained from a
realized continuation state chart by the local transversality theorem. -/
theorem ContinuationData.exists_perturbation_avoiding_nowhereDense_small_curvature
    (D : ContinuationData form) (K : Fin n → ContinuationHamiltonianOver I M W)
    {R : ℝ} (hW : ∀ z ∈ W, (ρ z).1 ∈ Icc (-R) R) {C : Set M} (hC : IsCompact C)
    {ε : ℝ} (hε : 0 < ε) {B : Set (Fin n → ℝ)} (hB : IsNowhereDense B) :
    ∃ c ∉ B, ∀ (v : ℝ × ℝ → M), Continuous v → (∀ z ∈ openStrip, v z ∈ C) →
      (∫ z in openStrip,
        |(D.perturbHamiltonian (finiteHamiltonianCombination K c).val 1).curvature z (v z) -
          D.curvature z (v z)|) < ε := by
  obtain ⟨r, hr, hcost⟩ := D.exists_perturbation_curvature_cost_lt K hW hC hε
  have hd : Dense (closure B)ᶜ := (isClosed_isNowhereDense_iff_compl.1
    ⟨isClosed_closure, hB.closure⟩).2
  obtain ⟨c, hc, hcr⟩ := hd.exists_mem_open isOpen_ball
    ⟨0, mem_ball_self hr⟩
  exact ⟨c, fun h ↦ hc (subset_closure h),
    hcost c (by simpa only [Metric.mem_ball, dist_zero_right] using hcr)⟩

end JainFirst.Floer
