module

public import JainFirst.Pairwise.HamiltonianImageContinuationFiniteFamily
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Arbitrarily small curvature cost for genuine finite parameter families

The additional curvature of the smooth compact-core regularizing family
is exactly linear in its real parameters. Its total absolute size is
bounded by a weighted sum of their absolute values over any prescribed
compact target set, uniformly over actual continuous strip maps.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti Topology
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "ρ" => Complex.equivRealProdCLM

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {W : Set ℂ} {n : ℕ}

/-- Read a localized perturbation as the Hamiltonian of a continuation datum
while retaining the original compatible structure. -/
def ContinuationData.withDirectionHamiltonian (D : ContinuationData form)
    (K : ContinuationHamiltonian I M) : ContinuationData form :=
  { D with hamiltonian := K }

omit [IsManifold I ∞ M] in
private theorem continuationHamiltonian_differentiableAt_source (K : ContinuationHamiltonian I M)
    (z : R2) (x : M) : DifferentiableAt ℝ (fun w : R2 ↦ K (w, x)) z :=
  ((K.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable
    (by simp)).differentiableAt

/-- The extra intrinsic length curvature of the finite perturbing family
is precisely the signed sum of the actual Hamiltonian curvatures. -/
theorem ContinuationData.curvature_finiteHamiltonianCombination
    (D : ContinuationData form) (K : Fin n → ContinuationHamiltonianOver I M W)
    (c : Fin n → ℝ) (z : R2) (x : M) :
    (D.perturbHamiltonian (finiteHamiltonianCombination K c).val 1).curvature z x =
      D.curvature z x - ∑ i, c i • (D.withDirectionHamiltonian (K i).val).curvature z x := by
  let L := (finiteHamiltonianCombination K c).val
  have hD := continuationHamiltonian_differentiableAt_source D.hamiltonian z x
  have hL := continuationHamiltonian_differentiableAt_source L z x
  have hder : fderiv ℝ (fun w : R2 ↦ L (w, x)) z =
      ∑ i, c i • fderiv ℝ (fun w : R2 ↦ (K i).val (w, x)) z := by
    change fderiv ℝ (fun w : R2 ↦ ∑ i, c i • (K i).val (w, x)) z = _
    rw [fderiv_fun_sum (u := Finset.univ)]
    · simp only [fderiv_fun_const_smul (continuationHamiltonian_differentiableAt_source _ _ _)]
    · intro i _
      exact (continuationHamiltonian_differentiableAt_source (K i).val z x).const_smul (c i)
  unfold ContinuationData.curvature
  simp only [ContinuationData.perturbHamiltonian_apply, one_smul]
  change fderiv ℝ (fun w : R2 ↦ D.hamiltonian (w, x) - L (w, x)) z (1, 0) = _
  rw [fderiv_fun_sub hD hL, hder, sub_apply, sum_apply]
  rfl

/-- The compact-core Hamiltonian variation has zero exterior Hamiltonians. -/
theorem ContinuationData.withDirectionHamiltonian_zero_ends (D : ContinuationData form)
    (K : ContinuationHamiltonianOver I M W) {R : ℝ} (hW : ∀ z ∈ W, (ρ z).1 ∈ Icc (-R) R) :
    (D.withDirectionHamiltonian K.val).CylindricalEnds R (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  have hz (s t : ℝ) (hs : s ∉ Icc (-R) R) (x : M) :
      (D.withDirectionHamiltonian K.val).hamiltonian ((s, t), x) = 0 := by
    change K.val ((s, t), x) = 0
    apply image_eq_zero_of_notMem_tsupport (f := K.val)
    intro h
    obtain ⟨z, hz, he⟩ := (K.property.2 h).1
    have hh := hW z hz
    rw [he] at hh
    exact hs hh
  exact ⟨fun s hs t x ↦ hz s t (fun h ↦ not_le_of_gt hs h.1) x,
    fun s hs t x ↦ hz s t (fun h ↦ not_le_of_gt hs h.2) x⟩

private theorem ContinuationData.curvature_integrable_of_continuous_map
    (D : ContinuationData form) {R : ℝ} {Hm Hp : ℝ → M → ℝ}
    (hD : D.CylindricalEnds R Hm Hp) (v : R2 → M) (hv : Continuous v) :
    IntegrableOn (fun z ↦ D.curvature z (v z)) openStrip := by
  let F (z : R2) := D.curvature z (v z)
  let B : Set R2 := Icc (-R) R ×ˢ Ioo (0 : ℝ) 1
  have hc : Continuous F := D.continuous_curvature.comp (continuous_id.prodMk hv)
  have hI : IntegrableOn F B := (hc.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hB : MeasurableSet B := measurableSet_Icc.prod measurableSet_Ioo
  have hS : MeasurableSet openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
  have hO : IntegrableOn F (openStrip \ B) := integrableOn_zero.congr_fun
    (fun z hz ↦ (hD.curvature_eq_zero (fun hh ↦ hz.2 ⟨hh, hz.1⟩) (v z)).symm) (hS.diff hB)
  exact (hI.union hO).mono_set (fun z hz ↦ by
    by_cases h : z ∈ B
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩)

/-- The extra absolute curvature cost of the genuine finite family can be
made arbitrarily small by shrinking its actual parameters, uniformly over
all continuous maps into a given compact target set. -/
theorem ContinuationData.exists_perturbation_curvature_cost_bound
    (D : ContinuationData form) (K : Fin n → ContinuationHamiltonianOver I M W)
    {R : ℝ} (hW : ∀ z ∈ W, (ρ z).1 ∈ Icc (-R) R) {C : Set M} (hC : IsCompact C) :
    ∃ B : Fin n → ℝ, (∀ i, 0 < B i) ∧
      ∀ (c : Fin n → ℝ) (v : R2 → M), Continuous v → (∀ z ∈ openStrip, v z ∈ C) →
      (∫ z in openStrip,
        |(D.perturbHamiltonian (finiteHamiltonianCombination K c).val 1).curvature z (v z) -
          D.curvature z (v z)|) ≤ ∑ i, |c i| * B i := by
  let G (i : Fin n) := D.withDirectionHamiltonian (K i).val
  have hends (i) := D.withDirectionHamiltonian_zero_ends (K i) hW
  choose B hB hcost using fun i : Fin n ↦ (G i).exists_curvature_cost_bound (hends i) hC
  refine ⟨B, hB, fun c v hv hvC ↦ ?_⟩
  let f (i : Fin n) (z : R2) := |c i| * |(G i).curvature z (v z)|
  let g (z : R2) :=
    |(D.perturbHamiltonian (finiteHamiltonianCombination K c).val 1).curvature z (v z) -
      D.curvature z (v z)|
  have hInt (i) : IntegrableOn (f i) openStrip :=
    ((G i).curvature_integrable_of_continuous_map (hends i) v hv).abs.const_mul _
  have hSum : IntegrableOn (fun z ↦ ∑ i, f i z) openStrip :=
    integrable_finsetSum _ (fun i _ ↦ hInt i)
  have hbound (z) : g z ≤ ∑ i, f i z := by
    dsimp only [g]
    rw [D.curvature_finiteHamiltonianCombination]
    have heq : D.curvature z (v z) - (∑ i, c i • (G i).curvature z (v z)) -
        D.curvature z (v z) = -(∑ i, c i • (G i).curvature z (v z)) := by abel
    rw [heq, abs_neg]
    simpa only [smul_eq_mul, abs_mul, f] using
      Finset.abs_sum_le_sum_abs (fun i ↦ c i • (G i).curvature z (v z)) Finset.univ
  have hg : Continuous g := (((D.perturbHamiltonian (finiteHamiltonianCombination K c).val 1).continuous_curvature.comp
    (continuous_id.prodMk hv)).sub (D.continuous_curvature.comp (continuous_id.prodMk hv))).abs
  have hIg : IntegrableOn g openStrip :=
    hSum.mono' hg.aestronglyMeasurable (Eventually.of_forall fun z ↦ by simpa [g] using hbound z)
  calc
    (∫ z in openStrip, g z) ≤ ∫ z in openStrip, ∑ i, f i z :=
      integral_mono_ae hIg hSum (Eventually.of_forall hbound)
    _ = ∑ i, ∫ z in openStrip, f i z := integral_finsetSum _ (fun i _ ↦ hInt i)
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
      rw [show (∫ z in openStrip, f i z) = |c i| * ∫ z in openStrip, |(G i).curvature z (v z)| from
        integral_const_mul _ _]
      exact mul_le_mul_of_nonneg_left (hcost i v hvC) (abs_nonneg _)

/-- A single open parameter ball gives any strictly positive prescribed
curvature budget over the entire compact target region. -/
theorem ContinuationData.exists_perturbation_curvature_cost_lt
    (D : ContinuationData form) (K : Fin n → ContinuationHamiltonianOver I M W)
    {R : ℝ} (hW : ∀ z ∈ W, (ρ z).1 ∈ Icc (-R) R) {C : Set M} (hC : IsCompact C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ (c : Fin n → ℝ), ‖c‖ < r → ∀ (v : R2 → M),
      Continuous v → (∀ z ∈ openStrip, v z ∈ C) →
      (∫ z in openStrip,
        |(D.perturbHamiltonian (finiteHamiltonianCombination K c).val 1).curvature z (v z) -
          D.curvature z (v z)|) < ε := by
  obtain ⟨B, hB, hcost⟩ := D.exists_perturbation_curvature_cost_bound K hW hC
  let total := ∑ i, B i
  have htotal : 0 ≤ total := Finset.sum_nonneg fun i _ ↦ (hB i).le
  have hp : 0 < total + 1 := by positivity
  refine ⟨ε / (total + 1), div_pos hε hp, ?_⟩
  intro c hc v hv hvC
  refine (hcost c v hv hvC).trans_lt ?_
  calc
    (∑ i, |c i| * B i) ≤ ‖c‖ * total := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_right
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c i) (hB i).le)
    _ ≤ ‖c‖ * (total + 1) := by gcongr; linarith
    _ < ε := (lt_div_iff₀ hp).1 hc

end JainFirst.Floer
