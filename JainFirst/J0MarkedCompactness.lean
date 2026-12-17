module

public import JainFirst.J0FixedDiscCompactness
import all JainFirst.J0FixedDiscCompactness
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Direct finiteness of the actual marked evaluation fibre

No-bubble convergence is strengthened to retain the transported boundary mark.
Fixed-structure extraction then gives sequential compactness in this geometric
sense. If each such convergent sequence in an evaluation fibre is eventually
reparametrized to its limit, the actual quotient fibre is finite. No topology or
manifold structure is assigned to the quotient in this argument.

The local isolation assertion, fixed-structure extraction, and identification of
the actual area integral are explicit hypotheses of the finiteness theorem.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} {J : SmoothAlmostComplexStructure I M} {B : DiscClass L}

/-- Smooth no-bubble convergence with the boundary mark transported by the same
source automorphisms as the maps. This is a relation on actual marked discs. -/
def MarkedDiscConvergesWithoutBubbles
    (u : ℕ → MarkedDisc (L := L) J 1 B) (v : MarkedDisc (L := L) J 1 B) : Prop :=
  ∃ ρ : ℕ → DiscAutomorphism,
    TendstoUniformlyOn (fun n ↦ (u n).map.val ∘ (ρ n).toFun) v.map.val atTop closedDisc ∧
    (∀ (x : M) (s : Set ℂ), IsCompact s →
      s ⊆ closedDisc ∩ v.map.val ⁻¹' (extChartAt I x).source →
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (extChartAt I x ∘ (u n).map.val ∘ (ρ n).toFun) closedDisc)
        (iteratedFDerivWithin ℝ k (extChartAt I x ∘ v.map.val) closedDisc) atTop s) ∧
    Tendsto (fun n ↦ (ρ n).invFun ((u n).mark 0)) atTop (𝓝 (v.mark 0 : ℂ))

/-- Passing to a strict subsequence preserves marked smooth no-bubble convergence. -/
theorem MarkedDiscConvergesWithoutBubbles.subseq
    {u : ℕ → MarkedDisc (L := L) J 1 B} {v : MarkedDisc (L := L) J 1 B}
    (h : MarkedDiscConvergesWithoutBubbles u v) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    MarkedDiscConvergesWithoutBubbles (u ∘ σ) v := by
  obtain ⟨ρ, hval, hder, hmark⟩ := h
  refine ⟨ρ ∘ σ, hval.seq_tendstoUniformlyOn σ hσ.tendsto_atTop, ?_,
    hmark.comp hσ.tendsto_atTop⟩
  intro x s hs hsub k
  exact (hder x s hs hsub k).seq_tendstoUniformlyOn σ hσ.tendsto_atTop

/-- Fixed-structure extraction in a fixed-area class preserves the marked evaluation
constraint and gives convergence of the transported mark to the limit mark. -/
theorem exists_markedDisc_limit_of_fixedCompactness
    {form : SmoothTwoForm I M} {A : ℝ}
    (hcompact : FixedDiscSequentialCompactness form L J A)
    (harea : ∀ v : HolomorphicDisc I L J, v.val.relClass = B → v.val.area form = A)
    (u : ℕ → MarkedDisc (L := L) J 1 B) {p : L}
    (hu : ∀ n, (u n).map.val.eval ((u n).mark 0) = p) :
    ∃ (σ : ℕ → ℕ) (v : MarkedDisc (L := L) J 1 B), StrictMono σ ∧
      v.map.val.area form = A ∧ v.map.val.eval (v.mark 0) = p ∧
      MarkedDiscConvergesWithoutBubbles (u ∘ σ) v := by
  obtain ⟨σ, v, hσ, hvA, hv, hvB⟩ :=
    hcompact (fun n ↦ (u n).map) (fun n ↦ harea _ (u n).class_eq)
  have hvclass : v.val.relClass = B := by
    obtain ⟨n, hn⟩ := hvB.exists
    exact hn.symm.trans (u (σ n)).class_eq
  obtain ⟨ρ, hval, hder⟩ := hv
  let marks (n : ℕ) : ℂ := (ρ n).invFun ((u (σ n)).mark 0)
  have hm (n : ℕ) : marks n ∈ discBoundary :=
    (ρ n).boundary_inv ((u (σ n)).mark 0).property
  obtain ⟨w, hw, τ, hτ, hmark⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq hm
  have hwD : w ∈ closedDisc := sphere_subset_closedBall hw
  have hmarkD : Tendsto (marks ∘ τ) atTop (𝓝[closedDisc] w) :=
    tendsto_nhdsWithin_iff.2 ⟨hmark, Eventually.of_forall fun n ↦
      sphere_subset_closedBall (hm (τ n))⟩
  have hvalues := (hval.seq_tendstoUniformlyOn τ hτ.tendsto_atTop).tendsto_comp
    (v.val.smooth.continuousOn w hwD) hmarkD
  have heval : Tendsto (fun n ↦ (u (σ (τ n))).map.val ((u (σ (τ n))).mark 0))
      atTop (𝓝 (v.val w)) := by
    convert hvalues using 1
    funext n
    exact congrArg (u (σ (τ n))).map.val ((ρ (τ n)).inverse.2
      (sphere_subset_closedBall ((u (σ (τ n))).mark 0).property)).symm
  have hpin (n : ℕ) : (u (σ (τ n))).map.val ((u (σ (τ n))).mark 0) = (p : M) :=
    congrArg Subtype.val (hu (σ (τ n)))
  have heq : v.val w = (p : M) := tendsto_nhds_unique heval (by
    simpa only [hpin] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (p : M)) atTop (𝓝 (p : M))))
  let m : MarkedDisc (L := L) J 1 B :=
    ⟨v, hvclass, ⟨fun _ ↦ ⟨w, hw⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  refine ⟨σ ∘ τ, m, hσ.comp hτ, hvA, Subtype.ext heq, ρ ∘ τ,
    hval.seq_tendstoUniformlyOn τ hτ.tendsto_atTop, ?_, hmark⟩
  intro x s hs hsub k
  exact (hder x s hs hsub k).seq_tendstoUniformlyOn τ hτ.tendsto_atTop

/-- Compactness plus local marked isolation makes the actual quotient evaluation
fibre finite. Isolation concerns smooth convergence with the same transported mark;
it is not inferred merely from effective stabilizer triviality. -/
theorem finite_discEvaluationFiber_of_fixedCompactness_and_isolation
    {form : SmoothTwoForm I M} {A : ℝ}
    (hcompact : FixedDiscSequentialCompactness form L J A)
    (harea : ∀ v : HolomorphicDisc I L J, v.val.relClass = B → v.val.area form = A)
    (p : L)
    (hisolate : ∀ (u : ℕ → MarkedDisc (L := L) J 1 B)
      (v : MarkedDisc (L := L) J 1 B),
      (∀ n, (u n).map.val.eval ((u n).mark 0) = p) →
      v.map.val.eval (v.mark 0) = p → MarkedDiscConvergesWithoutBubbles u v →
        ∀ᶠ n in atTop, (u n).Reparametrized v) :
    Finite (DiscEvaluationFiber (L := L) J B p) := by
  classical
  rcases finite_or_infinite (DiscEvaluationFiber (L := L) J B p) with hfinite | hinfinite
  · exact hfinite
  let := hinfinite
  let f : ℕ ↪ DiscEvaluationFiber (L := L) J B p := Infinite.natEmbedding _
  let u (n : ℕ) : MarkedDisc (L := L) J 1 B := Quotient.out (f n).val
  have hrep (n : ℕ) : Quotient.mk _ (u n) = (f n).val := Quotient.out_eq _
  have hu (n : ℕ) : (u n).map.val.eval ((u n).mark 0) = p := by
    change DiscModuli.eval 0 (Quotient.mk _ (u n)) = p
    rw [hrep]
    exact (f n).property
  obtain ⟨σ, v, hσ, -, hv, hlim⟩ :=
    exists_markedDisc_limit_of_fixedCompactness hcompact harea u hu
  have heq : ∀ᶠ n in atTop, (f (σ n)).val = Quotient.mk _ v := by
    filter_upwards [hisolate (u ∘ σ) v (fun n ↦ hu (σ n)) hv hlim] with n hn
    exact (hrep (σ n)).symm.trans (Quotient.sound hn)
  obtain ⟨N, hN⟩ := eventually_atTop.1 heq
  have he : f (σ N) = f (σ (N + 1)) :=
    Subtype.ext ((hN N le_rfl).trans (hN (N + 1) (Nat.le_succ N)).symm)
  exact False.elim ((Nat.ne_of_lt (hσ (Nat.lt_succ_self N))) (f.injective he))

end JainFirst.Floer
