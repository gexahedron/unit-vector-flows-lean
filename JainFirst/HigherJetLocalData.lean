module

public import JainFirst.HigherJetCoordinateTransport
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import TauCeti.Analysis.Calculus.UniformJets
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Localizing smoothly converging coordinate data

Continuous convergence of every spatial derivative gives uniform bounds on compact
sets. One fixed smooth cutoff globalizes an entire family of coordinate coefficients
while preserving those bounds in every order and agreeing near a prescribed compact set.
-/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.HigherConvergence

private theorem continuousOn_sequence {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {K : Set E} {f : ℕ → E → F} {g : E → F}
    (hf : ∀ n, ∀ x ∈ K, ContinuousAt (f n) x)
    (hg : ∀ x ∈ K, ContinuousAt g x)
    (h : ∀ x ∈ K, Tendsto (uncurry f) (atTop ×ˢ 𝓝 x) (𝓝 (g x))) :
    ContinuousOn (fun p : OnePoint ℕ × E => p.1.elim (g p.2) (fun n => f n p.2))
      (univ ×ˢ K) := by
  rintro ⟨n, x⟩ ⟨-, hx⟩
  apply ContinuousAt.continuousWithinAt
  induction n using OnePoint.rec with
  | infty =>
    rw [ContinuousAt, nhds_prod_eq, OnePoint.nhds_infty_eq, sup_prod, tendsto_sup,
      coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    constructor
    · rw [← map_id (f := 𝓝 x), prod_map_map_eq, tendsto_map'_iff]
      exact h x hx
    · rw [pure_prod, tendsto_map'_iff]
      exact hg x hx
  | coe n =>
    rw [ContinuousAt, nhds_prod_eq, OnePoint.nhds_coe_eq, nhds_discrete, map_pure,
      pure_prod, tendsto_map'_iff]
    exact hf n x hx

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth convergence on an open set bounds all members and all derivatives through
each finite order on any compact subset. The finite prefix is included in the bound. -/
theorem exists_uniform_jet_bound_of_convergence {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {f : ℕ → E → F} {f₀ : E → F}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hf₀ : ContDiffOn ℝ ∞ f₀ U)
    (hconv : ∀ k : ℕ, ∀ x ∈ U, TendstoContDiffAt ℝ k f f₀ atTop x) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ i ≤ k, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ i (f n) x‖ ≤ B := by
  have hb : HasUniformJetBoundsOn ℝ k K f := by
    rw [hasUniformJetBoundsOn_iff]
    intro i hi
    have hc := continuousOn_sequence
      (fun n x hx => ((hf n).contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_iteratedFDeriv
        (by simp : (i : ℕ∞ω) ≤ ∞))
      (fun x hx => (hf₀.contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_iteratedFDeriv
        (by simp : (i : ℕ∞ω) ≤ ∞))
      (fun x hx => (hconv i x (hKU hx)).tendsto_iteratedFDeriv le_rfl)
    obtain ⟨B, hB⟩ := (isCompact_univ.prod hK).exists_bound_of_continuousOn hc
    exact ⟨B, fun n x hx => hB ((n : OnePoint ℕ), x) ⟨mem_univ _, hx⟩⟩
  obtain ⟨B, hB, hb⟩ := hb.bound_all le_rfl
  exact ⟨B, hB, fun n i hi x hx => hb i hi n x hx⟩

variable [FiniteDimensional ℝ E]

/-- A common cutoff extends a smoothly converging family from an open set to globally
smooth, uniformly jet-bounded data. The same extensions agree with the original data
near every point of the prescribed compact set, independently of the derivative order. -/
theorem exists_uniform_smooth_cutoff_family {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {f : ℕ → E → F} {f₀ : E → F}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hf₀ : ContDiffOn ℝ ∞ f₀ U)
    (hconv : ∀ k : ℕ, ∀ x ∈ U, TendstoContDiffAt ℝ k f f₀ atTop x) :
    ∃ (g : ℕ → E → F) (g₀ : E → F),
      (∀ n, ContDiff ℝ ∞ (g n)) ∧ ContDiff ℝ ∞ g₀ ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ n, g n y = f n y) ∧
      (∀ x ∈ K, g₀ =ᶠ[𝓝 x] f₀) ∧
      (∀ k : ℕ, ∀ x, TendstoContDiffAt ℝ k g g₀ atTop x) ∧
      ∀ k : ℕ, ∀ L : Set E, IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ k, ∀ x ∈ L,
        ‖iteratedFDeriv ℝ i (g n) x‖ ≤ B := by
  obtain ⟨χ, hχ, -, hχone, -, hχU⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  let g (n : ℕ) (x : E) := χ x • f n x
  let g₀ (x : E) := χ x • f₀ x
  have hg (n : ℕ) : ContDiff ℝ ∞ (g n) :=
    (hf n).contDiff_smul_of_tsupport_subset hU hχ.contDiffOn hχU
  have hg₀ : ContDiff ℝ ∞ g₀ :=
    hf₀.contDiff_smul_of_tsupport_subset hU hχ.contDiffOn hχU
  have hc (k : ℕ) (x : E) : TendstoContDiffAt ℝ k g g₀ atTop x := by
    by_cases hx : x ∈ U
    · let S : ℝ × F → F := fun p => p.1 • p.2
      have hS : ContDiff ℝ k S := contDiff_fst.smul contDiff_snd
      have hχx : ContDiffAt ℝ k χ x := hχ.contDiffAt.of_le (by simp)
      have hfx : ContDiffAt ℝ k f₀ x := (hf₀.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
      have hfe : ∀ᶠ p in atTop ×ˢ 𝓝 x, ContDiffAt ℝ k (f p.1) p.2 := by
        filter_upwards [tendsto_snd.eventually (hU.mem_nhds hx)] with p hp
        exact ((hf p.1).contDiffAt (hU.mem_nhds hp)).of_le (by simp)
      have hpair := hχx.tendstoContDiffAt_const.prodMk (hconv k x hx)
        (Eventually.of_forall fun p => hχ.contDiffAt.of_le (by simp)) hfe hχx hfx
      exact hS.contDiffAt.tendstoContDiffAt_const.comp hpair
        (Eventually.of_forall fun _ => hS.contDiffAt)
        (hfe.mono fun p hp => (hχ.contDiffAt.of_le (by simp)).prodMk hp)
        hS.contDiffAt (hχx.prodMk hfx)
    · have hxχ : x ∉ tsupport χ := fun h => hx (hχU h)
      have hzero : ContDiffAt ℝ k (0 : E → F) x := contDiff_const.contDiffAt
      exact hzero.tendstoContDiffAt_const.congr_of_eqOn
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds hxχ)
        (Eventually.of_forall fun n y hy => by
          simp [g, image_eq_zero_of_notMem_tsupport hy])
        (fun y hy => by simp [g₀, image_eq_zero_of_notMem_tsupport hy])
  refine ⟨g, g₀, hg, hg₀, ?_, ?_, hc, ?_⟩
  · intro x hx
    exact (hχone x hx).mono fun y hy n => by simp [g, hy]
  · intro x hx
    exact (hχone x hx).mono fun y hy => by simp [g₀, hy]
  · intro k L hL
    obtain ⟨B, -, hB⟩ := exists_uniform_jet_bound_of_convergence isOpen_univ hL
      (subset_univ L) (fun n => (hg n).contDiffOn) hg₀.contDiffOn
      (fun k x _ => hc k x) k
    exact ⟨B, hB⟩

end JainFirst.HigherConvergence
