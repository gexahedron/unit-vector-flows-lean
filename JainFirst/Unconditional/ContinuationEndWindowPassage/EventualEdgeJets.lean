module

public import JainFirst.Unconditional.CrossBlock.Compactness.EdgeJets

/-! Boundary bootstrapping on a fixed escaping window. Only the tail that
has entered that window is read as satisfying the endpoint equation. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

open HigherConvergence Floer StripCompactness

set_option autoImplicit false

theorem locallyUniformOn_nat_tail_iff {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    (N : ℕ) {u : ℕ → X → Y} {v : X → Y} {S : Set X} :
    TendstoLocallyUniformlyOn (fun n ↦ u (n + N)) v atTop S ↔
      TendstoLocallyUniformlyOn u v atTop S := by
  constructor
  · intro h A hA x hx
    obtain ⟨T, hT, hev⟩ := h A hA x hx
    obtain ⟨L, hL⟩ := eventually_atTop.1 hev
    refine ⟨T, hT, eventually_atTop.2 ⟨L + N, fun n hn y hy ↦ ?_⟩⟩
    have hh := hL (n - N) (by omega) y hy
    change (v y, u (n - N + N) y) ∈ A at hh
    rwa [show n - N + N = n by omega] at hh
  · intro h A hA x hx
    obtain ⟨T, hT, hev⟩ := h A hA x hx
    obtain ⟨L, hL⟩ := eventually_atTop.1 hev
    exact ⟨T, hT, eventually_atTop.2 ⟨L, fun n hn y hy ↦ hL (n + N) (by omega) y hy⟩⟩

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- At each boundary window, the equation and trace need to hold only
eventually on that window. The conclusion keeps the input sequence and
its given limit, without any further choice of subsequence. -/
theorem eventual_edge_jets {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {j : N → M}
    (hL : hω.IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    {J : ℂ → SmoothAlmostComplexStructure Iₘ M} {J₀ : SmoothAlmostComplexStructure Iₘ M}
    (hJ₀ : form.Tames J₀)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {x : ℂ} (hx : x ∈ Ω) (hx₀ : x.im = 0)
    {u : ℕ → ℂ → M} {v : ℂ → M} (p : M) (hp : v x ∈ (extChartAt Iₘ p).source)
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ (u n) (boundaryHalfPlane ∩ Ω))
    (hTail : ∀ᶠ n in atTop,
      (∀ z ∈ boundaryHalfPlane ∩ Ω,
        mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) boundaryHalfPlane z I =
          J z (u n z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) boundaryHalfPlane z (1 : ℂ))) ∧
      (∀ z ∈ Ω, z.im = 0 → u n z ∈ range j))
    (hfixed : ∀ z ∈ Ω, z.im = 0 → J z = J₀)
    (hA : ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ (J q.1).inChart p q.2)
      (univ ×ˢ (extChartAt Iₘ p).target))
    (hbd : ∀ Q, IsCompact Q → Q ⊆ boundaryHalfPlane ∩ Ω → ∃ C, ∀ n, ∀ z ∈ Q,
      ‖fderivWithin ℝ (e ∘ u n) boundaryHalfPlane z‖ ≤ C)
    (hv : ContinuousOn v (boundaryHalfPlane ∩ Ω))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop
      (boundaryHalfPlane ∩ Ω)) :
    ∃ r > 0, ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ v (boundaryHalfPlane ∩ ball x r) ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt Iₘ p ∘ u n) boundaryHalfPlane)
      (iteratedFDerivWithin ℝ k (extChartAt Iₘ p ∘ v) boundaryHalfPlane) atTop
      (boundaryHalfPlane ∩ ball x r) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hTail
  obtain ⟨r, hr, hreg, hjets⟩ :=
    CrossBlock.Confined.higher_convergence_at_halfPlane_edge_closedLabels
      (Jlim := J) he he' hL hClosed hJ₀ hΩ hx hx₀ p hp
      (u := fun n ↦ u (n + N)) (J := fun _ ↦ J)
      (fun n ↦ hu (n + N)) (fun n ↦ (hN (n + N) (by omega)).1)
      (fun n ↦ (hN (n + N) (by omega)).2) (fun _ ↦ hfixed)
      (fun _ ↦ hA) hA
      (fun k q hq ↦ ((hA.contDiffAt
        ((isOpen_univ.prod (isOpen_extChartAt_target p)).mem_nhds hq)).of_le
          (by simp : (k : ℕ∞ω) ≤ ∞)).tendstoContDiffAt_const)
      (fun Q hQ hQS ↦ (hbd Q hQ hQS).imp fun C hC n ↦ hC (n + N)) hv
      ((locallyUniformOn_nat_tail_iff N).2 hval)
  exact ⟨r, hr, hreg, fun k ↦ (locallyUniformOn_nat_tail_iff N).1 (hjets k)⟩

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.eventual_edge_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.eventual_edge_jets
