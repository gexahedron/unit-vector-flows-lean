module

public import JainFirst.Pairwise.CobordismFixedBoundaryUniformFirstJet
public import JainFirst.Pairwise.CobordismFixedBoundaryActualTailJets
public import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Uniform true chart jets on both fixed-boundary tails

Use one smooth global readout that agrees with the actual chart near the
limiting point. This connects the local native mean-value estimate to the
nonautonomous bootstrap for every order without any assumed jet bounds.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) Width
local notation "F" out => ite (out = true) (atBot : Filter ℝ) atTop

variable {E H M B₀ B₁ H₀ H₁ N₀ N₁ W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {A : StripData form} {j₀ : N₀ → M} {j₁ : N₁ → M}
  {input output : HamiltonianChord A (range j₀) (range j₁)}

omit [FiniteDimensional ℝ W] in
/-- The actual centered chart has a uniform value and first derivative on
both sides of the physical end. The globally smooth test readout agrees
with the true chart on a neighborhood, not just at the base point. -/
theorem exists_cobordismFixedBoundary_uniformChartFirstJet
    (hω : form.IsNondegenerate) (hL₀ : hω.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (u : Strip A input output) (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    (out : Bool) {p : N₀} {q : N₁}
    (h₀ : j₀ p = (if out then output else input).val chordStart)
    (h₁ : j₁ q = (if out then output else input).val chordStart)
    {ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞}
    (hx : (if out then output else input).val chordStart ∈ ψ.source)
    (hzero : ψ ((if out then output else input).val chordStart) = 0) :
    ∃ B > (0 : ℝ), ∀ᶠ s in F out, ∀ t ∈ Width,
      ‖ψ (stripMap u.map (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap u.map) S (s, t)‖ ≤ B := by
  let x := (if out then output else input).val chordStart
  let v := stripMap u.map
  obtain ⟨b, _, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 (ψ.open_source.mem_nhds hx)
  let re (y : M) := b y • ψ y
  have hre : ContMDiff I 𝓘(ℝ, W) ∞ re := by
    apply contMDiff_of_tsupport
    intro y hy
    have hsrc : y ∈ ψ.source := hb (tsupport_smul_subset_left _ _ hy)
    exact b.contMDiffAt.smul (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hsrc))
  have heq : re =ᶠ[𝓝 x] ψ := b.eventuallyEq_one.mono fun y hy ↦ by
    have hy' : b y = (1 : ℝ) := hy
    change b y • ψ y = ψ y
    rw [hy', one_smul]
  obtain ⟨R, _, C, hC, hbound⟩ := exists_cobordismFixedBoundary_uniformAmbientFirstJet hω hL₀ hL₁
    (hre.of_le (by simp)) u hZero out h₀ h₁
  have hevent : ∀ᶠ s in F out, ∀ t ∈ Width, ‖fderivWithin ℝ (re ∘ v) closedStrip (s, t)‖ ≤ C := by
    cases out
    · exact (eventually_ge_atTop R).mono fun s hs t ht ↦ hbound s t ht hs
    · exact (eventually_le_atBot (-R)).mono fun s hs t ht ↦ hbound s t ht hs
  have hlim := cobordismFixedBoundary_tendsto_actualEnd u hZero out
  obtain ⟨U, hUre, hU, hxU⟩ := _root_.mem_nhds_iff.1 (show {y | re y = ψ y} ∈ 𝓝 x from heq)
  have hnear : ∀ᶠ s in F out, ∀ t ∈ Width, v (s, t) ∈ U :=
    eventually_prod_principal_iff.mp (hlim.eventually (hU.mem_nhds hxU))
  have hlimψ : Tendsto (ψ ∘ v) ((F out) ×ˢ 𝓟 Width) (𝓝 (0 : W)) := by
    have hc := (ψ.contMDiffOn.continuousOn.continuousAt (ψ.open_source.mem_nhds hx)).tendsto.comp hlim
    rwa [hzero] at hc
  have hval : ∀ᶠ s in F out, ∀ t ∈ Width, ‖ψ (v (s, t))‖ < 1 :=
    eventually_prod_principal_iff.mp (hlimψ.eventually (Metric.ball_mem_nhds (0 : W) zero_lt_one)) |>.mono
      (fun s hs t ht ↦ by simpa only [Metric.mem_ball, dist_zero_right, comp_apply] using hs t ht)
  have hStrip : closedStrip = S := Set.ext (fun z ↦ ⟨fun hz ↦ ⟨mem_univ z.1, hz⟩, fun hz ↦ hz.2⟩)
  refine ⟨1 + C, by positivity, ?_⟩
  filter_upwards [hevent, hnear, hval] with s hD hs hv t ht
  have hz : (s, t) ∈ closedStrip := ht
  have hcont := u.smooth.continuousOn (s, t) hz
  have hloc : re ∘ v =ᶠ[𝓝[closedStrip] (s, t)] ψ ∘ v :=
    (hcont.tendsto.eventually (hU.mem_nhds (hs t ht))).mono (fun y hy ↦ hUre hy)
  have hd := hloc.fderivWithin_eq_of_mem (𝕜 := ℝ) hz
  have hEnd : ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ ≤ C := by
    rw [← hStrip, ← hd]
    exact hD t ht
  exact add_le_add (hv t ht).le hEnd

/-- Every true coordinate jet is uniformly bounded on the full end of the
original time-dependent strip, with no autonomous-tail premise. -/
theorem exists_cobordismFixedBoundary_uniformChartJet
    (hω : form.IsNondegenerate) (hL₀ : hω.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (u : Strip A input output) (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    (out : Bool) {p : N₀} {q : N₁}
    (h₀ : j₀ p = (if out then output else input).val chordStart)
    (h₁ : j₁ q = (if out then output else input).val chordStart)
    {ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞}
    (hx : (if out then output else input).val chordStart ∈ ψ.source)
    (hzero : ψ ((if out then output else input).val chordStart) = 0) (k : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ s in F out, ∀ t ∈ Width,
      ‖iteratedFDerivWithin ℝ k (ψ ∘ stripMap u.map) S (s, t)‖ ≤ B := by
  obtain ⟨C, hC, hb⟩ := exists_cobordismFixedBoundary_uniformChartFirstJet hω hL₀ hL₁ u hZero out h₀ h₁ hx hzero
  have hb₀ : ∀ᶠ s in F out, ∀ t ∈ Width,
      ‖ψ (stripMap u.map (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap u.map) S (s, t)‖ ≤
        C * Real.exp (-(0 : ℝ) * |s|) := hb.mono (fun _ hs _ ht ↦ by simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using hs _ ht)
  obtain ⟨B, hB, hjet⟩ := exists_cobordismFixedBoundary_actualEndAllOrders hω hL₀ hL₁ u hZero out h₀ h₁
    hx hzero (rate := 0) le_rfl hC.le hb₀ k
  exact ⟨B, hB, hjet.mono fun _ hs _ ht ↦ by simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using hs _ ht⟩

end JainFirst.Pairwise
