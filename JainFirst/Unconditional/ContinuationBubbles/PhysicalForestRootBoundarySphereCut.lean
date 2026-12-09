module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootClearance
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootLevelOuterRayShape
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootLevelOuterRaySelected

/-! A genuinely planar root bubble may concentrate at the boundary of
its original filled level. The signed level ray and both positive scale
separations then belong to the same original selection. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralEquationPassage ContinuationRemovable StableExtraction StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- In the actual normalized chart at a coarse boundary root, the
bubble is a sphere, its original positive height is strictly larger
than its own width, and the original filled-level ray can be sampled
at a vanishing width strictly larger than that height. Neither
moving the old centre nor extending convergence through a puncture
is used. The output is geometry and a true ray, not no-neck matching. -/
theorem NativeSelectedBubbleWindows.exists_actual_boundary_root_sphere_cut
    {u : ℕ → ContinuationStrip D lower upper input output}
    {σ : ℕ → ℕ} {a : ℕ → ℝ} {δ : ℝ} {K : Set M} {Z : Finset R2} {v w : R2 → M}
    (hW : NativeSelectedBubbleWindows u σ a δ K Z v)
    {D' : ContinuationData form} {lo hi : ℝ → Set M}
    (hFilled : NativePunctureRemovalOutcome D' lo hi K Z v w)
    {p : R2} (hp : p ∈ Z) (top : Bool) (hEdge : p.2 = if top then 1 else 0)
    {c : ℕ → ℂ} {e : ℕ → ℝ} {S : Set ℂ}
    (hAnchor : NativeAffineRootAnchor a c e p)
    (hShape : NativePhysicalChartShape c e S) (hPlane : hShape.edge = none)
    (he : ∀ᶠ n in atTop, e n ≠ 0) :
    let b := fun n ↦ compactSignedNeckCenter top p (c n - (a n : ℂ))
    ∃ (τ : ℕ → ℕ) (d ρ : ℕ → ℝ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ n, 0 < d n) ∧ (∀ n, 0 < ρ n) ∧
      Tendsto d atTop (𝓝 0) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c (τ n))) ∧
      Tendsto (fun n ↦ |e (τ n)| / d n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ d n / ρ n) atTop (𝓝 0) ∧
      Tendsto (b ∘ τ) atTop (𝓝 0) ∧ (∀ n, (b (τ n)).im = 0) ∧
      w p ∈ K ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
        Tendsto (fun n ↦ selectedBubbleWindowMap u (σ ∘ τ) (a ∘ τ) n
          (boundarySourceAffine top p (b (τ n) + (ρ n*t : ℝ)))) atTop (𝓝 (w p)) := by
  obtain ⟨d,hd,hd₀,hLiteral,hRatio⟩ :=
    native_boundary_root_sphere_has_clearance_scale hAnchor hEdge (hShape.planeClearance hPlane) he
  let c₀ (n : ℕ) := c n - (a n : ℂ)
  have hc₀S : ∀ᶠ n in atTop, c₀ n ∈ complexStrip :=
    hShape.eventually_local_center_in_strip a he
  obtain ⟨τ,ρ,hτ,hστ,hρ,hρ₀,_,hB,hReal,_,_,hD,hK,hRay⟩ :=
    hW.exists_filled_root_level_boundary_outer_neck_ray hFilled hp top hEdge hAnchor.1 hc₀S
      (fun _ : Unit ↦ d) (fun _ ↦ hd₀)
  have hD' : Tendsto (fun n ↦ d (τ n)/ρ n) atTop (𝓝 0) := by
    refine (hD ()).congr fun n ↦ ?_
    exact congrArg (fun x : ℝ ↦ x / ρ n) (abs_of_pos (hd (τ n)))
  refine ⟨τ,d ∘ τ,ρ,hτ,hστ,fun n ↦ hd (τ n),hρ,hd₀.comp hτ.tendsto_atTop,hρ₀,
    hτ.tendsto_atTop.eventually hLiteral,hRatio.comp hτ.tendsto_atTop,hD',hB,hReal,hK,?_⟩
  exact hRay

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_actual_boundary_root_sphere_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_actual_boundary_root_sphere_cut
