module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootBoundarySphereCut
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootChildRays
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedPivot
public import JainFirst.Unconditional.ContinuationBubbles.FiniteRadialBands

/-! A true sphere at a selected moving original boundary site has
interior child rays, a literal positive clearance width, and the
signed filled-level outer ray on one common original selection. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}
  {time : ℕ → ℝ} {D' : ContinuationData form} {p : R2} {lo hi K : Set M}

/-- The true inner ball at one quarter of clearance is interior; the
outer ray is in the actual native signed boundary chart, while every
child sample and the terminal point is the literal original sphere.
This builds the two endpoints, not the intermediate no-neck result. -/
theorem native_cylindrical_original_mixed_root_endpoints
    {δ : ℝ} {Z : Finset R2} {v w : R2 → M}
    (hW : NativeSelectedBubbleWindows u σ time δ K Z v)
    {lo' hi' : ℝ → Set M} (hFill : NativePunctureRemovalOutcome D' lo' hi' K Z v w)
    (hp : p ∈ Z) (top : Bool) (hEdge : p.2 = if top then 1 else 0)
    {c : ℕ → ℂ} {r : ℕ → ℝ} {m : ℂ → M} {F : Finset ℂ}
    (hAnchor : NativeAffineRootAnchor time c r p)
    (hShape : NativePhysicalChartShape c r (univ : Set ℂ)) (hPlane : hShape.edge = none)
    (T : FrozenPayloadOnChart D' p lo hi K m (univ : Set ℂ))
    (hMap : NativePhysicalAffineMapReadback u σ c r m univ F)
    (hr : ∀ᶠ n in atTop,r n ≠ 0) :
    ∃ (τ : ℕ → ℕ) (d ρ : ℕ → ℝ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ n,0 < d n) ∧ (∀ n,0 < ρ n) ∧ Tendsto d atTop (𝓝 0) ∧ Tendsto ρ atTop (𝓝 0) ∧
      let s := time ∘ τ
      let c' n := c (τ n)-(s n:ℂ)
      let b n := compactSignedNeckCenter top p (c' n)
      let ε n := |r (τ n)|
      (∀ n,0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ RadialBelow ε (fun n ↦ d n/4) ∧
      RadialBelow d ρ ∧ (∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c' n)) ∧
      (∀ᶠ n in atTop, ball (c' n) (d n/4) ⊆ OpenC) ∧
      Tendsto b atTop (𝓝 0) ∧ (∀ n,(b n).im = 0) ∧
      w p ∈ K ∧ w p ∈ (if top then hi' p.1 else lo' p.1) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, Tendsto (fun n ↦ selectedBubbleWindowMap u (σ ∘ τ) s n
        (boundarySourceAffine top p (b n+((ρ n*t:ℝ):ℂ)))) atTop (𝓝 (w p))) ∧
      ∃ (child : ℝ → M) (R₀ : ℝ), MapsTo child univ K ∧ T.payload.attachmentValue ∈ K ∧
        Tendsto child atTop (𝓝 T.payload.attachmentValue) ∧
        ∀ t ≥ R₀, Tendsto (fun n ↦ selectedBubbleWindowMap u (σ ∘ τ) s n
          (L (c' n+((ε n*t:ℝ):ℂ)))) atTop (𝓝 (child t)) := by
  obtain ⟨ν,hν,hνNZ⟩ := extraction_forall_of_eventually (fun _ : ℕ ↦ hr)
  obtain ⟨κ,k,hκ,_,hk,hSign⟩ := exists_common_native_plane_scale_orientation (ι := Unit)
    (hW.strict.comp hν) (fun _ ↦ r ∘ ν) (fun _ ↦ hν.tendsto_atTop.eventually hr)
  let μ := ν ∘ κ
  have hμ : StrictMono μ := hν.comp hκ
  obtain ⟨ξ,d,ρ,hξ,_,hd,hρ,hd₀,hρ₀,hD,hInner,hOuter,hB,hBR,hK,hOut⟩ :=
    (hW.refine hμ).exists_actual_boundary_root_sphere_cut hFill hp top hEdge
      (hAnchor.refine hμ) (hShape.refine hμ) hPlane (hμ.tendsto_atTop.eventually hr)
  let τ := μ ∘ ξ
  have hτ : StrictMono τ := hμ.comp hξ
  let c' n := c (τ n) - (time (τ n):ℂ)
  have hnz (n : ℕ) : 0 < |r (τ n)| := abs_pos.2 (hνNZ (κ (ξ n)))
  have he₀ : Tendsto (fun n ↦ |r (τ n)|) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,abs_zero] using (hAnchor.2.comp hτ.tendsto_atTop).abs
  have hI : RadialBelow (fun n ↦ |r (τ n)|) (fun n ↦ d n/4) := by
    have hh := hInner.mul_const (4 : ℝ)
    rw [zero_mul] at hh
    refine hh.congr fun n ↦ ?_
    change (|r (τ n)|/d n)*4 = |r (τ n)|/(d n/4)
    rw [div_div_eq_mul_div]
    ring
  have hD' : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (c' n) := by
    filter_upwards [hD] with n hn
    cases top <;> simpa [c',τ,cylindricalSphereClearance] using hn
  have hClear : ∀ᶠ n in atTop,ball (c' n) (d n/4) ⊆ OpenC :=
    compact_boundary_root_mixed_inner_ball_open top hd hd₀ hD'
  have hTrace : w p ∈ (if top then hi' p.1 else lo' p.1) := by
    cases top
    · have h' : (p.1,(0 : ℝ)) = p := Prod.ext rfl hEdge.symm
      exact h' ▸ hFill.lower_trace p.1
    · have h' : (p.1,(1 : ℝ)) = p := Prod.ext rfl hEdge.symm
      exact h' ▸ hFill.upper_trace p.1
  obtain ⟨hKid,hMark,hLim,R₀,hIn⟩ := packed_original_root_sphere_child_ray T
    (hMap.refine hτ) (time ∘ τ) (hk ()) (hξ.tendsto_atTop.eventually (hSign ()))
  exact ⟨τ,d,ρ,hτ,hW.strict.comp hτ,hd,hρ,hd₀,hρ₀,hnz,he₀,hI,hOuter,hD',hClear,hB,hBR,
    hK,hTrace,hOut,_,R₀,hKid,hMark,hLim,hIn⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_cylindrical_original_mixed_root_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_cylindrical_original_mixed_root_endpoints
