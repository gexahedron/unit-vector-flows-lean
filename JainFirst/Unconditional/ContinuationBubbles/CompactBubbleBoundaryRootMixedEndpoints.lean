module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootBoundarySphereCut
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootSphereRays
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedPivot
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximal
public import JainFirst.Unconditional.ContinuationBubbles.FiniteRadialBands
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonSign

/-! Literal original endpoints for a planar bubble at a compact
boundary concentration site, on one common strictly selected clock.
The near plane test stays inside its true clearance; the outer test
uses the actual original signed boundary ray of the filled level. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ δ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

/-- A true positive scale for both sides of the actual mixed form.
The one further selection reads the sphere along its real physical
ray, the filled original level along its own signed real edge ray,
and retains the exact intermediate distance to the original edge. -/
theorem compact_boundary_root_mixed_native_endpoints
    {P : PhysicalAffinePacking u δ N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N) (top : Bool)
    (hPlane : (oldActual.shapes.shape inner).edge = none)
    (hEdge : (p (Q.root inner)).2 = if top then 1 else 0)
    {δw : ℝ} {Z : Finset R2} {v w : R2 → X}
    (hWin : NativeSelectedBubbleWindows u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) δw univ Z v)
    (hpZ : p (Q.root inner) ∈ Z)
    (hFilled : NativePunctureRemovalOutcome (D' (Q.root inner)) (fun _ ↦ L₀) (fun _ ↦ L₁) univ Z v w) :
    ∃ (τ : ℕ → ℕ) (d ρ : ℕ → ℝ), StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧
      (∀ n,0 < d n) ∧ (∀ n,0 < ρ n) ∧ Tendsto d atTop (𝓝 0) ∧ Tendsto ρ atTop (𝓝 0) ∧
      let s := (a (level (Q.root inner)) ∘ R.select) ∘ τ
      let c (n : ℕ) := P.center inner (τ n)-(s n:ℂ)
      let b (n : ℕ) := compactSignedNeckCenter top (p (Q.root inner)) (c n)
      let ε := actualPackedBoundaryWidth (P.scale inner) ∘ τ
      (∀ n,0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧ RadialBelow ε (fun n ↦ d n/4) ∧ RadialBelow d ρ ∧
      (∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n)) ∧
      (∀ᶠ n in atTop, ball (c n) (d n/4) ⊆ OpenC) ∧
      Tendsto b atTop (𝓝 0) ∧ (∀ n,(b n).im = 0) ∧
      w (p (Q.root inner)) ∈ (if top then L₁ else L₀) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ τ) s n
        (boundarySourceAffine top (p (Q.root inner)) (b n+((ρ n*t:ℝ):ℂ))))
        atTop (𝓝 (w (p (Q.root inner))))) ∧
      (∃ (child : ℝ → X) (R₀ : ℝ),
        Tendsto child atTop (𝓝 ((Q.terminal inner).payload.attachmentValue)) ∧
        ∀ t ≥ R₀, Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ τ) s n
          (L (c n+((ε n*t:ℝ):ℂ)))) atTop (𝓝 (child t))) := by
  let root := Q.root inner
  let p₀ := p root
  let s := a (level root) ∘ R.select
  let sh := oldActual.shapes.shape inner
  have hDom : P.domain inner = univ := by
    have hSh : sh.edge = none := hPlane
    simpa only [hSh,compactRootDomain] using sh.domain_eq
  obtain ⟨ν,k,hν,_,hk,hSign⟩ :=
    exists_common_native_plane_scale_orientation P.strict P.scale P.scale_nonzero
  obtain ⟨ξ,d,ρ,hξ,_,hd,hρ,hd₀,hρ₀,hD,hInner,hOuter,hB,hBR,_,hOut⟩ :=
    (hWin.refine hν).exists_actual_boundary_root_sphere_cut hFilled hpZ top hEdge
      ((oldActual.shapes.anchors.anchor inner).refine hν) (sh.refine hν) hPlane
      (hν.tendsto_atTop.eventually (P.scale_nonzero inner))
  let τ := ν ∘ ξ
  have hτ : StrictMono τ := hν.comp hξ
  have hT := hτ.tendsto_atTop
  let ε := actualPackedBoundaryWidth (P.scale inner) ∘ τ
  let c (n : ℕ) := P.center inner (τ n)-(s (τ n):ℂ)
  have hE (n : ℕ) : 0 < ε n := by
    by_cases hn : P.scale inner (τ n) = 0
    · simp [ε,actualPackedBoundaryWidth,hn]
    · simpa only [ε,Function.comp_apply,actualPackedBoundaryWidth,ite_eq_right hn] using abs_pos.2 hn
  have hEeq : ε =ᶠ[atTop] fun n ↦ |P.scale inner (τ n)| :=
    (hT.eventually (P.scale_nonzero inner)).mono fun n hn ↦ by
      simp only [ε,Function.comp_apply,actualPackedBoundaryWidth,ite_eq_right hn]
  have hE₀ : Tendsto ε atTop (𝓝 0) := by
    have hh := ((oldActual.shapes.anchors.anchor inner).2.comp hT).abs
    rw [abs_zero] at hh
    exact hh.congr' hEeq.symm
  have hEbelow : RadialBelow ε (fun n ↦ d n/4) := by
    have hh : Tendsto (fun n ↦ (|P.scale inner (τ n)|/d n)*4) atTop (𝓝 0) := by
      simpa only [τ,Function.comp_apply,zero_mul] using hInner.mul_const (4 : ℝ)
    apply hh.congr'
    filter_upwards [hEeq] with n hn
    rw [show ε n = |P.scale inner (τ n)| from hn,div_div_eq_mul_div]
    ring
  have hD' : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n) := by
    filter_upwards [hD] with n hn
    cases top <;> simpa [c,τ,cylindricalSphereClearance] using hn
  have hClear : ∀ᶠ n in atTop, ball (c n) (d n/4) ⊆ OpenC :=
    compact_boundary_root_mixed_inner_ball_open top hd hd₀ hD'
  have hTrace : w p₀ ∈ (if top then L₁ else L₀) := by
    cases top
    · have h' : (p₀.1,(0 : ℝ)) = p₀ := Prod.ext rfl hEdge.symm
      exact h' ▸ hFilled.lower_trace p₀.1
    · have h' : (p₀.1,(1 : ℝ)) = p₀ := Prod.ext rfl hEdge.symm
      exact h' ▸ hFilled.upper_trace p₀.1
  obtain ⟨hInf,R₀,hIn⟩ := packed_interior_child_abs_ray_of_actual_domain (Q.terminal inner) hDom
    ((oldActual.maps inner).refine hτ) (hT.eventually (P.scale_nonzero inner))
    (s ∘ τ) (hk inner) (hξ.tendsto_atTop.eventually (hSign inner))
  exact ⟨τ,d,ρ,hτ,P.strict.comp hτ,hd,hρ,hd₀,hρ₀,hE,hE₀,hEbelow,hOuter,hD',hClear,hB,hBR,
    hTrace,hOut,⟨_,R₀,hInf,hIn⟩⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_native_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_native_endpoints
