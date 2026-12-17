module

public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingCylindrical
public import JainFirst.Unconditional.ContinuationRemovable.CompactLimitInputWindow
public import JainFirst.Unconditional.ContinuationRemovable.RemovalOutcome

/-! Localize a boundary puncture of the unchanged selected real map, then
use the actual moving cylindrical boundary theorem. The finite concentration
set only limits the source radius; no point or limit value is reselected. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 500000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

section Localize

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}

/-- Local actual boundary removal on any isolated relative ball gives a
certified germ at one of the original boundary punctures. The tracks may
vary along the physical edge; their values are only ever taken at their
original, same real coordinate. -/
theorem native_boundary_germ_of_local
    {lo hi : ℝ → Set M} {K : Set M} {Z : Finset R2} {v : R2 → M}
    (hInput : NativePunctureRemovalInput D lo hi K Z v)
    (upper : Bool) {p : R2} (hp : p.2 = if upper then 1 else 0)
    (hLocal : ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      ContMDiffOn IR I ∞ v ((closedStrip ∩ ball p r) \ {p}) →
      (∀ q ∈ openStrip ∩ ball p r, LocalContinuationEquation D v q) →
      IntegrableOn (localContinuationDensity D v) (closedStrip ∩ ball p r) →
      MapsTo v ((closedStrip ∩ ball p r) \ {p}) K →
      (∀ q ∈ ball p r \ {p}, q.2 = p.2 → v q ∈ if upper then hi q.1 else lo q.1) →
      ∃ x ∈ (if upper then hi p.1 else lo p.1), x ∈ K ∧
        ∃ s ∈ Ioo 0 r, ContMDiffOn IR I ∞ (Function.update v p x) (closedStrip ∩ ball p s)) :
    NativePunctureRemovalGerm D lo hi K v p := by
  classical
  obtain ⟨r,hr,hr1,hIso⟩ := native_puncture_isolating_ball Z p
  have hNo (q : R2) (hb : q ∈ ball p r) (hne : q ∉ ({p} : Set R2)) :
      q ∉ (Z : Set R2) := fun hz ↦ hne (hIso ⟨hb,hz⟩)
  have hSub : (closedStrip ∩ ball p r) \ {p} ⊆ closedStrip \ (Z : Set R2) :=
    fun q hq ↦ ⟨hq.1.1,hNo q hq.1.2 hq.2⟩
  have hInterior (q : R2) (hq : q ∈ openStrip) : q ∉ ({p} : Set R2) := by
    intro he
    have he2 : q.2 = p.2 := congrArg Prod.snd (mem_singleton_iff.1 he)
    cases upper with
    | false =>
      change p.2 = 0 at hp
      exact hq.1.ne' (he2.trans hp)
    | true =>
      change p.2 = 1 at hp
      exact hq.2.ne (he2.trans hp)
  have hEq : ∀ q ∈ openStrip ∩ ball p r, LocalContinuationEquation D v q :=
    fun q hq ↦ hInput.equation_off q ⟨hq.1,hNo q hq.2 (hInterior q hq.1)⟩
  have hTr : ∀ q ∈ ball p r \ {p}, q.2 = p.2 → v q ∈ if upper then hi q.1 else lo q.1 := by
    intro q hq hqp
    have hZq := hNo q hq.1 hq.2
    cases upper with
    | false =>
      change p.2 = 0 at hp
      have hq0 : q = (q.1,0) := Prod.ext rfl (hqp.trans hp)
      exact hq0.symm ▸ hInput.lower_trace_off q.1 (hq0 ▸ hZq)
    | true =>
      change p.2 = 1 at hp
      have hq1 : q = (q.1,1) := Prod.ext rfl (hqp.trans hp)
      exact hq1.symm ▸ hInput.upper_trace_off q.1 (hq1 ▸ hZq)
  obtain ⟨x,hx,hxK,s,hs,hSmooth⟩ :=
    hLocal hr hr1 (hInput.smooth_off.mono hSub) hEq
      (hInput.finite_energy.mono_set inter_subset_left) (fun q hq ↦ hInput.confined_off (hSub hq)) hTr
  have hAt : Function.update v p x p ∈ if upper then hi p.1 else lo p.1 := by
    simpa only [Function.update_self] using hx
  refine ⟨ball p s,Function.update v p x,isOpen_ball,mem_ball_self hs.1,hSmooth,?_,?_,?_,?_,?_⟩
  · intro q hq
    exact Function.update_of_ne (fun hh ↦ hq.2 (mem_singleton_iff.2 hh)) _ _
  · intro h
    exact (hInterior p h (mem_singleton p)).elim
  · intro h
    cases upper with
    | false => exact hAt
    | true =>
      change p.2 = 1 at hp
      exact (zero_ne_one (h.symm.trans hp)).elim
  · intro h
    cases upper with
    | false =>
      change p.2 = 0 at hp
      exact (zero_ne_one (hp.symm.trans h)).elim
    | true => exact hAt
  · simpa only [Function.update_self] using hxK

end Localize

open Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalSelectedComparison

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {F : Type} [Fintype F]
  {B₀ H₀ N₀ B₁ H₁ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))

/-- Whole-strip input for the actual original moving comparison, in either
direction, gives the genuine local germ at either physical boundary line. -/
theorem moving_cylindrical_native_boundary_germ
    (hf : SmoothTwoForm.IsNondegenerate form) (D : ContinuationData form)
    {P : Set ((UnitSphere × UnitSphere) × (F → UnitSphere))}
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hj₀ : hf.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hf.IsLagrangianEmbedding I₁ j₁) (hCJ₀ : IsClosed (range j₀)) (hCJ₁ : IsClosed (range j₁))
    (hLower : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile P)
    {K : Set M} {Z : Finset R2} {v : R2 → M}
    (hInput : NativePunctureRemovalInput D
      (fun s ↦ cobordismFixedBoundaryLower (movingProfile W forward (stripParameter s)) P)
      (fun _ ↦ range j₁) K Z v)
    (upper : Bool) {p : R2} (hp : p.2 = if upper then 1 else 0) :
    NativePunctureRemovalGerm D
      (fun s ↦ cobordismFixedBoundaryLower (movingProfile W forward (stripParameter s)) P)
      (fun _ ↦ range j₁) K v p := by
  apply native_boundary_germ_of_local hInput upper hp
  intro r hr hr1 hv hEq hEn hvK hTr
  exact moving_cylindrical_continuation_boundary_removable W forward hf D hj₀ hj₁ hCJ₀ hCJ₁ hLower
    hInput.target_compact upper hp hr hr1 hv hEq hEn hvK hTr

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.native_boundary_germ_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.native_boundary_germ_of_local

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.moving_cylindrical_native_boundary_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.moving_cylindrical_native_boundary_germ
