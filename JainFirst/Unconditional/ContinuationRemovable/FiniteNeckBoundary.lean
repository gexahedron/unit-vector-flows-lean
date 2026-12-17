module

public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingCylindrical
public import JainFirst.Unconditional.ContinuationRemovable.FiniteNeckTame

/-! The original finite-neck homotopy uses its literal round-trip clock.
The native removable-graph engine applies without changing either boundary
track, either orientation, or the finite-neck continuation datum. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalSelectedComparison
  ContinuationCentralSmallEnergy JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeRelativeContinuationMoving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool) (T : ℝ)
  {F : Type} [Fintype F]
  {B₀ H₀ N₀ B₁ H₁ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))

/-- Both actual finite-neck boundary punctures admit smooth physical fillings. -/
theorem finiteNeck_continuation_boundary_removable
    (hf : SmoothTwoForm.IsNondegenerate form) (D : ContinuationData form)
    {P : Set ((UnitSphere × UnitSphere) × (F → UnitSphere))}
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hj₀ : hf.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hf.IsLagrangianEmbedding I₁ j₁) (hCJ₀ : IsClosed (range j₀)) (hCJ₁ : IsClosed (range j₁))
    (hLower : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile P)
    {K : Set M} (hK : IsCompact K) (upper : Bool) {p : R2} (hp : p.2 = if upper then 1 else 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {v : R2 → M}
    (hv : ContMDiffOn Ib I ∞ v ((Floer.closedStrip ∩ ball p ρ) \ {p}))
    (hEq : ∀ z ∈ openStrip ∩ ball p ρ, LocalContinuationEquation D v z)
    (hEn : IntegrableOn (localContinuationDensity D v) (Floer.closedStrip ∩ ball p ρ))
    (hvK : MapsTo v ((Floer.closedStrip ∩ ball p ρ) \ {p}) K)
    (hTrace : ∀ z ∈ ball p ρ \ {p}, z.2 = p.2 →
      v z ∈ if upper then range j₁ else
        cobordismFixedBoundaryLower (profile W forward T (stripParameter z.1)) P) :
    ∃ x ∈ (if upper then range j₁ else
      cobordismFixedBoundaryLower (profile W forward T (stripParameter p.1)) P),
      x ∈ K ∧ ∃ r ∈ Ioo 0 ρ, ContMDiffOn Ib I ∞ (Function.update v p x) (Floer.closedStrip ∩ ball p r) := by
  cases upper
  · have hp0 : p.2 = 0 := hp
    have hTr : ∀ z ∈ ball p ρ \ {p}, z.2 = p.2 →
        ((finiteNeckGraphGauge W forward T).symm (z,v z)).2 ∈ range j₀ := by
      intro z hz hzp
      rw [hLower]
      apply (finiteNeckGraphGauge_lower_membership W forward T P (hzp.trans hp0) _).1
      have hh := congrArg Prod.snd ((finiteNeckGraphGauge (F := F) W forward T).apply_symm_apply (z,v z))
      change (finiteNeckGraphGauge W forward T (z,((finiteNeckGraphGauge W forward T).symm (z,v z)).2)).2 =
        v z at hh
      rw [hh]
      exact hTrace z hz hzp
    obtain ⟨x,hx,hxK,r,hr,hs⟩ := cylindrical_gauged_boundary_realization
      (finiteNeckGraphGauge W forward T) hf D (finiteNeckGraphGauge_first W forward T)
      (finiteNeckGraphACS_horizontal W forward T hf D) (finiteNeckGraphACS_vertical_tame W forward T hf D)
      hj₀ hCJ₀ hK false hp hρ hρ1 hv hEq hEn hvK hTr
    refine ⟨(finiteNeckGraphGauge W forward T (p,x)).2,?_,hxK,r,hr,hs⟩
    exact (finiteNeckGraphGauge_lower_membership W forward T P hp0 x).2 (hLower ▸ hx)
  · have hp1 : p.2 = 1 := hp
    have hTr : ∀ z ∈ ball p ρ \ {p}, z.2 = p.2 →
        ((finiteNeckGraphGauge W forward T).symm (z,v z)).2 ∈ range j₁ := by
      intro z hz hzp
      have hh := congrArg Prod.snd ((finiteNeckGraphGauge (F := F) W forward T).apply_symm_apply (z,v z))
      change (finiteNeckGraphGauge W forward T (z,((finiteNeckGraphGauge W forward T).symm (z,v z)).2)).2 =
        v z at hh
      rw [finiteNeckGraphGauge_upper_value W forward T (hzp.trans hp1)] at hh
      rw [hh]
      exact hTrace z hz hzp
    obtain ⟨x,hx,hxK,r,hr,hs⟩ := cylindrical_gauged_boundary_realization
      (finiteNeckGraphGauge W forward T) hf D (finiteNeckGraphGauge_first W forward T)
      (finiteNeckGraphACS_horizontal W forward T hf D) (finiteNeckGraphACS_vertical_tame W forward T hf D)
      hj₁ hCJ₁ hK true hp hρ hρ1 hv hEq hEn hvK hTr
    rw [finiteNeckGraphGauge_upper_value W forward T hp1] at hs hxK
    exact ⟨x,hx,hxK,r,hr,hs⟩

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.finiteNeck_continuation_boundary_removable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.finiteNeck_continuation_boundary_removable
