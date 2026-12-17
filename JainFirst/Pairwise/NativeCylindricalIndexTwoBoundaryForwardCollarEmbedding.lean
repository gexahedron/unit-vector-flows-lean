module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardQuotientRealChart
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardOpenInterval
public import JainFirst.Unconditional.Polygon.Close.StripClose

import all JainFirst.Floer.StripTopologyCore
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! The selected exact family is an open embedding into the same
original cylindrical translation quotient. The inverse parameter on
this open image is continuous at every finite neck. This is separate
from the broken parameter at infinity and reverse collar coverage. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 GraphTrace NativeInterface.V2
open JainFirst.Unconditional.CrossBlock
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeCylindricalRigid
open JainFirst.Unconditional.Gluing

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => (CobordismFixedBoundaryAmbient (D → UnitSphere))
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D))

local instance forwardCylindricalCollarEmbeddingExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)
  {input output : HamiltonianChord A L₀ L₁}



/-- For the actual original native strips, equality of translation
quotient points is precisely the finite-position translation relation
tested by the retained physical phase injection. Local real charts
at the same full-index-two native solutions force this continuous
one-parameter map to have open image and continuous inverse. -/
theorem selected_indexTwo_actualForwardCollarOpenEmbedding
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hηr : η ≤ r)
    (hLag₀ : (SmoothTwoForm.IsSymplectic.prod
      GraphTrace.cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic D)).isNondegenerate.IsLagrangianEmbedding I₀ (j₀ : N₀ → Xₘ D))
    (hLag₁ : (SmoothTwoForm.IsSymplectic.prod
      GraphTrace.cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic D)).isNondegenerate.IsLagrangianEmbedding I₁ (j₁ : N₁ → Xₘ D))
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    (L : ℝ) (g : Ioi L → Strip A input output)
    (hg : Continuous (fun ℓ ↦ (g ℓ).map))
    (hNS : ∀ ℓ, (g ℓ).Nonstationary)
    (hTwo : ∀ ℓ, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (g ℓ) = 2)
    (hPhases : ∀ ℓ R : Ioi L, ∀ a : ℝ,
      (∀ s t, (g ℓ).map (stripParameter s,t) = (g R).map (stripParameter (s+a),t)) →
      (ℓ : ℝ) = (R : ℝ) ∧ a = 0) :
    let q (ℓ : Ioi L) := stripPoint A input output ⟨g ℓ,hNS ℓ⟩
    IsOpenEmbedding q ∧ ∃ e : Ioi L ≃ₜ range q, ∀ ℓ, (e ℓ).val = q ℓ := by
  intro q
  let G (ℓ : Ioi L) : {v : Strip A input output // v.Nonstationary} := ⟨g ℓ,hNS ℓ⟩
  have hG : Continuous G := by
    apply Continuous.subtype_mk
    apply continuous_induced_rng.2
    exact hg
  have hCont : Continuous q := continuous_quotient_mk'.comp hG
  have hInj : Injective q := by
    intro ℓ R h
    have hr : (stripTranslation input output).r (G ℓ) (G R) := Quotient.exact h
    obtain ⟨a,ha⟩ := hr
    exact Subtype.ext (hPhases ℓ R a ha).1
  have hReal (ℓ : Ioi L) :
      ∃ Ψ : OpenPartialHomeomorph (Floer.StripModuli input output) ℝ, q ℓ ∈ Ψ.source := by
    obtain ⟨Ψ,hΨ⟩ := selected_indexTwo_actualQuotientRealChart D j₀ j₁ hRange₀ hRange₁
      selection hZero hηr hLag₀ hLag₁ hReg (g ℓ) (hNS ℓ) (hTwo ℓ)
    exact ⟨Ψ.transHomeomorph (Homeomorph.funUnique (Fin 1) ℝ),by simpa using hΨ⟩
  have hq := isOpenEmbedding_cylindrical_realRay_of_localRealCharts isOpen_Ioi q hCont hInj hReal
  exact ⟨hq,hq.isEmbedding.toHomeomorph,fun _ ↦ rfl⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selected_indexTwo_actualForwardCollarOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selected_indexTwo_actualForwardCollarOpenEmbedding
