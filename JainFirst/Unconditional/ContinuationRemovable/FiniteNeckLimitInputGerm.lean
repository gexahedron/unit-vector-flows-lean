module

public import JainFirst.Unconditional.ContinuationRemovable.FiniteNeckSelected
public import JainFirst.Unconditional.ContinuationRemovable.InteriorGerm
public import JainFirst.Unconditional.ContinuationRemovable.MovingBoundaryGerms

/-! All finite-neck germs in the original round-trip geometry, at any
fixed retained equation and on its exact two physical tracks. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  NativeCylindricalGraph NativeCylindricalOriginalEnds NativeCylindricalReindex
  NativeCylindricalSelectedComparison CylindricalGraphBraneAttachment
  NativeRelativeContinuationMoving ContinuationCentralSmallEnergy
  GraphTrace JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "RD" => RemainingDart edge
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ,ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ,R2)
local notation "form" => (NativeCylindricalEdgeFirst.edgeForm RD)

include φ in
/-- The actual finite-neck graph embedding and moving-label gauge
give all genuine puncture germs for the fixed original equation. -/
theorem finiteNeck_native_puncture_removal_outcome
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere))
    (hUpper : ∀ j, (sphereProductForm (Dart E)).Compatible (upper j))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
    (s : Finset E) (a : Dart E → Vec3) (D : ContinuationData form)
    (forward : Bool) (T : ℝ)
    {Z : Finset R2} {v : R2 → M} {K₀ : Set M} :
    let L₀ := fun x ↦ lowerTrack G edge hRef upper hUpper W a forward T (stripParameter x)
    let L₁ := fun (_ : ℝ) ↦ (upperBrane edge hR s).support
    NativePunctureRemovalInput D L₀ L₁ K₀ Z v →
    ∃ w : R2 → M, NativePunctureRemovalOutcome D L₀ L₁ K₀ Z v w := by
  intro L₀ L₁ hInput
  have hω : SmoothTwoForm.IsSymplectic form :=
    cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)
  have he := fixed_physical_graph_smoothEmbedding
    (cobordismFixedBoundary_fullAmbientInclusion RD).isSmoothEmbedding_toFun
  refine exists_native_puncture_removal_outcome hω.isNondegenerate hInput fun q ↦ ?_
  by_cases hOpen : q.1 ∈ openStrip
  · exact native_interior_puncture_germ hω he.isEmbedding he.isImmersion.contMDiff hInput hOpen
  have hIn := hInput.punctures_in_strip q.2
  change 0 ≤ q.1.2 ∧ q.1.2 ≤ 1 at hIn
  have hBoundary (top : Bool) (hSide : q.1.2 = if top then 1 else 0) :
      NativePunctureRemovalGerm D L₀ L₁ K₀ v q.1 := by
    apply native_boundary_germ_of_local hInput top hSide
    intro r hr hr1 hv hEq hEn hvK hTr
    exact selected_finiteNeck_continuation_boundary_removable G φ edge hRef upper hUpper hR W s a
      D forward T hInput.target_compact top hSide hr hr1 hv hEq hEn hvK hTr
  rcases hIn.1.lt_or_eq with hPos | hZero
  · rcases hIn.2.lt_or_eq with hLt | hOne
    · exact (hOpen ⟨hPos,hLt⟩).elim
    · exact hBoundary true hOne
  · exact hBoundary false hZero.symm


end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.finiteNeck_native_puncture_removal_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.finiteNeck_native_puncture_removal_outcome
