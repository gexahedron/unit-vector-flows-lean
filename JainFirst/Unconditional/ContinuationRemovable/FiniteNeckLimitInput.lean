module

public import JainFirst.Pairwise.NativeRelativeContinuationMovingSelected
public import JainFirst.Unconditional.ContinuationRemovable.FiniteNeckLimitInputGerm

/-! Native removal at the literal retained finite-neck member, not a
one-direction continuation or a translation of a nearby datum. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationRemovable

open JainFirst.Analysis JainFirst.Floer JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000


local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) {s : Finset E} {p b : HilbertParameters}

local notation "RD" => NativeCylindricalReindex.RemainingDart edge
local notation "Compact" => NativeCylindricalReindex.Compact edge
local notation "Icompact" => NativeCylindricalReindex.compactModel edge
local notation "Iedge" => NativeCylindricalAdmissible.Model RD
local notation "Medge" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Λ" => HilbertParameters

variable {forward : Bool}
  (Kfirst : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : Λ)

/-- Smooth filling of the finite genuine punctures at the same selected
parameters, preserving the exact equation, labels, confinement and energy. -/
theorem selected_finiteNeck_puncture_removal_outcome
    (T : ℝ) (c : Λ)
    {Z : Finset (ℝ × ℝ)} {v : (ℝ × ℝ) → Medge} {K : Set Medge}
    (hInput : NativePunctureRemovalInput (selectedData hQ W Kfirst Ksecond bfirst bsecond T c)
      (lowerTrack G edge hRef upper hUpper (NativeCylindricalAdmissible.bufferedWindow W) a forward T ∘ stripParameter)
      (fun _ ↦ (upperBrane edge hR s).support) K Z v) :
    ∃ w : (ℝ × ℝ) → Medge,
      NativePunctureRemovalOutcome (selectedData hQ W Kfirst Ksecond bfirst bsecond T c)
        (lowerTrack G edge hRef upper hUpper (NativeCylindricalAdmissible.bufferedWindow W) a forward T ∘ stripParameter)
        (fun _ ↦ (upperBrane edge hR s).support) K Z v w :=
  finiteNeck_native_puncture_removal_outcome G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a
    (selectedData hQ W Kfirst Ksecond bfirst bsecond T c) forward T hInput

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.selected_finiteNeck_puncture_removal_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.selected_finiteNeck_puncture_removal_outcome
