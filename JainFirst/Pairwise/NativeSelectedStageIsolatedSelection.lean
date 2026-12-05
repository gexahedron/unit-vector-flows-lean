module

public import JainFirst.Pairwise.NativeSelectedStageIsolatedIndex
public import JainFirst.Unconditional.StageRegularity.Main.Action

/-!
# Selecting an actual member with bounded whole isolated fibres

The proved regular-member construction supplies the regularity used by
the native isolated-orbit index and energy theorems. The member is chosen
after the original common positive weight and in the original class, with
the same axes, local packet and parameters. Its data agree with the
supplied member off the height stages.

One nonnegative bound applies to the complete original isolated carriers
at every nonempty stage and every full ordered chord pair. No regularity,
index restriction or energy cutoff is assumed of those carriers. The
theorem does not claim their compactness, finiteness or any base-stage
isolation statement.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedStageQuotient

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Floer.SplitProduct
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => D → UnitSphere

local instance selectedStageIsolatedSelectionExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance selectedStageIsolatedSelectionManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- Choose an actual regular member at the unchanged preselected weight,
local packet and parameters. Its entire original isolated native carriers
have one bound uniform over nonempty stages and full ordered end chords.
The original data off the height stages are preserved. -/
theorem exists_selectedStageFamily_isolated_energy_bound
    {axes : D → Vec3} (hAxes : GenericHeightAxes G φ axes)
    {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
    (aL : JainFirst.Analysis.HilbertParameters) (δ : ℝ)
    (hWeight : ∀ P : OrdinaryStageFamily G φ axes F aL, StageWeight G φ P δ)
    (P₀ : OrdinaryStageFamily G φ axes F aL) :
    ∃ P : OrdinaryStageFamily G φ axes F aL,
      (∀ stage : Finset E, ¬ HeightStage G stage → P.data stage = P₀.data stage) ∧
      (∀ hw : StageWeight G φ P δ, RetainedRegular G φ P hw) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ (stage : Finset E), stage ≠ ∅ →
        ∀ (i o : mixedStageChord G (P.data stage) stage) (q : IsolatedStrip i o),
          q.val.energy ≤ B := by
  obtain ⟨P, hP, hRegular⟩ := mixedRegularity G φ axes hAxes F aL δ hWeight P₀
  exact ⟨P, hP, hRegular,
    retainedRegular_selectedStage_isolated_quotient_uniform_energy_bound G φ P
      (hWeight P) (hRegular (hWeight P))⟩

end JainFirst.Pairwise.NativeSelectedStageQuotient
