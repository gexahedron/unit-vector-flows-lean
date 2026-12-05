module

public import JainFirst.Unconditional.CylindricalEndData.Boundary.FalseSeed
public import JainFirst.Unconditional.CylindricalEndData.Main

/-!
# The manuscript's fixed boundary structures for the cylinder ends: closing theorems (agent `fbs`)

* Item 1 (`Diffeomorph.lean`): `endMapInverseSmooth`, `endMapDiffeomorph`; the bundled actual map
  `nativeTraceEdgeEndDiffeomorph`.
* Item 2 (`Structures.lean`): `boundaryCompatible`; the concrete family `manuscriptUpper hR edge` with
  `manuscriptUpper_compatible` (the binder `hUpper`) and `manuscriptRef_compatible` (the binder `hRef`, `Jref = J₀`).
* Item 3 (`FalseSeed.lean`): `falseSeedRound`, `falseBaseCoefficientZero`, `falseEndGenericAxes`.
* Item 4 (here): `manuscriptEndPerturbations`, `manuscriptSmallCollarEndFamilies` (the statements of
  `Interfaces.lean`), their concrete forms `endPerturbations_manuscript` and
  `exists_manuscriptHeight_smallCollar_endFamilies` at `Jref = J₀`, `upper = manuscriptUpper hR edge`, and the
  conjunction `boundaryStructures` of all eight statements.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndData.Boundary

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

section General

variable (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R)
  [Fact (R < 1 / 8)]

/-- The consumer fit for the upper family `boundaryUpper Φ` of an image diffeomorphism (with any compatibility
witness): the instance of `exists_height_smallCollar_endFamilies` with the three false-index conclusions. -/
theorem exists_height_smallCollar_endFamilies_boundaryUpper (Φ : Mₛ ≃ₘ⟮Iₛ, Iₛ⟯ Mₛ)
    (hUpper : ∀ i, (σ).Compatible (boundaryUpper Φ i)) :
    ∃ a : Dart E → Vec3,
      (∀ i : Finset E × Bool,
        NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
          (originalHeightData hJ₀ (boundaryUpper Φ) hUpper a i)
          (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)) ∧
      (∀ i : Finset E × Bool,
        Finite (EndChord G edge hR (originalHeightData hJ₀ (boundaryUpper Φ) hUpper a i) i)) ∧
      GenericHeightAxes G φ a ∧
      (∀ s : Finset E, originalHeightData hJ₀ (boundaryUpper Φ) hUpper a (s, false) =
        mixedStageRoundData a) ∧
      ∀ N : Set Mₛ,
        N ∈ 𝓝ˢ {x | ∃ (i : Finset E × Bool)
          (g : EndChord G edge hR (originalHeightData hJ₀ (boundaryUpper Φ) hUpper a i) i),
            g.val chordStart = x} →
        ∃ U ⊆ N, EndCollar G edge hJ₀ (boundaryUpper Φ) hUpper hR a U ∧
          ∃ Q : EndFamily hJ₀ (boundaryUpper Φ) hUpper a U,
            EndMembers G φ edge hJ₀ (boundaryUpper Φ) hUpper hR a U Q ∧
            ∀ (s : Finset E) (q : ℝ × Mₛ), Q.baseCoefficient (s, false) q = 0 := by
  obtain ⟨a, hEnd, hFinite, h⟩ :=
    exists_height_smallCollar_endFamilies G φ edge hJ₀ (boundaryUpper Φ) hUpper hR
  refine ⟨a, hEnd, hFinite,
    falseEndGenericAxes V E G φ edge hR (Fact.out (p := R < 1 / 8)) hJ₀ (boundaryUpper Φ) hUpper a
      (fun s ↦ hEnd (s, false)),
    fun s ↦ falseSeedRound E Φ hUpper a s, fun N hN ↦ ?_⟩
  obtain ⟨U, hUN, hU, Q, hQ⟩ := h N hN
  exact ⟨U, hUN, hU, Q, hQ, fun s q ↦ falseBaseCoefficientZero E Φ hUpper a U Q s q⟩

end General

variable (V E) in
/-- **Item 4: the action `end-perturbations` at the manuscript's structures** (statement of `Interfaces.lean`). -/
theorem manuscriptEndPerturbations : ManuscriptEndPerturbations V E := by
  intro G φ edge R hR _ Φ _ hUpper
  exact endPerturbations G φ edge hJ₀ (boundaryUpper Φ) hUpper hR

variable (V E) in
/-- **Item 4: the consumer fit at the manuscript's structures** (statement of `Interfaces.lean`). -/
theorem manuscriptSmallCollarEndFamilies : ManuscriptSmallCollarEndFamilies V E := by
  intro G φ edge R hR _ Φ _ hUpper
  exact exists_height_smallCollar_endFamilies_boundaryUpper G φ edge hR Φ hUpper

variable (V E) in
/-- **All statements of `Interfaces.lean`.** -/
theorem boundaryStructures :
    EndMapInverseSmooth E ∧ EndMapDiffeomorph E ∧ BoundaryCompatible E ∧ FalseSeedRound E ∧
      FalseBaseCoefficientZero E ∧ FalseEndGenericAxes V E ∧ ManuscriptEndPerturbations V E ∧
      ManuscriptSmallCollarEndFamilies V E :=
  ⟨endMapInverseSmooth E, endMapDiffeomorph E, boundaryCompatible E, falseSeedRound E,
    falseBaseCoefficientZero E, falseEndGenericAxes V E, manuscriptEndPerturbations V E,
    manuscriptSmallCollarEndFamilies V E⟩

/-! ## The concrete closing theorems at `Jref = J₀`, `upper = manuscriptUpper hR edge` -/

section Concrete

variable (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R)
  [Fact (R < 1 / 8)]

local notation "P" => originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)

/-- **The action `cylindrical-test-curves--end-perturbations` at the manuscript's structures.** -/
theorem endPerturbations_manuscript :
    EndPerturbations G φ edge hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR :=
  endPerturbations G φ edge hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR

/-- **Consumer fit at the manuscript's structures.** One selected common height `a` (the proved simultaneous
selector `exists_nativeCylindricalEnds_aligned_references`) with the retained end nondegeneracy and finite chord
carriers; at that height `GenericHeightAxes G φ a`, and the seed of every false index is `mixedStageRoundData a`;
every neighbourhood of the chord starts contains a collar carrying an end family with `EndMembers` whose base
coefficient vanishes at every false index. -/
theorem exists_manuscriptHeight_smallCollar_endFamilies :
    ∃ a : Dart E → Vec3,
      (∀ i : Finset E × Bool,
        NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
          (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i)) ∧
      (∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i)) ∧
      GenericHeightAxes G φ a ∧
      (∀ s : Finset E, P a (s, false) = mixedStageRoundData a) ∧
      ∀ N : Set Mₛ,
        N ∈ 𝓝ˢ {x | ∃ (i : Finset E × Bool) (g : EndChord G edge hR (P a i) i), g.val chordStart = x} →
        ∃ U ⊆ N, EndCollar G edge hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U ∧
          ∃ Q : EndFamily hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U,
            EndMembers G φ edge hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q ∧
            ∀ (s : Finset E) (q : ℝ × Mₛ), Q.baseCoefficient (s, false) q = 0 :=
  exists_height_smallCollar_endFamilies_boundaryUpper G φ edge hR
    (nativeTraceEdgeEndDiffeomorph hR (Fact.out (p := R < 1 / 8)) edge)
    (manuscriptUpper_compatible hR edge)

end Concrete

end JainFirst.Unconditional.CylindricalEndData.Boundary
