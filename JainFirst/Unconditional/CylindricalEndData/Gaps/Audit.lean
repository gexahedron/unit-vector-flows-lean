module

public import JainFirst.Unconditional.CylindricalEndData.Gaps.Main
public import JainFirst.Unconditional.CylindricalEndData.Boundary.Main
public import JainFirst.Unconditional.CylindricalEndData.Escape.Main

/-!
# Audit of `cylindrical-test-curves--member-end-gaps` (agent `meg`)

* Enforced three-axiom guards for every public theorem of `Gaps/Main.lean`.
* Each interface statement of `Gaps/Interfaces.lean` is proved with no further hypothesis.
* **Content at the manuscript's structures** (`Jref = J₀`, `upper = manuscriptUpper hR edge`,
  `CylindricalEndData/Boundary`): at **every** height with the compact end hypotheses (the retained one; no height
  selector), the escape neighbourhood `N` (`escapeNeighbourhood`), a collar `U ⊆ N` (`smallCollars`) with the escape
  and visit property, an end family `Q` over `U` with `EndMembers` (`endPerturbations`), and one weight `δ₀ > 0` with
  seed gaps in the shape of `common-spectral-weight`, realized by every member `Q(p)` at every index and chord.
* **Non-vacuity** (the only place where a height selector is invoked, once): the same chain at the height of
  `exists_nativeCylindricalEnds_aligned_references` at the manuscript's structures.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndData.Gaps.AuditCheck

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary JainFirst.Unconditional.CylindricalEndData.Escape
  JainFirst.Unconditional.CylindricalEndData.Gaps

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-! ## The interface statements, with no further hypothesis -/

example (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) Mₛ}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) Mₛ)
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)) {R : ℝ} (hR : 0 < R)
    [Fact (R < 1 / 8)] :
    MemberGapTransfer G φ edge hRef upper hUpper hR :=
  memberGapTransfer G φ edge hRef upper hUpper hR

example (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) Mₛ}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) Mₛ)
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)) {R : ℝ} (hR : 0 < R)
    [Fact (R < 1 / 8)] :
    MemberEndGaps G φ edge hRef upper hUpper hR :=
  memberEndGaps G φ edge hRef upper hUpper hR

/-! ## Content at the manuscript's structures, every height with the end hypotheses, collar inside the escape
neighbourhood -/

example (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R)
    [Fact (R < 1 / 8)] (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR
      (originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a i) i)) :
    ∃ N ∈ 𝓝ˢ (endChordStarts G edge hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a),
      ∃ U ⊆ N, EndCollar G edge hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U ∧
        CollarEscapes G edge hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U ∧
        ∃ Q : EndFamily hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U,
          EndMembers G φ edge hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q ∧
          ∃ δ₀ > (0 : ℝ), ∃ gap : ∀ i : Finset E × Bool,
              nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge
                (originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a i)
                i → ℝ,
            (∀ i g, JainFirst.NativeInterface.AdmissibleWeight δ₀ (gap i g) ∧
              EndSpectralRealization
                (originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a i)
                (graphBranes G φ Floer.V2.Label.vertex)
                (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
                (chordFlow
                  (originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a i) 0)
                g (gap i g)) ∧
            ∀ (p : HilbertParameters) (i : Finset E × Bool)
              (g : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge (Q.data p i) i),
              JainFirst.NativeInterface.AdmissibleWeight δ₀
                  (gap i (chordEquivOfHamiltonian (Q.sameHamiltonian p i) _ _ g)) ∧
                EndSpectralRealization (Q.data p i) (graphBranes G φ Floer.V2.Label.vertex)
                  (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
                  (chordFlow (Q.data p i) 0) g
                  (gap i (chordEquivOfHamiltonian (Q.sameHamiltonian p i) _ _ g)) := by
  obtain ⟨N, hN, hEsc⟩ := escapeNeighbourhood G φ edge hJ₀ (manuscriptUpper hR edge)
    (manuscriptUpper_compatible hR edge) hR a hEnd hFinite
  obtain ⟨U, hUN, hU⟩ := smallCollars G edge hJ₀ (manuscriptUpper hR edge)
    (manuscriptUpper_compatible hR edge) hR a hFinite N hN
  obtain ⟨Q, hQ⟩ := endPerturbations G φ edge hJ₀ (manuscriptUpper hR edge)
    (manuscriptUpper_compatible hR edge) hR a hEnd hFinite U hU
  exact ⟨N, hN, U, hUN, hU, hEsc U hUN hU, Q, hQ,
    memberEndGaps G φ edge hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
      a hEnd hFinite U hU Q hQ⟩

/-! ## Non-vacuity: one invocation of the height selector at the manuscript's structures -/

example (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R)
    [Fact (R < 1 / 8)] :
    ∃ a : Dart E → Vec3, ∃ U : Set Mₛ,
      EndCollar G edge hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U ∧
      CollarEscapes G edge hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U ∧
      ∃ Q : EndFamily hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U,
        EndMembers G φ edge hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q ∧
        ∃ δ₀ > (0 : ℝ), ∀ p : HilbertParameters, ∃ gap : ∀ i : Finset E × Bool,
            nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge (Q.data p i) i → ℝ,
          ∀ i g, JainFirst.NativeInterface.AdmissibleWeight δ₀ (gap i g) ∧
            EndSpectralRealization (Q.data p i) (graphBranes G φ Floer.V2.Label.vertex)
              (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
              (chordFlow (Q.data p i) 0) g (gap i g) := by
  obtain ⟨a, hEnd, hFinite, -⟩ :=
    exists_nativeCylindricalEnds_aligned_references G φ hJ₀ (manuscriptUpper hR edge)
      (manuscriptUpper_compatible hR edge) hR (Fact.out (p := R < 1 / 8)) edge
  obtain ⟨N, hN, hEsc⟩ := escapeNeighbourhood G φ edge hJ₀ (manuscriptUpper hR edge)
    (manuscriptUpper_compatible hR edge) hR a hEnd hFinite
  obtain ⟨U, hUN, hU⟩ := smallCollars G edge hJ₀ (manuscriptUpper hR edge)
    (manuscriptUpper_compatible hR edge) hR a hFinite N hN
  obtain ⟨Q, hQ⟩ := endPerturbations G φ edge hJ₀ (manuscriptUpper hR edge)
    (manuscriptUpper_compatible hR edge) hR a hEnd hFinite U hU
  exact ⟨a, U, hU, hEsc U hUN hU, Q, hQ,
    memberEndGaps_uniform G φ edge hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
      a hEnd hFinite U hU Q hQ⟩

end JainFirst.Unconditional.CylindricalEndData.Gaps.AuditCheck

/-! ## Enforced axiom guards -/

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Gaps.endSpectralRealization_of_hamiltonian_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Gaps.endSpectralRealization_of_hamiltonian_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Gaps.member_tangentEndomorphism_eq_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Gaps.member_tangentEndomorphism_eq_seed

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Gaps.memberGapTransfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Gaps.memberGapTransfer

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Gaps.memberEndGaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Gaps.memberEndGaps

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Gaps.memberEndGaps_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Gaps.memberEndGaps_uniform
