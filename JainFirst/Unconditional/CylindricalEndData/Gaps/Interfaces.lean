module

public import JainFirst.Unconditional.CylindricalEndData.FirstLemmas
public import JainFirst.Pairwise.NativeCylindricalRetainedSpectralWeight

/-!
# Statements for `cylindrical-test-curves--member-end-gaps` (agent `meg`)

Brief: `research/agents/cyl_end_data/BRIEF_GAPS.md`. Decision: consult 023
(`blueprint/evidence/cylindrical-retyping-decision.md`, new action b4 `member-end-gaps`: "the δ₀ and gaps of
`common-spectral-weight` are realized by `EndSpectralRealization` for every `Q(p)`, every index and every chord (same
chords; `Q(p)` = seed on the chord graphs)"). **Statements only; nothing here is proved and nothing is assumed.**

## The objects (unchanged)

* the seeds `P a i = originalHeightData hRef upper hUpper a i` (`NativeCylindricalOriginalEndSplitData.lean:205`);
* the end families `EndFamily hRef upper hUpper a U`, `EndMembers`, `EndCollar`, `EndChord`
  (`CylindricalEndData/Interfaces.lean:143–219`);
* the realization shape of the Formalized action `cylindrical-test-curves--common-spectral-weight`: the conclusion of
  `nativeTraceEnds_uniform_spectralWeight_of_retainedFamily_endpoints` (`NativeCylindricalRetainedSpectralWeight.lean:51`,
  conclusion `:59–63`) for the family `P a`, exactly as its consumer `exists_joint_count_spectral_weight`
  (`CylindricalGraphFredholmWeight.lean:86`, conclusion `:94–99`) takes it:
  `∃ δ > 0, ∃ gap : ∀ i, nativeTraceEndFamilyChord G hR _ edge (P a i) i → ℝ, ∀ i g,
    AdmissibleWeight δ (gap i g) ∧ EndSpectralRealization (P a i) B₀ (nativeTraceEndStageBrane hR _ edge i)
      (chordFlow (P a i) 0) g (gap i g)` (`EndSpectralRealization`: `NativeInterface/V2/Strips.lean:145–164`).

## Route (decided from the Lean): transfer, not re-application

The generic theorem at `:51` concludes an existential: its gaps are `choose`n from
`exists_endSpectralRealization_chordFlow` per datum. Applied to `i ↦ Q.data p i` it yields, for each `p`, *some* weight;
there is no term "the constant it produces" whose independence of `p` could be stated. Uniformity in `p` is therefore
obtained by **transfer along `chordEquivOfHamiltonian`** (route (b) of the brief): `EndSpectralRealization A … φ g gap`
depends on `A` only through `φ = chordFlow A 0` (Hamiltonian only, `chordFlow_eq_of_hamiltonian`), the chord path
`g.val` (same path, `chordEquivOfHamiltonian_val`) and the tangent endomorphisms of `A` on the chord graph
`{(t, g(t)) | t ∈ [0, 1]}`. On that graph every member equals the seed: the graph lies in the moving collar
(`chordFlow t 0 (g t) = g 0 ∈ interior U`, `EndCollar`), where `EndMembers` (`Interfaces.lean:209–211`) freezes the
member to the seed. No regularity is assumed and no height selector is invoked.

## The statements

* `MemberGapTransfer` (the core, stronger: for **every** weight and gaps realized by the seeds, not only for those of
  `common-spectral-weight`, and without the end hypotheses): for every height, collar and end family with
  `EndMembers`, any `δ₀` and seed gaps in the realization shape of `common-spectral-weight` are realized, in the same
  shape, by every member `Q(p)`, every end index and every chord of the member, the gap of a member chord being the
  seed gap of the same chord path.
* `MemberEndGaps` (**the action**, acceptance statement): for every height with the compact end hypotheses `hEnd`,
  `hFinite` (the binders of `EndPerturbations`), every collar `U` and every end family `Q` over `U` with `EndMembers`:
  one `δ₀ > 0` and gaps on the seed chords in exactly the conclusion shape of `common-spectral-weight` for the seeds,
  realized by every member `Q(p)` (every end index, every chord of the member) with the **same** `δ₀` for all `p`.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndData.Gaps

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Unconditional.CylindricalEndData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "P" => originalHeightData hRef upper hUpper
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex

/-- **Transfer (the core).** For every height `a`, every collar `U` and every end family `Q` over `U` with
`EndMembers`: every weight `δ₀` and gaps on the seed chords in the realization shape of `common-spectral-weight` for
the seeds `P a` are realized, in the same shape, by every member `Q(p)`, at every end index and every chord `g` of the
member, with the seed gap of the same chord path (`chordEquivOfHamiltonian`, the members keep the seed Hamiltonian). -/
def MemberGapTransfer : Prop :=
  ∀ (a : Dart E → Vec3) (U : Set Mₛ), EndCollar G edge hRef upper hUpper hR a U →
    ∀ Q : EndFamily hRef upper hUpper a U, EndMembers G φ edge hRef upper hUpper hR a U Q →
    ∀ (δ₀ : ℝ) (gap : ∀ i : Finset E × Bool,
        nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge (P a i) i → ℝ),
      (∀ i g, JainFirst.NativeInterface.AdmissibleWeight δ₀ (gap i g) ∧
        EndSpectralRealization (P a i) B₀ (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
          (chordFlow (P a i) 0) g (gap i g)) →
      ∀ (p : HilbertParameters) (i : Finset E × Bool)
        (g : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge (Q.data p i) i),
        JainFirst.NativeInterface.AdmissibleWeight δ₀
            (gap i (chordEquivOfHamiltonian (Q.sameHamiltonian p i) _ _ g)) ∧
          EndSpectralRealization (Q.data p i) B₀
            (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
            (chordFlow (Q.data p i) 0) g (gap i (chordEquivOfHamiltonian (Q.sameHamiltonian p i) _ _ g))

/-- **The action `cylindrical-test-curves--member-end-gaps`.** For every height `a` with the compact end hypotheses
(`hEnd`, `hFinite`: the binders of `EndPerturbations`), every collar `U` and every end family `Q` over `U` with
`EndMembers`: one weight `δ₀ > 0` and gaps on the seed chords in exactly the conclusion shape of
`common-spectral-weight` for the seeds `P a`, realized in the same shape by every member `Q(p)` — every end index and
every chord of the member, the gap of a member chord being the seed gap of the same chord path — with one `δ₀` for
all parameters `p`. -/
def MemberEndGaps : Prop :=
  ∀ (a : Dart E → Vec3)
    (_hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (_hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i))
    (U : Set Mₛ), EndCollar G edge hRef upper hUpper hR a U →
    ∀ Q : EndFamily hRef upper hUpper a U, EndMembers G φ edge hRef upper hUpper hR a U Q →
      ∃ δ₀ > (0 : ℝ), ∃ gap : ∀ i : Finset E × Bool,
          nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge (P a i) i → ℝ,
        (∀ i g, JainFirst.NativeInterface.AdmissibleWeight δ₀ (gap i g) ∧
          EndSpectralRealization (P a i) B₀ (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
            (chordFlow (P a i) 0) g (gap i g)) ∧
        ∀ (p : HilbertParameters) (i : Finset E × Bool)
          (g : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge (Q.data p i) i),
          JainFirst.NativeInterface.AdmissibleWeight δ₀
              (gap i (chordEquivOfHamiltonian (Q.sameHamiltonian p i) _ _ g)) ∧
            EndSpectralRealization (Q.data p i) B₀
              (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
              (chordFlow (Q.data p i) 0) g (gap i (chordEquivOfHamiltonian (Q.sameHamiltonian p i) _ _ g))

end JainFirst.Unconditional.CylindricalEndData.Gaps
