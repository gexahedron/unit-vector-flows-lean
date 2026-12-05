module

public import JainFirst.Unconditional.CylindricalEndData.Gaps.Interfaces
import all JainFirst.NativeInterface.V2.Application

/-!
# The action `cylindrical-test-curves--member-end-gaps`, closed (agent `meg`)

* `endSpectralRealization_of_hamiltonian_eq` (generic): for two strip data with the same Hamiltonian whose tangent
  endomorphisms agree on the graph `{(t, g(t)) | t ∈ [0, 1]}` of a chord `g`, a realization
  `EndSpectralRealization` of the same chord path (`chordEquivOfHamiltonian`) with the same branes and gap transfers.
  The realization reads the datum only through its chord flow (Hamiltonian only, `chordFlow_eq_of_hamiltonian`) and
  its complex structure on the chord graph.
* `member_tangentEndomorphism_eq_seed`: at a collar `U` and for an end family with `EndMembers`, on the graph of every
  chord of every member the member's tangent endomorphisms are the seed's (the graph is in the moving collar:
  `chordFlow t 0 (g t) = g 0 ∈ interior U`; `EndMembers` freezes the member there).
* `memberGapTransfer : MemberGapTransfer …` (the core) and the closing theorem
  `memberEndGaps : MemberEndGaps …`: the weight and the seed gaps of `common-spectral-weight`
  (`nativeTraceEnds_uniform_spectralWeight_of_retainedFamily_endpoints` applied to the seeds `P a`, as in its consumer
  `exists_joint_count_spectral_weight`) are realized by every member, with one `δ₀` for all parameters.
* `memberEndGaps_uniform`: the consumer fit, per member in the literal conclusion shape of `common-spectral-weight`
  (`∃ gap, ∀ i g, …` for the family `Q.data p`), one `δ₀` before `∀ p`.

No regularity is assumed; no height selector is invoked.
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

/-! ## The generic transfer -/

section Generic

variable {E : Type} [Fintype E]

local notation "σ" => sphereProductForm (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)

/-- **Transfer of an end spectral realization.** Two strip data `A`, `B` with the same Hamiltonian whose tangent
endomorphisms agree on the graph of a chord `g` of `B` at the times `t ∈ [0, 1]`: a realization for `A` at the same
chord path (`chordEquivOfHamiltonian`), with the same branes and gap, is a realization for `B` at `g`. -/
theorem endSpectralRealization_of_hamiltonian_eq {A B : StripData σ} (hH : B.hamiltonian = A.hamiltonian)
    {L₀ L₁ : Set Mₛ} (lower upper : BraneData Iₛ Mₛ) (g : HamiltonianChord B L₀ L₁) (gap : ℝ)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1,
      B.complexStructure.tangentEndomorphism (t, g.val (chordParameter t)) =
        A.complexStructure.tangentEndomorphism (t, g.val (chordParameter t)))
    (h : EndSpectralRealization A lower upper (chordFlow A 0) (chordEquivOfHamiltonian hH L₀ L₁ g) gap) :
    EndSpectralRealization B lower upper (chordFlow B 0) g gap := by
  have hF : chordFlow B = chordFlow A := chordFlow_eq_of_hamiltonian hH
  obtain ⟨h₁, frame, J₀, F₀, F₁, hFrame, hJ₀, hF₀, hF₁, hGap⟩ := h
  rw [hF]
  refine ⟨h₁, frame, J₀, F₀, F₁, hFrame, fun t ht v ↦ ?_, hF₀, hF₁, hGap⟩
  rw [hJ t ht]
  exact hJ₀ t ht v

end Generic

/-! ## Members equal the seed on the chord graphs -/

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
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))

/-- **Members equal the seed on the chord graphs.** At a collar `U` and for an end family `Q` over `U` with
`EndMembers`, for every parameter `p`, index `i`, chord `g` of the member `Q(p)` at `i` and time `t ∈ [0, 1]`, the
member and the seed have the same tangent endomorphism at `(t, g(t))`: the chord is the common Hamiltonian flow of its
start, so `chordFlow t 0 (g t) = g 0 ∈ interior U`, and `EndMembers` freezes the member on the moving collar. -/
theorem member_tangentEndomorphism_eq_seed {a : Dart E → Vec3} {U : Set Mₛ}
    (hU : EndCollar G edge hRef upper hUpper hR a U) {Q : EndFamily hRef upper hUpper a U}
    (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q) (p : HilbertParameters) (i : Finset E × Bool)
    (g : EndChord G edge hR (Q.data p i) i) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (Q.data p i).complexStructure.tangentEndomorphism (t, g.val (chordParameter t)) =
      (P a i).complexStructure.tangentEndomorphism (t, g.val (chordParameter t)) := by
  let g' : EndChord G edge hR (P a i) i := chordEquivOfHamiltonian (Q.sameHamiltonian p i) _ _ g
  have hval : g'.val = g.val := rfl
  have hpar : ((chordParameter t : ChordInterval) : ℝ) = t :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  have hflow : chordFlow (P a i) 0 t (g.val chordStart) = g.val (chordParameter t) := by
    have h := chord_eq_flow (P a i) hω g' (chordParameter t)
    rw [hpar, hval] at h
    exact h
  apply (hQ p i).2.2.2.1 (t, g.val (chordParameter t))
  change chordFlow (P a i) t 0 (g.val (chordParameter t)) ∈ U
  rw [← hflow, chordFlow_trans (P a i) hω, chordFlow_self]
  exact interior_subset (hU.2 i g')

/-! ## The closing theorems -/

/-- **The core: `MemberGapTransfer`.** Every weight and seed gaps in the realization shape of
`common-spectral-weight` are realized, in the same shape, by every member of every end family with `EndMembers` over
every collar. -/
theorem memberGapTransfer : MemberGapTransfer G φ edge hRef upper hUpper hR := by
  intro a U hU Q hQ δ₀ gap hSeed p i g
  exact ⟨(hSeed i _).1,
    endSpectralRealization_of_hamiltonian_eq (Q.sameHamiltonian p i) _ _ g _
      (fun _ ht ↦ member_tangentEndomorphism_eq_seed G φ edge hRef upper hUpper hR hU hQ p i g ht)
      (hSeed i _).2⟩

/-- **The action `cylindrical-test-curves--member-end-gaps` (`MemberEndGaps`).** The weight `δ₀` and the seed gaps
are those of `common-spectral-weight` (`nativeTraceEnds_uniform_spectralWeight_of_retainedFamily_endpoints` at the
seeds `P a`, with the given `hEnd`, `hFinite`); `memberGapTransfer` realizes them for every member. -/
theorem memberEndGaps : MemberEndGaps G φ edge hRef upper hUpper hR := by
  intro a hEnd hFinite U hU Q hQ
  obtain ⟨δ₀, hδ₀, gap, hgap⟩ :=
    nativeTraceEnds_uniform_spectralWeight_of_retainedFamily_endpoints G φ hR
      (Fact.out (p := R < 1 / 8)) edge (P a) hEnd hFinite
  exact ⟨δ₀, hδ₀, gap, hgap, memberGapTransfer G φ edge hRef upper hUpper hR a U hU Q hQ δ₀ gap hgap⟩

/-- **Consumer fit.** For every height with the compact end hypotheses, every collar and every end family with
`EndMembers`: one `δ₀ > 0` such that every member `Q(p)` has gaps on its chords in the literal conclusion shape of
`common-spectral-weight` for the family `Q.data p` (namely the seed gaps of the same chord paths). -/
theorem memberEndGaps_uniform (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i))
    (U : Set Mₛ) (hU : EndCollar G edge hRef upper hUpper hR a U)
    (Q : EndFamily hRef upper hUpper a U) (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q) :
    ∃ δ₀ > (0 : ℝ), ∀ p : HilbertParameters, ∃ gap : ∀ i : Finset E × Bool,
        nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge (Q.data p i) i → ℝ,
      ∀ i g, JainFirst.NativeInterface.AdmissibleWeight δ₀ (gap i g) ∧
        EndSpectralRealization (Q.data p i) B₀ (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
          (chordFlow (Q.data p i) 0) g (gap i g) := by
  obtain ⟨δ₀, hδ₀, gap, -, hMember⟩ :=
    memberEndGaps G φ edge hRef upper hUpper hR a hEnd hFinite U hU Q hQ
  exact ⟨δ₀, hδ₀, fun p ↦ ⟨fun i g ↦ gap i (chordEquivOfHamiltonian (Q.sameHamiltonian p i) _ _ g),
    hMember p⟩⟩

end JainFirst.Unconditional.CylindricalEndData.Gaps
