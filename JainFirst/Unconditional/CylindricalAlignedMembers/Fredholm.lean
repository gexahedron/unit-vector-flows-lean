module

public import JainFirst.Unconditional.CylindricalAlignedMembers.FredholmSections
public import JainFirst.Unconditional.CylindricalAlignedMembers.Protection

/-!
# Uniform Fredholm windows for every actual cylindrical member

The original end collar protects the exact common frozen set, so the
native family theorem applies once to the pair `(p, b)`. Every stage has
one window chosen before both parameters and every ordinary strip. Taking
the finite minimum over stages and test profiles gives a positive cap
without changing the retained height, end family, cylindrical families,
labels or weight. The native output includes the actual section, weighted
Fredholm derivative, reference index and physical translation slice.
-/

@[expose] public noncomputable section

open Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalAlignedMembers

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Unconditional.CylindricalEndData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "RD" => RemainingDart edge
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P" => originalHeightData hRef upper hUpper a
local notation "A₀" s:max => actualSharedData edge hRef upper hUpper s a
  (R * horizontalTraceRotation.im)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable (hU : EndCollar G edge hRef upper hUpper hR a U)

include hU in
/-- Every outgoing ordinary strip of every actual member has the native
uniform strip-family package in one window, chosen before `p` and `b`. -/
theorem joint_outgoing_window (s : Finset E) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      JointCountWindow hQ W
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) s r η := by
  apply joint_outgoing_window_of_protected_chords hQ W s
  intro g t
  exact outgoingChord_not_mem_frozenSet hQ W s hU (A₀ s)
    (fun r x ↦ actualSharedData_hamiltonian edge hRef upper hUpper s a
      (R * horizontalTraceRotation.im) r x) g t chordStart

include hU in
/-- At every proper stage the entire incoming carrier, including its
cross-component strips, shares one window over the same pair `(p, b)`. -/
theorem joint_incoming_window (s : Finset E) (he : edge ∉ s) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      JointCountWindow hQ W
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) s r η := by
  apply joint_incoming_window_of_protected_chords hQ W s he
  intro g t
  exact incomingChord_not_mem_frozenSet hQ W s hU (A₀ s)
    (fun r x ↦ actualSharedData_hamiltonian edge hRef upper hUpper s a
      (R * horizontalTraceRotation.im) r x) he g t chordStart

include hU in
/-- The complete ordinary-strip action: outgoing at every stage and
incoming at every proper stage, with each window preceding both retained
parameters and every strip in its full native carrier. -/
theorem joint_ordinary_sections (s : Finset E) :
    (∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      JointCountWindow hQ W
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) s r η) ∧
    (edge ∉ s → ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      JointCountWindow hQ W
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) s r η) :=
  ⟨joint_outgoing_window hQ W hU s,
    fun he ↦ joint_incoming_window hQ W hU s he⟩

include hU in
/-- One positive cap works for all stages, both ordinary profiles, both
parameters, and every original strip. No parameter is fixed to obtain it. -/
theorem joint_count_cap : JointCountCap hQ W := by
  classical
  choose rout hrout ηout hηout hout using
    (fun s : Finset E ↦ joint_outgoing_window hQ W hU s)
  let ProperStage := {s : Finset E // edge ∉ s}
  let : Nonempty ProperStage := ⟨⟨∅, Finset.notMem_empty edge⟩⟩
  choose rin hrin ηin hηin hin using
    (fun s : ProperStage ↦ joint_incoming_window hQ W hU s.val s.property)
  let capOut := Finset.univ.inf' (Finset.univ_nonempty (α := Finset E)) ηout
  let capIn := Finset.univ.inf' (Finset.univ_nonempty (α := ProperStage)) ηin
  have hOut : 0 < capOut := (Finset.lt_inf'_iff _).2 fun s _ ↦ hηout s
  have hIn : 0 < capIn := (Finset.lt_inf'_iff _).2 fun s _ ↦ hηin s
  refine ⟨min capOut capIn, lt_min hOut hIn,
    fun δ _ hδ ↦ ⟨fun s ↦ ?_, fun s he ↦ ?_⟩⟩
  · exact ⟨rout s, hrout s, ηout s, hηout s,
      (hδ.trans_le (min_le_left _ _)).trans_le
        (Finset.inf'_le ηout (Finset.mem_univ s)), (hout s).1, (hout s).2⟩
  · let t : ProperStage := ⟨s, he⟩
    exact ⟨rin t, hrin t, ηin t, hηin t,
      (hδ.trans_le (min_le_right _ _)).trans_le
        (Finset.inf'_le ηin (Finset.mem_univ t)), (hin t).1, (hin t).2⟩

/-- A joint window gives the actual native selection for every retained
member, without changing its equation, embeddings or either window bound. -/
theorem joint_familySelection_of_window {profile : ℝ → ℝ}
    (hprofile : ContDiff ℝ ∞ profile) (s : Finset E) {r η : ℝ}
    (h : JointCountWindow hQ W hprofile s r η) :
    JointFamilySelection hQ W hprofile s r η := by
  intro p b
  exact ⟨fun {_ _} u ↦ Classical.choice (h p b u)⟩

include hU in
/-- The native selections exist jointly on all actual members for the
outgoing and the complete proper-stage incoming ordinary carriers. -/
theorem joint_familySelection_exists (s : Finset E) :
    (∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      JointFamilySelection hQ W
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) s r η) ∧
    (edge ∉ s → ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      JointFamilySelection hQ W
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) s r η) := by
  obtain ⟨r, hr, η, hη, hηr, hW⟩ := joint_outgoing_window hQ W hU s
  refine ⟨⟨r, hr, η, hη, hηr,
    joint_familySelection_of_window hQ W _ s hW⟩, fun he ↦ ?_⟩
  obtain ⟨r', hr', η', hη', hηr', hW'⟩ := joint_incoming_window hQ W hU s he
  exact ⟨r', hr', η', hη', hηr', joint_familySelection_of_window hQ W _ s hW'⟩

include hU in
/-- A cap in the native consumer shape. Any already retained positive
weight below this cap uses these same families and same complete carriers. -/
theorem joint_selection_cap :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β →
      (∀ s : Finset E, ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), δ < η ∧ η ≤ r ∧
        JointFamilySelection hQ W
          (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) s r η) ∧
      (∀ s : Finset E, edge ∉ s → ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), δ < η ∧ η ≤ r ∧
        JointFamilySelection hQ W
          (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) s r η) := by
  obtain ⟨β, hβ, hcap⟩ := joint_count_cap hQ W hU
  refine ⟨β, hβ, fun δ hδ hδβ ↦ ?_⟩
  obtain ⟨hOut, hIn⟩ := hcap δ hδ hδβ
  refine ⟨fun s ↦ ?_, fun s he ↦ ?_⟩
  · obtain ⟨r, hr, η, hη, hδη, hηr, hW⟩ := hOut s
    exact ⟨r, hr, η, hη, hδη, hηr, joint_familySelection_of_window hQ W _ s hW⟩
  · obtain ⟨r, hr, η, hη, hδη, hηr, hW⟩ := hIn s he
    exact ⟨r, hr, η, hη, hδη, hηr, joint_familySelection_of_window hQ W _ s hW⟩

end JainFirst.Unconditional.CylindricalAlignedMembers
