module

public import JainFirst.Unconditional.CylindricalAlignedMembers.FredholmStatements
public import JainFirst.Unconditional.CylindricalAlignedMembers.Frozen
public import JainFirst.Unconditional.CylindricalAlignedMembers.Readback
public import JainFirst.Unconditional.CylindricalFredholm.FamilyStripFamilies
public import JainFirst.Pairwise.CylindricalGraphFredholmTransversality
public import JainFirst.Pairwise.NativeCylindricalAlignedChords

/-!
# The native Fredholm construction on the actual joint family

These attachment lemmas use the exact common frozen set, fixed before both
parameters. The only remaining premise here is protection of the original
seed chord points from that set; the next module supplies it from the actual
retained collar. The output is the full native strip-family package, not
merely a numerical index or an abstract Fredholm assertion.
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
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAlignedChords
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalFredholm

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
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- One outgoing native window for the whole two-parameter carrier,
provided that the exact common frozen set protects its seed chords. -/
theorem joint_outgoing_window_of_protected_chords (s : Finset E)
    (hProtected : ∀ (g : HamiltonianChord (A₀ s) (L₀ (WB).outgoingProfile) (L₁ s))
      (t : ℝ), (t, g.val chordStart) ∉ frozenSet hQ W s) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      JointCountWindow hQ W
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) s r η := by
  let hprofile : ContDiff ℝ ∞ (WB).outgoingProfile :=
    contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
  let j₀ := lowerEmbedding G φ edge (P (∅, false)) hprofile
  let j₁ := upperEmbedding edge hR s
  have hRange₀ : range j₀ = L₀ (WB).outgoingProfile :=
    lowerEmbedding_range G φ edge (P (∅, false)) hprofile
  have hRange₁ : range j₁ = L₁ s := upperEmbedding_range edge hR s
  have hZeroA : ∀ t x, (A₀ s).hamiltonian (t, x) = 0 := fun t x ↦
    actualSharedData_hamiltonian edge hRef upper hUpper s a
      (R * horizontalTraceRotation.im) t x
  have : Finite (HamiltonianChord (A₀ s) (L₀ (WB).outgoingProfile) (L₁ s)) :=
    selectedHeight_outgoing_finite G hRef upper hUpper edge WB
      (Fact.out (p := R < 1 / 8)) a (retained_seed_chords_finite hQ) s
  have hp0 (c : HamiltonianChord (A₀ s) (L₀ (WB).outgoingProfile) (L₁ s)) :
      ∃ x, j₀ x = c.val chordStart :=
    Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₀ : _ → _) hRange₀ c.property.1)
  have hq0 (c : HamiltonianChord (A₀ s) (L₀ (WB).outgoingProfile) (L₁ s)) :
      ∃ y, j₁ y = c.val chordStart := by
    obtain ⟨y, hy⟩ := Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₁ : _ → _) hRange₁ c.property.2.1)
    exact ⟨y, hy.trans
      (Native.Gluing.chord_constant_of_zeroHamiltonian (A₀ s) hZeroA c chordFinish)⟩
  choose x₀ hx₀ using hp0
  choose x₁ hx₁ using hq0
  have hEndK (c : HamiltonianChord (A₀ s) (L₀ (WB).outgoingProfile) (L₁ s))
      (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      (t, j₀ (x₀ c)) ∉ frozenSet hQ W s := by
    rw [hx₀ c]
    exact hProtected c t
  obtain ⟨r, hr, η, hη, hηr, hFam⟩ :=
    exists_mixedStageCobordismRelativeFamilyUniformStripFamilies RD j₀ j₁ (A := A₀ s)
      hRange₀ hRange₁
      (lowerEmbedding_isLagrangian G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_isLagrangian edge hR s)
      (fun k : HilbertParameters × HilbertParameters ↦ retainedData hQ W k.1 s k.2)
      (fun k t x ↦ retainedData_hamiltonian_zero hQ W s k.1 k.2 t x)
      x₀ x₁ (fun c ↦ (hx₀ c).trans (hx₁ c).symm)
      (fun c ↦ retained_outgoing_tangent_isCompl G φ edge hR WB hRef upper hUpper a
        (retained_seed_endpoints hQ) s (x₀ c) (x₁ c) ((hx₀ c).trans (hx₁ c).symm))
      (fun k g ↦ ⟨(seedChordEquiv hRef upper hUpper
        (retainedFamily hQ W k.1 s) k.2 _ _).symm g, hx₀ _⟩)
      (frozenSet_isClosed hQ W s) hEndK
      (fun k z hz ↦ retainedData_frozen_seed hQ W s k.1 k.2 z hz)
  refine ⟨r, hr, η, hη, hηr, ?_⟩
  intro p b input output u
  exact hFam (p, b) u

/-- One incoming native window for the complete two-ended carrier,
including strips between its components, uniformly over both parameters. -/
theorem joint_incoming_window_of_protected_chords (s : Finset E) (he : edge ∉ s)
    (hProtected : ∀ (g : HamiltonianChord (A₀ s) (L₀ (WB).incomingProfile) (L₁ s))
      (t : ℝ), (t, g.val chordStart) ∉ frozenSet hQ W s) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      JointCountWindow hQ W
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) s r η := by
  let hprofile : ContDiff ℝ ∞ (WB).incomingProfile :=
    contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)
  let j₀ := lowerEmbedding G φ edge (P (∅, false)) hprofile
  let j₁ := upperEmbedding edge hR s
  have hRange₀ : range j₀ = L₀ (WB).incomingProfile :=
    lowerEmbedding_range G φ edge (P (∅, false)) hprofile
  have hRange₁ : range j₁ = L₁ s := upperEmbedding_range edge hR s
  have hZeroA : ∀ t x, (A₀ s).hamiltonian (t, x) = 0 := fun t x ↦
    actualSharedData_hamiltonian edge hRef upper hUpper s a
      (R * horizontalTraceRotation.im) t x
  have : Finite (HamiltonianChord (A₀ s) (L₀ (WB).incomingProfile) (L₁ s)) :=
    selectedHeight_incoming_finite G hRef upper hUpper edge WB
      (Fact.out (p := R < 1 / 8)) a (retained_seed_chords_finite hQ) s he
  have hp0 (c : HamiltonianChord (A₀ s) (L₀ (WB).incomingProfile) (L₁ s)) :
      ∃ x, j₀ x = c.val chordStart :=
    Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₀ : _ → _) hRange₀ c.property.1)
  have hq0 (c : HamiltonianChord (A₀ s) (L₀ (WB).incomingProfile) (L₁ s)) :
      ∃ y, j₁ y = c.val chordStart := by
    obtain ⟨y, hy⟩ := Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₁ : _ → _) hRange₁ c.property.2.1)
    exact ⟨y, hy.trans
      (Native.Gluing.chord_constant_of_zeroHamiltonian (A₀ s) hZeroA c chordFinish)⟩
  choose x₀ hx₀ using hp0
  choose x₁ hx₁ using hq0
  have hEndK (c : HamiltonianChord (A₀ s) (L₀ (WB).incomingProfile) (L₁ s))
      (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      (t, j₀ (x₀ c)) ∉ frozenSet hQ W s := by
    rw [hx₀ c]
    exact hProtected c t
  obtain ⟨r, hr, η, hη, hηr, hFam⟩ :=
    exists_mixedStageCobordismRelativeFamilyUniformStripFamilies RD j₀ j₁ (A := A₀ s)
      hRange₀ hRange₁
      (lowerEmbedding_isLagrangian G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_isLagrangian edge hR s)
      (fun k : HilbertParameters × HilbertParameters ↦ retainedData hQ W k.1 s k.2)
      (fun k t x ↦ retainedData_hamiltonian_zero hQ W s k.1 k.2 t x)
      x₀ x₁ (fun c ↦ (hx₀ c).trans (hx₁ c).symm)
      (fun c ↦ retained_incoming_tangent_isCompl G φ edge hR WB hRef upper hUpper a
        (retained_seed_endpoints hQ) s he (x₀ c) (x₁ c) ((hx₀ c).trans (hx₁ c).symm))
      (fun k g ↦ ⟨(seedChordEquiv hRef upper hUpper
        (retainedFamily hQ W k.1 s) k.2 _ _).symm g, hx₀ _⟩)
      (frozenSet_isClosed hQ W s) hEndK
      (fun k z hz ↦ retainedData_frozen_seed hQ W s k.1 k.2 z hz)
  refine ⟨r, hr, η, hη, hηr, ?_⟩
  intro p b input output u
  exact hFam (p, b) u

end JainFirst.Unconditional.CylindricalAlignedMembers
