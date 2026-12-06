module

public import JainFirst.Unconditional.CylindricalRegularity.Aligned.Interfaces
public import JainFirst.Unconditional.CylindricalAlignedMembers.Chords
public import JainFirst.Unconditional.CylindricalRegularity.Main
public import JainFirst.Pairwise.NativeCylindricalAlignedEndGeometry

/-!
# Cross-strip regularity on the retained two-parameter cylindrical families

Closes `cylindrical-test-curves--cross-regularity` for the literal retained
two-parameter families `retainedFamily hQ W p s` and their members
`retainedData hQ W p s b` over `EndMembers`:

* Outgoing profile (every stage `s`, every `p`, every `b`): every outgoing strip
  has constant planar projection (`NativeCylindricalAlignedEnds.outgoing_constant_projection`),
  hence equal planar ends (`retained_outgoing_samePlanarEnd`), so the cross class is empty
  and cross regularity holds for every parameter `b` (hence residually).
* Incoming profile (every proper stage `edge ∉ s`, every `p`, in particular `p*`):
  any `JointCountWindow` from `cylindrical-test-curves--all-strip-fredholm` (or any
  member selection with `0 < r`, `η ≤ r`) projects directly to
  `MixedStageCobordismFamilyPhysicalSections` via `physicalSections_of_uniformStripFamily`.
  Together with finite baseline incoming chords (`retainedData_incoming_chords_finite`)
  and zero Hamiltonian (`retainedData_hamiltonian_zero`), the reference-independent
  Sard–Smale theorem `Cross.residual_cross_of_atlas` yields a residual set of `b`
  (independent of the member selection `sel`) on which every incoming cross strip is
  `ActualStripStateRegular`, and chart conjugacy
  (`Conjugacy.levelRegular_of_actualStripStateRegular`) upgrades this to
  `CrossBlock.LevelRegular` for every member selection fixed before `b` in a window
  containing `δ`.
* Both exact-weight consumer form (`retainedCrossRegularAt_of_jointWindows`, consuming
  the retained `JointCountWindow` witnesses at `δ` with no extra cap or collar) and
  unconditional `(p, b)`-uniform cap form (`retainedCrossRegularity`, consuming
  `EndCollar` via `CylindricalAlignedMembers.joint_count_cap`) are proved.
-/

@[expose] public noncomputable section

open Filter Function Manifold Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Aligned

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 195000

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
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)

local instance alignedCrossChartedInst : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance alignedCrossManifoldInst : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- Every outgoing strip of every retained member `retainedData hQ W p s b` has equal
planar ends (`SamePlanarEnd`). -/
theorem retained_outgoing_samePlanarEnd (p : HilbertParameters) (s : Finset E)
    (b : HilbertParameters)
    {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).outgoingProfile) (L₁ s)}
    (u : Strip (retainedData hQ W p s b) input output) :
    SamePlanarEnd u := by
  have h := NativeCylindricalAlignedEnds.outgoing_constant_projection
    (retainedFamily hQ W p s) b _ _ u (chordFinish, chordStart)
  change (input.val chordStart).1.1 = (output.val chordStart).1.1
  rw [← u.atInput chordStart]
  exact h

/-- No outgoing strip of any retained member `retainedData hQ W p s b` is a cross strip. -/
theorem retained_outgoing_no_cross (p : HilbertParameters) (s : Finset E)
    (b : HilbertParameters)
    {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).outgoingProfile) (L₁ s)}
    (u : Strip (retainedData hQ W p s b) input output) :
    ¬ StripClass.cross.mem u :=
  fun hu ↦ hu (retained_outgoing_samePlanarEnd hQ W p s b u)

/-- Outgoing cross regularity holds vacuously for every `p`, `s`, `δ`, and every `b`
(hence residually), in realized native charts. -/
theorem retained_outgoing_cross_actual (δ : ℝ) (p : HilbertParameters) (s : Finset E) :
    ∀ᶠ b in residual HilbertParameters,
      ∀ {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).outgoingProfile) (L₁ s)}
        (u : Strip (retainedData hQ W p s b) input output),
        StripClass.cross.mem u →
        ActualStripStateRegular
          (cobordismFixedBoundary_embeddingBrane
            (lowerEmbedding G φ edge (P (∅, false))
              (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))))
          (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u :=
  Filter.Eventually.of_forall fun b _ _ u hu ↦
    absurd hu (retained_outgoing_no_cross hQ W p s b u)

/-- Outgoing cross regularity holds vacuously for every `p`, `s`, `δ`, every member selection
`sel`, and every `b` (hence residually), in `CrossBlock.LevelRegular` form. -/
theorem retained_outgoing_cross_levelRegular (δ : ℝ) (p : HilbertParameters) (s : Finset E)
    {r η : ℝ}
    (sel : RetainedMemberSelections hQ W
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) p s r η) :
    ∀ᶠ b in residual HilbertParameters,
      ∀ {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).outgoingProfile) (L₁ s)}
        (u : Strip (retainedData hQ W p s b) input output),
        StripClass.cross.mem u →
        RetainedLevelRegular hQ W
          (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) p s b (sel b) δ u :=
  Filter.Eventually.of_forall fun b _ _ u hu ↦
    absurd hu (retained_outgoing_no_cross hQ W p s b u)

/-- Incoming cross regularity (realized native charts) at one proper stage `s` (`edge ∉ s`)
and any end parameter `p` (in particular `p*`), directly from a `JointCountWindow`
of `cylindrical-test-curves--all-strip-fredholm`. The resulting residual set of parameters `b`
does not depend on any member selection. -/
theorem retained_incoming_cross_actual_of_window (p : HilbertParameters)
    (s : Finset E) (he : edge ∉ s) {r η : ℝ} (hr : 0 < r) (hηr : η ≤ r)
    (hW : JointCountWindow hQ W
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) s r η)
    {δ : ℝ} (hδ : 0 < δ) (hδη : δ < η) :
    ∀ᶠ b in residual HilbertParameters,
      ∀ {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s)}
        (u : Strip (retainedData hQ W p s b) input output),
        StripClass.cross.mem u →
        ActualStripStateRegular
          (cobordismFixedBoundary_embeddingBrane
            (lowerEmbedding G φ edge (P (∅, false))
              (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))))
          (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u := by
  have hBase : ∀ t x, (memberCylinder hQ WB p s).hamiltonian (t, x) = 0 := by
    intro t x
    rw [← memberData_zero hQ WB p s]
    exact retainedData_hamiltonian_zero hQ W s p 0 t x
  have hChords : Finite (HamiltonianChord (memberCylinder hQ WB p s)
      (L₀ (WB).incomingProfile) (L₁ s)) := by
    rw [← memberData_zero hQ WB p s]
    exact retainedData_incoming_chords_finite hQ W s p 0 he
  exact Cross.residual_cross_of_atlas W hBase (retainedFamily hQ W p s)
    (hChords := hChords)
    (lowerEmbedding G φ edge (P (∅, false))
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
    (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge (P (∅, false))
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
    (upperEmbedding_range edge hR s)
    hr hηr
    (fun k _ _ u ↦ ⟨physicalSections_of_uniformStripFamily u (Classical.choice (hW p k u))⟩)
    hδ hδη

/-- Incoming cross regularity (`CrossBlock.LevelRegular`) at one proper stage `s` (`edge ∉ s`)
and any end parameter `p` (in particular `p*`), from a `JointCountWindow` containing `δ` and
for every member selection `sel` fixed before `b` in any window `(r', η')` with `δ < η'`. -/
theorem retained_incoming_cross_levelRegular_of_window (p : HilbertParameters)
    (s : Finset E) (he : edge ∉ s) {r η : ℝ} (hr : 0 < r) (hηr : η ≤ r)
    (hW : JointCountWindow hQ W
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) s r η)
    {r' η' : ℝ}
    (sel : RetainedMemberSelections hQ W
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s r' η')
    {δ : ℝ} (hδ : 0 < δ) (hδη : δ < η) (hδη' : δ < η') :
    ∀ᶠ b in residual HilbertParameters,
      ∀ {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s)}
        (u : Strip (retainedData hQ W p s b) input output),
        StripClass.cross.mem u →
        RetainedLevelRegular hQ W
          (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s b (sel b) δ u := by
  filter_upwards [retained_incoming_cross_actual_of_window hQ W p s he hr hηr hW hδ hδη] with b hb
  intro input output u hu
  exact Conjugacy.levelRegular_of_actualStripStateRegular RD _ _ _ _ (sel b)
    (retainedData_hamiltonian_zero hQ W s p b) hδ hδη' u (hb u hu)

/-- Incoming cross regularity directly from the member selection `sel` itself, whenever its
window `(r, η)` satisfies `0 < r`, `η ≤ r`, and `0 < δ < η`, requiring no separate atlas or
collar hypothesis. -/
theorem retained_incoming_cross_levelRegular_of_selection (p : HilbertParameters)
    (s : Finset E) (he : edge ∉ s) {r η : ℝ} (hr : 0 < r) (hηr : η ≤ r)
    (sel : RetainedMemberSelections hQ W
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s r η)
    {δ : ℝ} (hδ : 0 < δ) (hδη : δ < η) :
    ∀ᶠ b in residual HilbertParameters,
      ∀ {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s)}
        (u : Strip (retainedData hQ W p s b) input output),
        StripClass.cross.mem u →
        RetainedLevelRegular hQ W
          (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s b (sel b) δ u := by
  have hBase : ∀ t x, (memberCylinder hQ WB p s).hamiltonian (t, x) = 0 := by
    intro t x
    rw [← memberData_zero hQ WB p s]
    exact retainedData_hamiltonian_zero hQ W s p 0 t x
  have : Finite (HamiltonianChord (memberCylinder hQ WB p s)
      (cobordismFixedBoundaryLower (WB).incomingProfile
        (compactSupport edge (chordFinalLower (P (∅, false)) G.vertexConstraint)))
      (L₁ s)) := by
    rw [← memberData_zero hQ WB p s]
    exact retainedData_incoming_chords_finite hQ W s p 0 he
  exact residual_cross_levelRegular W hBase (retainedFamily hQ W p s)
    (lowerEmbedding G φ edge (P (∅, false))
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
    (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge (P (∅, false))
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
    (upperEmbedding_range edge hR s)
    hr hηr
    (fun k _ _ u ↦ ⟨physicalSections_of_uniformStripFamily u (sel k u)⟩)
    sel hδ hδη hδη

/-- Chart conjugacy transfers `RetainedCrossActualAt` to `RetainedCrossRegularAt` at the
exact same weight `δ` and end parameter `p`. -/
theorem retainedCrossRegularAt_of_actual {δ : ℝ} (hδ : 0 < δ) (p : HilbertParameters)
    (hAct : RetainedCrossActualAt hQ W δ p) :
    RetainedCrossRegularAt hQ W δ p := by
  refine ⟨?_, ?_⟩
  · intro s r η sel _
    exact retained_outgoing_cross_levelRegular hQ W δ p s sel
  · intro s he r η sel hδη
    filter_upwards [hAct.2 s he] with b hb
    intro input output u hu
    exact Conjugacy.levelRegular_of_actualStripStateRegular RD _ _ _ _ (sel b)
      (retainedData_hamiltonian_zero hQ W s p b) hδ hδη u (hb u hu)

/-- Exact-weight realized-chart cross regularity at any retained weight `δ > 0` lying in the
proper-stage incoming `JointCountWindow`s of `cylindrical-test-curves--all-strip-fredholm`
(the exact incoming clause of `JointWindowWeight` in `cylindrical-test-curves--end-family-weight-cap`),
for every end parameter `p` (in particular `p*`). No additional cap or collar is needed. -/
theorem retainedCrossActualAt_of_jointWindows {δ : ℝ} (hδ : 0 < δ)
    (hWin : ∀ s : Finset E, edge ∉ s → ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), δ < η ∧ η ≤ r ∧
      JointCountWindow hQ W
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) s r η)
    (p : HilbertParameters) :
    RetainedCrossActualAt hQ W δ p := by
  refine ⟨fun s ↦ retained_outgoing_cross_actual hQ W δ p s, fun s he ↦ ?_⟩
  obtain ⟨r, hr, η, _, hδη, hηr, hW⟩ := hWin s he
  exact retained_incoming_cross_actual_of_window hQ W p s he hr hηr hW hδ hδη

/-- **Exact-weight closing theorem for `cylindrical-test-curves--cross-regularity`.**
At any retained weight `δ > 0` lying in the proper-stage incoming `JointCountWindow`s of
`cylindrical-test-curves--all-strip-fredholm` and for every end parameter `p` (in particular `p*`):
for every member selection fixed before `b` in a window `(r, η)` with `δ < η`, residually many
parameters `b` make every cross strip of `retainedData hQ W p s b` `CrossBlock.LevelRegular`
for `sel b` at `δ`, for the outgoing profile at every stage and the incoming profile at every
proper stage (`edge ∉ s`). -/
theorem retainedCrossRegularAt_of_jointWindows {δ : ℝ} (hδ : 0 < δ)
    (hWin : ∀ s : Finset E, edge ∉ s → ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), δ < η ∧ η ≤ r ∧
      JointCountWindow hQ W
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) s r η)
    (p : HilbertParameters) :
    RetainedCrossRegularAt hQ W δ p :=
  retainedCrossRegularAt_of_actual hQ W hδ p
    (retainedCrossActualAt_of_jointWindows hQ W hδ hWin p)

/-- Unconditional `(p, b)`-uniform cap form (realized native charts) consuming `EndCollar`
through `CylindricalAlignedMembers.joint_count_cap`. -/
theorem retainedCrossActualRegularity
    (hU : EndCollar G edge hRef upper hUpper hR a U) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β → ∀ p : HilbertParameters,
      RetainedCrossActualAt hQ W δ p := by
  obtain ⟨β, hβ, hcap⟩ := joint_count_cap hQ W hU
  exact ⟨β, hβ, fun δ hδ hδβ p ↦
    retainedCrossActualAt_of_jointWindows hQ W hδ (hcap δ hδ hδβ).2 p⟩

/-- **Uniform-cap closing theorem for `cylindrical-test-curves--cross-regularity`.**
From `EndMembers` and `EndCollar`, the single cap `β > 0` of `joint_count_cap` precedes `δ`,
`p*`, every member selection, and `b`: for every `0 < δ < β` and every `p` (in particular `p*`),
every member selection fixed before `b` in a window `(r, η)` with `δ < η` has residually many
`b` making every cross strip of `retainedData hQ W p s b` `CrossBlock.LevelRegular` for `sel b`
at `δ`, outgoing at every stage and incoming at every proper stage (`edge ∉ s`). -/
theorem retainedCrossRegularity
    (hU : EndCollar G edge hRef upper hUpper hR a U) :
    RetainedCrossRegularity hQ W := by
  obtain ⟨β, hβ, hAct⟩ := retainedCrossActualRegularity hQ W hU
  exact ⟨β, hβ, fun δ hδ hδβ p ↦
    retainedCrossRegularAt_of_actual hQ W hδ p (hAct δ hδ hδβ p)⟩

end JainFirst.Unconditional.CylindricalRegularity.Aligned
