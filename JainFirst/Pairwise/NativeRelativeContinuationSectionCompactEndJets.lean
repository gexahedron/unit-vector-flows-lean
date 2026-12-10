module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionTails
public import JainFirst.Unconditional.ContinuationEndJets.CompactContinuation
import all JainFirst.Unconditional.ContinuationEndJets.CompactContinuation

/-!
# The original compact end certificates on every relative neck

The selected compact round trip has the same original endpoint datum on
both exact tails, at every finite real neck and every full relative Hilbert
parameter.  The already proved ordinary-stage and cylindrical-compact tail
suppliers therefore give the original all-order end jets above the same
retained weight.  No new rate certificate, endpoint or weight is selected.

All four original compact endpoint presentations are covered: ordinary
physical and final-time frames, and cylindrical compact physical and
final-time frames.  This research adapter is uncompiled and remains
outside the active contribution manifest.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Analysis Floer Unconditional.ContinuationData NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- The actual compact relative datum is exact at the same original
endpoint on both ordered rays.  The cutoff depends only on this neck. -/
theorem compactRelative_exact_endRays
    {E : Type} [Fintype E] {A B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br : HilbertParameters) (T : ℝ) (c : HilbertParameters) :
    (selectedCompactRelativeData Qf Qr bf br T c).ExactOnStripData A
      (cobordismFixedBoundary_endRay false (|T| + 2)) ∧
    (selectedCompactRelativeData Qf Qr bf br T c).ExactOnStripData A
      (cobordismFixedBoundary_endRay true (-(|T| + 2))) := by
  have hTail := compact_exact_common_tails Qf Qr bf br
    (R := |T| + 2) (T := T) (by linarith [le_abs_self T]) c
  refine ⟨?_, ?_⟩
  · exact ⟨fun s hs ↦ hTail.hamiltonian s (Or.inr hs),
      fun s hs ↦ hTail.complexStructure s (Or.inr hs)⟩
  · exact ⟨fun s hs ↦ hTail.hamiltonian s (Or.inl hs),
      fun s hs ↦ hTail.complexStructure s (Or.inl hs)⟩

end JainFirst.Pairwise.NativeRelativeContinuationSection

namespace JainFirst.Unconditional.ContinuationEndJets

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 4800000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Mₛ" => D → UnitSphere
local notation "Iₛ" => sphereProductModel D
local notation "σₛ" => sphereProductForm D
local notation "hσₛ" => sphereProductForm_isSymplectic D

/-- Every original ordinary-stage compact relative solution has the same
full end jets.  The protected empty stage is included by the old supplier. -/
theorem compactRelative_ordinary_fullEndJets
    {a : D → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) {δ : ℝ}
    (hOrd : OrdinaryStageAllStagesAdmissible G φ P δ)
    {B : StripData σₛ}
    (Qf : CompactContinuationFamily (E := E) (P.data s) B)
    (Qr : CompactContinuationFamily (E := E) B (P.data s))
    (bf br : HilbertParameters) (T : ℝ) (c : HilbertParameters)
    {input output : mixedStageChord G (P.data s) s}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br T c)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage s) input.val output.val) :
    ContinuationStripFullEndJets u δ := by
  obtain ⟨hPos, hNeg⟩ := compactRelative_exact_endRays Qf Qr bf br T c
  obtain ⟨rp, hrp, hδp, hp⟩ :=
    ordinaryStage_endJetsAt (u := u) G φ P s hOrd false (s₀ := |T| + 2) hPos
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) input rfl
  obtain ⟨rn, hrn, hδn, hn⟩ :=
    ordinaryStage_endJetsAt (u := u) G φ P s hOrd true (s₀ := -(|T| + 2)) hNeg
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) output rfl
  exact ⟨rp, rn, hrp, hrn, hδp, hδn, hp, hn,
    continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1 output.property.2.2.1
      hrp hrn hp hn⟩

/-- The final-time ordinary presentation uses its original complete chord
paths and the original moved lower support, with no fresh final frame. -/
theorem compactRelative_ordinaryFinal_fullEndJets
    {a : D → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) {δ : ℝ}
    (hOrd : OrdinaryStageAllStagesAdmissible G φ P δ)
    {B : StripData σₛ}
    (Qf : CompactContinuationFamily (E := E) (chordFinalFrameData (P.data s) hσₛ) B)
    (Qr : CompactContinuationFamily (E := E) B (chordFinalFrameData (P.data s) hσₛ))
    (bf br : HilbertParameters) (T : ℝ) (c : HilbertParameters)
    {input output : HamiltonianChord (chordFinalFrameData (P.data s) hσₛ)
      (chordFinalLower (P.data s) G.vertexConstraint) (edgeStage s)}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br T c)
      (fun _ ↦ chordFinalLower (P.data s) G.vertexConstraint)
      (fun _ ↦ edgeStage s) input.val output.val) :
    ContinuationStripFullEndJets u δ := by
  obtain ⟨hPos, hNeg⟩ := compactRelative_exact_endRays Qf Qr bf br T c
  obtain ⟨rp, hrp, hδp, hp⟩ :=
    ordinaryStage_finalFrame_endJetsAt (u := u) G φ P s hOrd false (s₀ := |T| + 2) hPos
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) input rfl
  obtain ⟨rn, hrn, hδn, hn⟩ :=
    ordinaryStage_finalFrame_endJetsAt (u := u) G φ P s hOrd true (s₀ := -(|T| + 2)) hNeg
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) output rfl
  exact ⟨rp, rn, hrp, hrn, hδp, hδn, hp, hn,
    continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1 output.property.2.2.1
      hrp hrn hp hn⟩

/-- The compact cylindrical physical presentation retains the prescribed
original height member and its endpoint spectral-rate witnesses. -/
theorem compactRelative_cylindricalPhysical_fullEndJets
    (edge : E) {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σₛ).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (a_cyl : D → Vec3) (i : Finset E × Bool) {δ : ℝ}
    (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR a_cyl δ)
    {B : StripData σₛ}
    (Qf : CompactContinuationFamily (E := E) (originalHeightData hRef upper hUpper a_cyl i) B)
    (Qr : CompactContinuationFamily (E := E) B (originalHeightData hRef upper hUpper a_cyl i))
    (bf br : HilbertParameters) (T : ℝ) (c : HilbertParameters)
    {input output : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge
      (originalHeightData hRef upper hUpper a_cyl i) i}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br T c)
      (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support)
      input.val output.val) :
    ContinuationStripFullEndJets u δ := by
  obtain ⟨hPos, hNeg⟩ := compactRelative_exact_endRays Qf Qr bf br T c
  obtain ⟨rp, hrp, hδp, hp⟩ :=
    cylindricalCompact_physical_endJetsAt (u := u) G φ edge hRef upper hUpper hR a_cyl i hCyl
      false (s₀ := |T| + 2) hPos (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) input rfl
  obtain ⟨rn, hrn, hδn, hn⟩ :=
    cylindricalCompact_physical_endJetsAt (u := u) G φ edge hRef upper hUpper hR a_cyl i hCyl
      true (s₀ := -(|T| + 2)) hNeg (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) output rfl
  exact ⟨rp, rn, hrp, hrn, hδp, hδn, hp, hn,
    continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1 output.property.2.2.1
      hrp hrn hp hn⟩

/-- The compact cylindrical final-time presentation retains the same
original final datum and full chord paths at the same weight. -/
theorem compactRelative_cylindricalFinal_fullEndJets
    (edge : E) {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σₛ).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (a_cyl : D → Vec3) (i : Finset E × Bool) {δ : ℝ}
    (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR a_cyl δ)
    {B : StripData σₛ}
    (Qf : CompactContinuationFamily (E := E) (originalFinalData hRef upper hUpper a_cyl i) B)
    (Qr : CompactContinuationFamily (E := E) B (originalFinalData hRef upper hUpper a_cyl i))
    (bf br : HilbertParameters) (T : ℝ) (c : HilbertParameters)
    {input output : HamiltonianChord (originalFinalData hRef upper hUpper a_cyl i)
      (chordFinalLower (originalHeightData hRef upper hUpper a_cyl i) G.vertexConstraint)
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br T c)
      (fun _ ↦ chordFinalLower (originalHeightData hRef upper hUpper a_cyl i) G.vertexConstraint)
      (fun _ ↦ (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support)
      input.val output.val) :
    ContinuationStripFullEndJets u δ := by
  obtain ⟨hPos, hNeg⟩ := compactRelative_exact_endRays Qf Qr bf br T c
  obtain ⟨rp, hrp, hδp, hp⟩ :=
    cylindricalCompact_final_endJetsAt (u := u) G φ edge hRef upper hUpper hR a_cyl i hCyl
      false (s₀ := |T| + 2) hPos (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) input rfl
  obtain ⟨rn, hrn, hδn, hn⟩ :=
    cylindricalCompact_final_endJetsAt (u := u) G φ edge hRef upper hUpper hR a_cyl i hCyl
      true (s₀ := -(|T| + 2)) hNeg (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) output rfl
  exact ⟨rp, rn, hrp, hrn, hδp, hδn, hp, hn,
    continuationGlobalClosedStripJets_of_twoEnds u input.property.2.2.1 output.property.2.2.1
      hrp hrn hp hn⟩

end JainFirst.Unconditional.ContinuationEndJets
