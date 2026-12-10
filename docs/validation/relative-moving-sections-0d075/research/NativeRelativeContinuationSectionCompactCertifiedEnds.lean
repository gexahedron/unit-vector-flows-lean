module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedReference
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCapEndJets
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactOneEndFeature
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCommonDecayRate
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFrozenFeatureJetSmooth
public import JainFirst.Pairwise.NativeRelativeContinuationSectionTails

/-!
# End jets of the same certified compact readout at its retained cap

The transport certificate retained during the original reference
construction supplies the frame jets of that exact reference. Its literal
compact length and feature identities then give the complete background
jet at the actual cap R, including both boundary times.

These are input facts for an exact state-operator attachment. No old
cap-one family, independently chosen reference, or Fredholm conclusion
is substituted. This research source is uncompiled and outside the
accepted implementation manifest.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 6300000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "side" out => ite (out = true) chordStart chordFinish
local notation "tail" out => ite (out = true) (atBot : Filter ℝ) atTop

variable {D : Type} [Fintype D]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere)}
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form}
  {input output : C(ChordInterval, D → UnitSphere)}
  {u : ContinuationStrip K (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ R : ℝ}

local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

namespace CertifiedFixedSphereProductReadout

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The original transport certificate gives the end jets of this
reference's actual ambient frame, at the same original chord and rate. -/
theorem frame_endJet
    (C : CertifiedFixedSphereProductReadout j₀ j₁ u δ R)
    (out : Bool) {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
    (g : HamiltonianChord P L₀ L₁) {r : ℝ}
    (hEnd : ContinuationEndJetsAt u out g.val r)
    (hFace : ∀ t : ChordInterval, u.map (side out, t) = g.val t) :
    ContDiffOn ℝ ∞
      (fun z : Point ↦ C.ambientFrame.matrix (side out, chordParameter z.2)) Floer.closedStrip ∧
    FullChordJet (stripMap C.ambientFrame.matrix)
      (fun z : Point ↦ C.ambientFrame.matrix (side out, chordParameter z.2))
      (tail out) (fun s ↦ Real.exp (-r * |s|)) := by
  have hg : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞
      (fun z : Point ↦ g.val (chordParameter z.2)) Floer.closedStrip :=
    g.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
  rw [C.frame_eq_transport]
  exact compactRetainedFrameJet_of_nativeEnd
    u out g.val hEnd hg hFace C.transport C.transport_certified

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The full finite feature is the one retained at construction, with its
actual cap R and original geometric frame. -/
theorem feature_endJet
    (C : CertifiedFixedSphereProductReadout j₀ j₁ u δ R) (hR : 0 ≤ R)
    (out : Bool) {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
    (g : HamiltonianChord P L₀ L₁) {r : ℝ}
    (hEnd : ContinuationEndJetsAt u out g.val r)
    (hFace : ∀ t : ChordInterval, u.map (side out, t) = g.val t) :
    let χInf := compactContinuationFrozenFeatureAt R incl u.map C.ambientFrame.matrix out
    ContDiffOn ℝ ∞ C.feature Floer.closedStrip ∧
      ContDiffOn ℝ ∞ (fun z : Point ↦ χInf z.2) Floer.closedStrip ∧
      FullChordJet C.feature (fun z : Point ↦ χInf z.2)
        (tail out) (fun s ↦ Real.exp (-r * |s|)) := by
  have hg : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞
      (fun z : Point ↦ g.val (chordParameter z.2)) Floer.closedStrip :=
    g.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
  have hF := C.frame_endJet out g hEnd hFace
  rw [C.feature_eq_stripMap, C.compactFeature_eq]
  exact compactContinuation_fullFeatureJet_at
    u incl C.ambientFrame out g.val hEnd hg hFace R hR
    C.compactLength C.compactLength_eq hF.1 hF.2

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The actual retained bounded background converges to the complete
frozen feature jet on the closed width; no endpoint is discarded. -/
theorem background_endRate
    (C : CertifiedFixedSphereProductReadout j₀ j₁ u δ R) (hR : 0 ≤ R)
    (out : Bool) {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
    (g : HamiltonianChord P L₀ L₁) {r : ℝ}
    (hEnd : ContinuationEndJetsAt u out g.val r)
    (hFace : ∀ t : ChordInterval, u.map (side out, t) = g.val t) :
    ∃ B > (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Width,
      ‖C.background (s, t) -
        closedFrozenFeatureJet
          (compactContinuationFrozenFeatureAt R incl u.map C.ambientFrame.matrix out) t‖ ≤
        B * Real.exp (-r * |s|) := by
  have h := C.feature_endJet hR out g hEnd hFace
  exact h.2.2.background_closed_eventually_norm_le
    (h.2.1.differentiableOn (by simp)) C.background C.background_jet


omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The same limiting feature, frame and full background jet are smooth
on the complete original closed time interval. -/
theorem end_width_smooth
    (C : CertifiedFixedSphereProductReadout j₀ j₁ u δ R) (hR : 0 ≤ R)
    (out : Bool) {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
    (g : HamiltonianChord P L₀ L₁) {r : ℝ}
    (hEnd : ContinuationEndJetsAt u out g.val r)
    (hFace : ∀ t : ChordInterval, u.map (side out, t) = g.val t) :
    let χInf := compactContinuationFrozenFeatureAt R incl u.map C.ambientFrame.matrix out
    ContDiffOn ℝ ∞ χInf Width ∧
      ContDiffOn ℝ ∞ (fun t ↦ C.ambientFrame.matrix (side out, chordParameter t)) Width ∧
      ContDiffOn ℝ ∞ (closedFrozenFeatureJet χInf) Width := by
  have h := C.feature_endJet hR out g hEnd hFace
  have hF := C.frame_endJet out g hEnd hFace
  have hArg : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ((0 : ℝ), t)) Width :=
    contDiffOn_const.prodMk contDiffOn_id
  have hIn : MapsTo (fun t : ℝ ↦ ((0 : ℝ), t)) Width Floer.closedStrip := fun _ ht ↦ ht
  exact ⟨h.2.1.comp hArg hIn, hF.1.comp hArg hIn,
    closedFrozenFeatureJet_contDiffOn _ h.2.1⟩

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Both actual compact ends use one rate above the retained weight,
obtained from the original two rates. The same C and full endpoint
Hamiltonian chords supply all limiting readout inputs. -/
theorem exists_common_backgroundEnds
    {Pminus Pplus : StripData form}
    (input : HamiltonianChord Pplus (range j₀) (range j₁))
    (output : HamiltonianChord Pminus (range j₀) (range j₁))
    (u : ContinuationStrip K (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    (C : CertifiedFixedSphereProductReadout j₀ j₁ u δ R)
    (hR : 0 ≤ R) (hEnd : ContinuationStripFullEndJets u δ) :
    ∃ r > (0 : ℝ), δ < r ∧ ∀ out : Bool,
      let χInf := compactContinuationFrozenFeatureAt R incl u.map C.ambientFrame.matrix out
      ContDiffOn ℝ ∞ χInf Width ∧
        ContDiffOn ℝ ∞ (fun t ↦ C.ambientFrame.matrix (side out, chordParameter t)) Width ∧
        ContDiffOn ℝ ∞ (closedFrozenFeatureJet χInf) Width ∧
        ∃ B > (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Width,
          ‖C.background (s, t) - closedFrozenFeatureJet χInf t‖ ≤
            B * Real.exp (-r * |s|) := by
  obtain ⟨r, hr, hδr, hInput, hOutput⟩ :=
    continuationCommonDecayRate_of_fullEndJets hEnd
  refine ⟨r, hr, hδr, ?_⟩
  intro out
  cases out
  · obtain ⟨hχ, hF, hβ⟩ := C.end_width_smooth hR false input hInput u.atInput
    exact ⟨hχ, hF, hβ, C.background_endRate hR false input hInput u.atInput⟩
  · obtain ⟨hχ, hF, hβ⟩ := C.end_width_smooth hR true output hOutput u.atOutput
    exact ⟨hχ, hF, hβ, C.background_endRate hR true output hOutput u.atOutput⟩

end CertifiedFixedSphereProductReadout

end JainFirst.Pairwise.NativeRelativeContinuationSection

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Analysis Floer NativeRelativeContinuation Unconditional.ContinuationData

/-- The original compact relative datum is evaluated at the actual frozen
cap values. This derives both exact coefficient slices for arbitrary real
neck T; it does not replace the datum by a cap-one admissible family. -/
theorem compactRelative_frozen_cap_slices
    {E : Type} [Fintype E] {A B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br : HilbertParameters) (T : ℝ) (c : HilbertParameters) (out : Bool) :
    let R := |T| + 2
    let σ := if out = true then -(R + 1) else R + 1
    (∀ t y, (selectedCompactRelativeData Qf Qr bf br T c).hamiltonian ((σ, t), y) =
      A.hamiltonian (t, y)) ∧
    (∀ t y, (selectedCompactRelativeData Qf Qr bf br T c).complexStructure.tangentEndomorphism
      ((σ, t), y) = A.complexStructure.tangentEndomorphism (t, y)) := by
  dsimp only
  have hTail := compact_exact_common_tails Qf Qr bf br
    (R := |T| + 2) (T := T) (by linarith [le_abs_self T]) c
  have hFar :
      (if out = true then -(|T| + 2 + 1) else |T| + 2 + 1) ≤ -(|T| + 2) ∨
      |T| + 2 ≤ (if out = true then -(|T| + 2 + 1) else |T| + 2 + 1) := by
    cases out
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  exact ⟨hTail.hamiltonian _ hFar, hTail.complexStructure _ hFar⟩

end JainFirst.Pairwise.NativeRelativeContinuationSection
