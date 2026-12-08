module

public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsRefinement
public import JainFirst.Unconditional.ContinuationRemovable.CylindricalRemovedLevelsCore

/-! Retain the exact filled native levels alongside the concentrating
windows. Values at the filled punctures are the candidate attachment
values for the later neck/relative-class comparison, not an assertion
that a newly found bubble has already been attached there. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness EquationPassage ContinuationCentralEquationPassage ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000

local notation "R2" => (ℝ × ℝ)

section General
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}

/-- Every window, its original sign and original prelimit data, and the
same filled map of that very level. The budget of those maps is unchanged. -/
def OrderedFilledSelectedBubbleWindows
    (ends : Bool → StripData form) (lo hi target : Bool → Set M) (Kc : Set M)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (S : OrderedCentreRefinement F) (δc δe B χ : ℝ) (Zc : Finset ℂ) (vc : R2 → M) : Prop :=
  ∃ wc : R2 → M,
    NativePunctureRemovalOutcome D (lower ∘ stripParameter) (upper ∘ stripParameter)
      Kc (physicalPunctures Zc) vc wc ∧
    NativeSelectedBubbleWindows u S.subsequence (S.centre S.zeroIndex)
      δc Kc (physicalPunctures Zc) vc ∧
    ∃ (sign : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Bool)
      (Z : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Finset R2)
      (v : {i : Fin (N + 1) // i ≠ S.zeroIndex} → ℂ → M)
      (Q : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Set R2)
      (R : {i : Fin (N + 1) // i ≠ S.zeroIndex} → ℝ)
      (w : {i : Fin (N + 1) // i ≠ S.zeroIndex} → R2 → M),
      (∀ i, NativeEscapingProfile (ends (sign i)) (lo (sign i)) (hi (sign i)) (target (sign i))
        u S.subsequence (S.centre i) (sign i) δe B χ (Z i) (v i) (Q i) (R i) ∧
        NativePunctureRemovalOutcome (ContinuationData.ofStripData (ends (sign i)))
          (fun _ ↦ lo (sign i)) (fun _ ↦ hi (sign i)) (target (sign i)) (Z i) (realRead (v i)) (w i) ∧
        NativeSelectedBubbleWindows u S.subsequence (S.centre i) δe Kc (Z i) (realRead (v i))) ∧
      (∫ q in closedStrip, localContinuationDensity D wc q) +
        (∑ i, ∫ q in closedStrip,
          localContinuationDensity (ContinuationData.ofStripData (ends (sign i))) (w i) q) ≤ B

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- Use the original signed witnesses already in the filled packet; no
independently chosen witnesses from the existential energy data enter. -/
theorem ordered_native_filled_selected_bubble_windows (hf : form.IsNondegenerate)
    (ends : Bool → StripData form) (lo hi target : Bool → Set M)
    (u : ℕ → ContinuationStrip D lower upper input output) (S : OrderedCentreRefinement F)
    {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : R2 → M} {Kc : Set M} (hKc : IsCompact Kc)
    (hConf : ∀ n, MapsTo (stripMap (u n).map) closedStrip Kc)
    (hδc : 0 < δc) (hδe : 0 < δe)
    (hCentral : OrderedCentralLevelOn u S.subsequence δc B Zc vc)
    (hFilled : OrderedFilledPunctureLevels ends lo hi target Kc u S δe B χ Zc vc) :
    OrderedFilledSelectedBubbleWindows ends lo hi target Kc u S δc δe B χ Zc vc := by
  obtain ⟨wc,hC,sign,Z,v,Q,R,w,hE,hB⟩ := hFilled
  have hZero : S.centre S.zeroIndex = fun _ ↦ 0 := funext S.literal_zero
  refine ⟨wc,hC,?_,sign,Z,v,Q,R,w,fun i ↦ ⟨(hE i).1,(hE i).2,?_⟩,hB⟩
  · rw [hZero]
    exact ordered_central_bubble_windows hf u S.strict_subsequence hδc hKc hConf hCentral
  · exact ordered_escaping_bubble_windows hf u hδe hKc hConf (hE i).1

end General

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward

/-- Same filled maps and all original concentration points for the
literal fixed retained cylindrical continuation in either direction. -/
theorem retained_cylindrical_filled_selected_bubble_windows
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement F) {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : R2 → Target}
    (hδc : 0 < δc) (hδe : 0 < δe)
    (hCentral : OrderedCentralLevelOn u S.subsequence δc B Zc vc)
    (hFilled : OrderedFilledPunctureLevels (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) Bret u S δe B χ Zc vc) :
    OrderedFilledSelectedBubbleWindows (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) Bret u S δc δe B χ Zc vc := by
  have hK := NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB
  have hConf (n : ℕ) : MapsTo (stripMap (u n).map) Floer.closedStrip Bret :=
    fun q _ ↦ K.uniform_confinement c (u n) (stripParameter q.1,chordParameter q.2)
  exact ordered_native_filled_selected_bubble_windows
    ((cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate)
    (fun _ ↦ Aret)
    (fun positive ↦ Lret (if positive then chordFinish else chordStart))
    (fun _ ↦ Uret) (fun _ ↦ Bret) u S hK hConf hδc hδe hCentral hFilled

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordered_native_filled_selected_bubble_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordered_native_filled_selected_bubble_windows

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_filled_selected_bubble_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_filled_selected_bubble_windows

