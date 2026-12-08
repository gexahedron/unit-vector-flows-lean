module

public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsCore
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedSelectedCylinder

/-! Actual concentrating windows of the fixed retained ordered family.
The original finite energy budget, charge witnesses and end labels are
retained, while concentration data are made available at every exact point. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralEquationPassage ContinuationEndWindowPassage
  Extraction.SmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000

local notation "R2" => (ℝ × ℝ)

section Ordered

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The exact original zero and signed profile witnesses are retained,
including both original labels, sign, and the energy budget of their limits.
Kc confines all approximants in the original selected sequence. -/
def OrderedSelectedBubbleWindows
    (ends : Bool → StripData form) (lo hi target : Bool → Set M) (Kc : Set M)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (S : OrderedCentreRefinement F) (δc δe B χ : ℝ) (Zc : Finset ℂ) (vc : R2 → M) : Prop :=
  NativeSelectedBubbleWindows u S.subsequence (S.centre S.zeroIndex)
    δc Kc (physicalPunctures Zc) vc ∧
  ∃ (positive : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Bool)
    (Z : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Finset R2)
    (v : {i : Fin (N + 1) // i ≠ S.zeroIndex} → ℂ → M)
    (Q : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Set R2)
    (R : {i : Fin (N + 1) // i ≠ S.zeroIndex} → ℝ),
    (∀ i, NativeEscapingProfile (ends (positive i)) (lo (positive i))
      (hi (positive i)) (target (positive i)) u S.subsequence (S.centre i)
        (positive i) δe B χ (Z i) (v i) (Q i) (R i) ∧
      NativeSelectedBubbleWindows u S.subsequence (S.centre i) δe Kc (Z i)
        (v i ∘ Complex.equivRealProdCLM.symm)) ∧
    IntegrableOn (continuationLimitDensity D vc) closedStrip ∧
    (∀ i, IntegrableOn
      (continuationLimitDensity (ContinuationData.ofStripData (ends (positive i)))
        (v i ∘ Complex.equivRealProdCLM.symm)) closedStrip) ∧
    (∫ q in closedStrip, continuationLimitDensity D vc q) +
      (∑ i, ∫ q in closedStrip,
        continuationLimitDensity (ContinuationData.ofStripData (ends (positive i)))
          (v i ∘ Complex.equivRealProdCLM.symm) q) ≤ B

/-- Attach exact concentration windows to the same selected centre family and
the same actual signed profiles that already carry the native energy budget. -/
theorem ordered_native_selected_bubble_windows (hf : form.IsNondegenerate)
    (ends : Bool → StripData form) (lo hi target : Bool → Set M)
    (u : ℕ → ContinuationStrip D lower upper input output) (S : OrderedCentreRefinement F)
    {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : R2 → M} {Kc : Set M} (hKc : IsCompact Kc)
    (hConf : ∀ n, MapsTo (stripMap (u n).map) closedStrip Kc)
    (hδc : 0 < δc) (hδe : 0 < δe)
    (hCentral : OrderedCentralLevelOn u S.subsequence δc B Zc vc)
    (hBudget : OrderedNativeLevelEnergyBudget ends lo hi target u S δe B χ vc) :
    OrderedSelectedBubbleWindows ends lo hi target Kc u S δc δe B χ Zc vc := by
  have hZero : S.centre S.zeroIndex = fun _ ↦ 0 := funext S.literal_zero
  obtain ⟨sign,Z,v,Q,R,hProf,hInt,hEndInt,hSum⟩ := hBudget
  refine ⟨?_,sign,Z,v,Q,R,fun i ↦ ⟨hProf i,
    ordered_escaping_bubble_windows hf u hδe hKc hConf (hProf i)⟩,hInt,hEndInt,hSum⟩
  rw [hZero]
  exact ordered_central_bubble_windows hf u S.strict_subsequence hδc hKc hConf hCentral

end Ordered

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

/-- The literal retained cylindrical member, both directions, gives the
exact original bubble windows at every retained central or signed puncture.
Confinement is from the retained selected family itself. -/
theorem retained_cylindrical_ordered_bubble_windows
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement F) {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : R2 → Target}
    (hδc : 0 < δc) (hδe : 0 < δe)
    (hCentral : OrderedCentralLevelOn u S.subsequence δc B Zc vc)
    (hBudget : OrderedNativeLevelEnergyBudget (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u S δe B χ vc) :
    OrderedSelectedBubbleWindows (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) Bret u S δc δe B χ Zc vc := by
  have hK := NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB
  have hConf (n : ℕ) : MapsTo (stripMap (u n).map) Floer.closedStrip Bret :=
    fun q _ ↦ K.uniform_confinement c (u n) (stripParameter q.1,chordParameter q.2)
  exact ordered_native_selected_bubble_windows
    ((cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate)
    (fun _ ↦ Aret)
    (fun positive ↦ Lret (if positive then chordFinish else chordStart))
    (fun _ ↦ Uret) (fun _ ↦ Bret) u S hK hConf hδc hδe hCentral hBudget

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.ordered_native_selected_bubble_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.ordered_native_selected_bubble_windows

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_ordered_bubble_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_ordered_bubble_windows
