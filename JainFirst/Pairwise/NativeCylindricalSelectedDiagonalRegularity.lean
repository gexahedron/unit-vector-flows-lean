module

public import JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
public import JainFirst.Unconditional.CylindricalRegularity.Aligned.Interfaces
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.Main

/-!
# Selection-level diagonal regularity at the retained weight

Use the identical retained `Q(p*)`, cylindrical members and weight from
the common cap. A realized-chart diagonal result transfers to every
certified member selection in a window containing that weight. Outgoing
covers all stages and same-fibre incoming covers exactly the stages with
`edge ∉ s`. This proof does not choose a new end parameter or any
cylindrical parameter, and does not treat the stationary or cross classes.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedDiagonalRegularity

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalRetainedDiagonal
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalEndData.Escape
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalRegularity
  JainFirst.Unconditional.CylindricalRegularity.Aligned
  JainFirst.Unconditional.CylindricalRegularity.Diagonal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (T : NativeCylindricalTestWindow hR)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow T
local notation "RD" => RemainingDart edge
local notation "Fam" => retainedEndFamily (hQ := hQ) (W := T)
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef Up hUp a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The diagonal class is regular for every certified member selection at
the same retained weight and fixed end parameter. The class
`StripClass.diagonal` is precisely the nonstationary equal-planar-end class. -/
def SelectedDiagonalLevelRegularAt (p : HilbertParameters) (δ : ℝ) : Prop :=
  (∀ (s : Finset E) (b : HilbertParameters) {r η : ℝ}
    (sel : RetainedMemberSelection hQ T (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) p s b r η),
    δ < η →
    ∀ {i o : HamiltonianChord (retainedData hQ T p s b) (L₀ (WB).outgoingProfile) (L₁ s)}
      (u : Strip (retainedData hQ T p s b) i o),
      StripClass.diagonal.mem u → RetainedLevelRegular hQ T (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) p s b sel δ u) ∧
  (∀ (s : Finset E), edge ∉ s → ∀ (b : HilbertParameters) {r η : ℝ}
    (sel : RetainedMemberSelection hQ T (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s b r η),
    δ < η →
    ∀ {i o : HamiltonianChord (retainedData hQ T p s b) (L₀ (WB).incomingProfile) (L₁ s)}
      (u : Strip (retainedData hQ T p s b) i o),
      StripClass.diagonal.mem u → RetainedLevelRegular hQ T (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s b sel δ u)

/-- Exact chart independence at the fixed weight for each literal member,
with no restriction on the cylindrical parameter or the chosen selection. -/
theorem selectedDiagonalLevelRegularAt_of_realized
    {δ : ℝ} (hδ : 0 < δ) (p : HilbertParameters)
    (hOut : EndsDiagonalRegular G φ edge hRef Up hUp hR T a Q.data Fam δ p (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) (fun _ ↦ True))
    (hIn : EndsDiagonalRegular G φ edge hRef Up hUp hR T a Q.data Fam δ p (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) (fun s ↦ edge ∉ s)) :
    SelectedDiagonalLevelRegularAt hQ T p δ := by
  refine ⟨?_, ?_⟩
  · intro s b r η sel hδη i o u hu
    exact Conjugacy.levelRegular_of_actualStripStateRegular RD _ _ _ _ sel
      (retainedData_hamiltonian_zero hQ T s p b) hδ hδη u (hOut s trivial b u hu)
  · intro s hs b r η sel hδη i o u hu
    exact Conjugacy.levelRegular_of_actualStripStateRegular RD _ _ _ _ sel
      (retainedData_hamiltonian_zero hQ T s p b) hδ hδη u (hIn s hs b u hu)

/-- Closing theorem for `cylindrical-test-curves--diagonal-regularity`.
At the already retained weight, the already selected regular end tuple
gives selection-level diagonal regularity of every original member. -/
theorem selectedDiagonalRegularity
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {δ : ℝ} (hδ : 0 < δ)
    (hWeight : OriginalPacketCylindricalWeight hQ T axes F aL δ)
    (pStar : HilbertParameters)
    (hEnds : EndTupleRegular G φ edge hRef Up hUp hR a U Q pStar δ) :
    SelectedDiagonalLevelRegularAt hQ T pStar δ := by
  rcases hWeight with ⟨_, _, _, _, _, _, _, _, hDiagonal, _, _⟩
  obtain ⟨hOut, hIn⟩ := hDiagonal pStar hEnds
  exact selectedDiagonalLevelRegularAt_of_realized hQ T hδ pStar hOut hIn

/-- At the same retained weight, the existing residual end-parameter
theorem already supplies the selection-level conclusion on one residual
set. The final assembly can retain any member of this set as its `p*`. -/
theorem selectedDiagonalRegularity_residual
    (hU : EndCollar G edge hRef Up hUp hR a U)
    (hEsc : CollarEscapes G edge hRef Up hUp hR a U)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {δ : ℝ} (hδ : 0 < δ)
    (hWeight : OriginalPacketCylindricalWeight hQ T axes F aL δ) :
    ∀ᶠ p in residual HilbertParameters,
      EndTupleRegular G φ edge hRef Up hUp hR a U Q p δ ∧
      SelectedDiagonalLevelRegularAt hQ T p δ := by
  filter_upwards [endTuple_and_diagonal_residual_of_originalPacketWeight hQ T hU hEsc hWeight]
    with p hp
  exact ⟨hp.1, selectedDiagonalLevelRegularAt_of_realized hQ T hδ p hp.2.1 hp.2.2⟩

end JainFirst.Pairwise.NativeCylindricalSelectedDiagonalRegularity

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedDiagonalRegularity.selectedDiagonalLevelRegularAt_of_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedDiagonalRegularity.selectedDiagonalLevelRegularAt_of_realized

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedDiagonalRegularity.selectedDiagonalRegularity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedDiagonalRegularity.selectedDiagonalRegularity

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedDiagonalRegularity.selectedDiagonalRegularity_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedDiagonalRegularity.selectedDiagonalRegularity_residual
