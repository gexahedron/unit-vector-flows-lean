module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Sew
public import JainFirst.Floer.StripQuotientClass
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! The Fredholm index of a sewn member is the sum of the two indices with the matched full path. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactChainMaps

open Floer Floer.V4 Analysis NativeInterface.V2 Native.StripAnalysis JainFirst.Pairwise
  ContinuationData ContinuationEndJets ContinuationNearbyCoordinates
  ContinuationPreglueResidual ContinuationBreakingFrames
  CompactCompositionError CompactCompositionInverse CompactEndInverse
  RelativeParameterRegularity RelativeContinuationFredholm RelativeIdentityRegularity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 4096
set_option Elab.async false

variable {E : Type} [Fintype E] {R : RoundTrip E} {δ : ℝ}

local notation "X" => (Dart E → UnitSphere)
local notation "IX" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)

open FixedContinuationChain.Compact ContinuationActualIndex.CompactEndGauge
  FixedContinuationFiniteness FixedContinuationFiniteness.CompactDebit
  FixedContinuationEnergy ContinuationChordEnds ContinuationChordMatching
  ContinuationEndWindowPassage Extraction.SmallEnergy ContinuationCentralEquationPassage
  EquationPassage ContinuationRemovable JainFirst.StripCompactness
  FixedContinuationInverse MeasureTheory
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {low high : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {Pm Pp : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {F : CompactContinuationFamily (E := E) Pm Pp} {p : HilbertParameters}

local notation "Ends" => (fun b : Bool ↦ if b then Pp else Pm)
local notation "Sol" i:max o:max => ContinuationStrip (F.family.data p)
  (fun _ ↦ L₀) (fun _ ↦ L₁) (i).val (o).val
local notation "At" u:max k:max => AtIndex (Z := Z) (family := F.family) (a := p) low high δ u k

local instance ccPairFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

open ContinuationLevelClass CategoryTheory

local notation "T" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Key" => (ChordInterval → X) × (ℝ → T → T)
local notation "Poly" => PolygonClass (TopCat.of X) (stripLabels low.support high.support)

theorem index_sum (hv : low.Valid (hσ).isNondegenerate) (hw : high.Valid (hσ).isNondegenerate)
    {o i m : Key} {A B C : Poly} {k x y : ℤ}
    (hu : Represents low high o i A k)
    (hx : Represents low high o m B x)
    (hy : Represents low high m i C y) (he : A = B + C) :
    k = x + y := by
  obtain ⟨z,hz,hi⟩ := matched_indices low high hv hw (N := 1)
    (left := ![o,m]) (right := ![m,i]) (B := ![B,C]) (l := ![x,y])
    rfl rfl (fun t ↦ by
      have ht : t = 0 := Subsingleton.elim _ _
      subst t
      rfl) hu (fun t ↦ by fin_cases t; exact hx; exact hy)
  rw [Fin.sum_univ_two] at hz hi
  change z.val = A - (B + C) at hz
  have h0 : z = 0 := Subtype.ext (hz.trans (sub_eq_zero.mpr he))
  rw [h0,map_zero] at hi
  exact sub_eq_zero.mp hi

local notation "Base" => HamiltonianChord Pm low.support high.support
local notation "Top" => HamiltonianChord Pp low.support high.support

theorem member_rep [Nonempty (Dart E)] {i : Top} {o : Base}
    (u : ContinuationStrip (F.family.data p) (fun _ ↦ low.support) (fun _ ↦ high.support)
      i.val o.val) {k : ℤ} (h : At u k) :
    Represents low high (endKey Pm o.val) (endKey Pp i.val) u.polygonClass k := by
  rw [continuation_polygonClass_eq_signedSquareClass]
  exact represents_fixed (Z := Z) low high F.family p δ rfl rfl ⟨i,o,u,h,rfl,rfl,rfl⟩

theorem orbit_rep {i o : Base} (u : Strip Pm i o) (h : OrbitOne low high rfl rfl u) :
    Represents low high (endKey Pm o.val) (endKey Pm i.val) u.polygonClass 1 := by
  rw [Strip.polygonClass_eq_signedSquareClass]
  exact h


end JainFirst.Unconditional.CompactChainMaps
