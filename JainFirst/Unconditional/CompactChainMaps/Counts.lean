module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Supply
public import JainFirst.Unconditional.CompactPhysicalCollar.Family
public import JainFirst.Unconditional.MovingChainMaps.Rays
public import JainFirst.Unconditional.ContinuationFiniteEnergy.Compact
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Compact
public import JainFirst.Unconditional.CompactChainMaps.Matrix
public import JainFirst.Unconditional.CompactChainMaps.Finite
public import JainFirst.Unconditional.CompactChainMaps.SelectedRay
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! The compact count on full chord spaces, invariant under the choice of finite enumerations. -/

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

local instance ccCountsFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

open MovingChainMaps ContinuationFiniteEnergy ContinuationSmoothRecovery CompactPhysicalCollar
  ContinuationBreakingPreglue ContinuationBreakingValueUniqueness ContinuationPhysicalPhase
  ContinuationEquationContinuity JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
  JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
  JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

set_option synthInstance.maxSize 2000

local notation "In" => HamiltonianChord Pp L₀ L₁
local notation "Out" => HamiltonianChord Pm L₀ L₁
local notation "Fib" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (Dart E → Vec3)
local notation "Feat" => (ℝ × CobordismFixedBoundaryFeatures Fib Amb)
local notation "Jet₁" => (Feat × (Point →L[ℝ] Feat))
local notation "Incl" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
attribute [local instance] assemblyJetProper

local instance ccCountsMat : FiniteDimensional ℝ (Fib →L[ℝ] Amb) :=
  ContinuousLinearMap.finiteDimensional
local instance ccCountsJet : ProperSpace Jet₁ := by
  let _ : FiniteDimensional ℝ Feat := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feat) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet₁

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

open MovingTotalHomotopy CategoryTheory

local notation "atOrbit" f:max => (fun q ↦ f (rep q).val.polygonClass)
local notation "atRigid" f:max => (fun u ↦ f u.val.polygonClass)
variable {k : Type} [Field k] [CharP k 2]

def ChainCount (low high : BraneData IX X) (L₀ L₁ : Set X)
    (F : CompactContinuationFamily (E := E) Pm Pp) (p : HilbertParameters)
    (δ : ℝ) (f : ↥(PolygonClass (TopCat.of X) (stripLabels L₀ L₁)) → k) : Prop :=
  let I₀ := HamiltonianChord Pp L₀ L₁
  let O₀ := HamiltonianChord Pm L₀ L₁
  let D₀ := fun i o : I₀ ↦ SplitProduct.IsolatedStrip i o
  let D₁ := fun i o : O₀ ↦ SplitProduct.IsolatedStrip i o
  let A₀ := Rigid (Z := Jet₁) low high F p δ L₀ L₁
  Finite I₀ ∧ Finite O₀ ∧
  (∀ i o, Finite (D₀ i o)) ∧ (∀ i o, Finite (D₁ i o)) ∧
  (∀ i o, Finite (A₀ i o)) ∧
  ∀ [Fintype I₀] [Fintype O₀]
    [∀ i o, Fintype (D₀ i o)] [∀ i o, Fintype (D₁ i o)]
    [∀ i o, Fintype (A₀ i o)] (x : I₀ → k),
    (count A₀ (atRigid f)).mulVecLin ((count D₀ (atOrbit f)).mulVecLin x) =
      (count D₁ (atOrbit f)).mulVecLin ((count A₀ (atRigid f)).mulVecLin x)

def OrbitFinite (P : StripData σ) (L₀ L₁ : Set X) : Prop :=
  ∀ i o : HamiltonianChord P L₀ L₁, Finite (SplitProduct.IsolatedStrip i o)

variable [Nonempty (Dart E)] [SimplyConnectedSpace (Dart E → UnitSphere)]

theorem forward_count (ht : Transverse R.transverse.low R.transverse.high R.base)
    (hs : Supplied R δ) (hδ : 0 < δ) (h : Simultaneous R δ)
    (hr : EndRegular R δ) (hm : EndRegular (swap R ht) δ)
    (fr : OrbitFinite R.base R.lower R.upper) (fm : OrbitFinite R.middle R.lower R.upper)
    (cl : Calibrated R.transverse.low) (ch : Calibrated R.transverse.high)
    (el : EvenWinding R.transverse.low) (eh : EvenWinding R.transverse.high)
    (f : ↥(PolygonClass (TopCat.of X) (stripLabels R.lower R.upper)) → k)
    (hf : ∀ a b, f (a + b) = f a * f b) :
    ChainCount R.transverse.low R.transverse.high R.lower R.upper R.forward R.bf δ f := by
  have d := frame_data hs ht
  have hI := indexed_of_direction h.1
  have hn : EndReadings R.transverse.low R.transverse.high R.lower R.upper R.base δ :=
    readings hs hr
  have hp : EndReadings R.transverse.low R.transverse.high R.lower R.upper R.middle δ :=
    readings (supplied_swap hs ht) hm
  have htay := forward_rays ht hs hδ h hr hm
  refine ⟨hs.2.2.2.2,hs.2.2.1.2,fm,fr,?_,?_⟩
  · exact finite_member d cl ch hs.2.2.1.1 hs.2.2.2.1 hI hn hp
  intro _ _ _ _ _ x
  exact fixed_matrix d cl ch hs.2.2.1.1 hs.2.2.2.1 hI hn hp el eh
    (hl := R.transverse.low_support) (hh := R.transverse.high_support)
    (fun u hu ↦ (orbit_reading hs hr u hu).2.2)
    (fun u hu ↦ (orbit_reading (supplied_swap hs ht) hm u hu).2.2) htay f hf x

theorem both_counts (ht : Transverse R.transverse.low R.transverse.high R.base)
    (hs : Supplied R δ) (hδ : 0 < δ) (h : Simultaneous R δ)
    (hr : EndRegular R δ) (hm : EndRegular (swap R ht) δ)
    (fr : OrbitFinite R.base R.lower R.upper) (fm : OrbitFinite R.middle R.lower R.upper)
    (cl : Calibrated R.transverse.low) (ch : Calibrated R.transverse.high)
    (el : EvenWinding R.transverse.low) (eh : EvenWinding R.transverse.high)
    (f : ↥(PolygonClass (TopCat.of X) (stripLabels R.lower R.upper)) → k)
    (hf : ∀ a b, f (a + b) = f a * f b) :
    ChainCount R.transverse.low R.transverse.high R.lower R.upper R.forward R.bf δ f ∧
    ChainCount R.transverse.low R.transverse.high R.lower R.upper R.reverse R.br δ f :=
  ⟨forward_count ht hs hδ h hr hm fr fm cl ch el eh f hf,
   forward_count (R := swap R ht) R.transverse.nondegenerate (supplied_swap hs ht) hδ (simultaneous_swap ht h)
     hm hr fm fr cl ch el eh f hf⟩


end JainFirst.Unconditional.CompactChainMaps
