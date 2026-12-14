module

public import JainFirst.Unconditional.FixedContinuationChain.CompactChain
public import JainFirst.Unconditional.FixedContinuationEnergy.CompactBound
public import JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation
public import JainFirst.Unconditional.ContinuationChordMatching.Compact
public import JainFirst.Floer.FixedTransitionLimit
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetEndpointContract
import all JainFirst.Floer.FixedHamiltonianContinuation
import all JainFirst.Unconditional.ContinuationChordEnds.Families
import all JainFirst.Floer.StripClassCore
import all JainFirst.SquareThomWinding
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.ContinuationEnds
import all JainFirst.Unconditional.FixedContinuationEnergy.SignedClass
import all JainFirst.Unconditional.ContinuationCollaredClass.TransverseCorrection

public import JainFirst.Validation.OriginalCompactMatchedCorrectionLimits
import all JainFirst.Validation.OriginalCompactFixedMatchedEnergy

/-! Remove the Hamiltonian correction before comparing areas on the same pair of branes. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open Bundle
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationFiniteness.CompactDebit

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.StripCompactness
open JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
  JainFirst.Unconditional.ContinuationCollaredClass
  JainFirst.Unconditional.FixedContinuationChain.Compact
  JainFirst.Unconditional.FixedContinuationEnergy
  JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.EquationPassage
  JainFirst.Unconditional.ContinuationRemovable

open scoped TauCeti.ComplexManifold

set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 4096

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E : Type} [Fintype E]
local notation "Target" => (Dart E → UnitSphere)
local notation "Form" => sphereProductForm (Dart E)
local notation "hForm" => sphereProductForm_isSymplectic (Dart E)
local notation "Model" => sphereProductModel (Dart E)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart E)

local instance ccCompactBasedCapsFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

open JainFirst.Unconditional.CompactHomotopyEquationPassage
open JainFirst.Unconditional.CompactHomotopyEquationPassage.CompactCorrection (correction)

def ExactEnds {D : Floer.ContinuationData Form} (Pm Pp : StripData Form)
    {L₀ L₁ : Set Target} {x y : C(ChordInterval,Target)}
    (w : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) x y) (δ : ℝ) : Prop :=
  ContinuationStripFullEndJets w δ ∧
  ∃ r, D.CylindricalEnds r (fun t z ↦ Pm.hamiltonian (t,z)) (fun t z ↦ Pp.hamiltonian (t,z))

theorem common_caps {L : Bool → Set Target}
    {A : PolygonClass (TopCat.of Target) L →ₗ[ℤ] ℝ}
    (ha : ReadsArea L Form A) {L₀ L₁ : Set Target} (hl : L false = L₀) (hh : L true = L₁) :
    ∃ c : C(ChordInterval,Target) → ℝ, ∀ {D : Floer.ContinuationData Form} {Pm Pp : StripData Form}
      (i : HamiltonianChord Pp L₀ L₁) (o : HamiltonianChord Pm L₀ L₁)
      (w : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val) {δ : ℝ},
      ExactEnds Pm Pp w δ →
      w.energy - correction w = A (signedSquareClass L false true w.map
        (fun s ↦ hl.symm.subset (w.atLower s)) (fun s ↦ hh.symm.subset (w.atUpper s))) +
        c i.val - c o.val := by
  subst L₀
  subst L₁
  refine ⟨fun x ↦ A (prism L x),?_⟩
  rintro D Pm Pp i o w δ ⟨hj,r,he⟩
  have hb := balance ha (Pm := Pm) (Pp := Pp) (i := i) (o := o) he w hj
  rw [CompactCorrection.balance w Pm Pp he,hb]
  unfold cost CompactCorrection.face CompactCorrection.curvature curvatureTerm
  ring

end JainFirst.Unconditional.FixedContinuationFiniteness.CompactDebit
