module

public import JainFirst.Unconditional.ContinuationRemovable.CylindricalLimitInputCore
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedSelectedCylinder
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! The selected cylindrical levels give genuine puncture-removal inputs
in the original real source. The central continuation and signed exact
autonomous ends retain their respective equations, labels and confinement
and keep the same selected maps, punctures and energy budget. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer StripCompactness EquationPassage ContinuationEndWindowPassage
  ContinuationCentralEquationPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "L" => Complex.equivRealProdCLM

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

/-- For the literal fixed selected cylindrical member, the already chosen
ordered levels satisfy the native removal inputs. The central confinement
is derived from the selected family's actual strip confinement. Its lower
trace moves, while the two end inputs use their exact constant labels. -/
theorem retained_cylindrical_ordered_puncture_removal_packets
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement F) {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : R2 → Target}
    (hCentral : OrderedCentralLevelOn u S.subsequence δc B Zc vc)
    (hBudget : OrderedNativeLevelEnergyBudget (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u S δe B χ vc) :
    OrderedPunctureRemovalPackets (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) Bret u S δe B χ Zc vc := by
  have hK := NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB
  have hConf (n : ℕ) : MapsTo (stripMap (u n).map) Floer.closedStrip Bret :=
    fun q _ ↦ K.uniform_confinement c (u n) (stripParameter q.1,chordParameter q.2)
  exact ordered_native_puncture_removal_packets (fun _ ↦ Aret)
    (fun positive ↦ Lret (if positive then chordFinish else chordStart))
    (fun _ ↦ Uret) (fun _ ↦ Bret) u S hK (fun _ ↦ hK) hConf hCentral hBudget

/-- Direct readout from the selected theorem's result: keep its original
subsequence, ordered centres, central map and residual statement, attaching
the charged native removal inputs without another extraction. -/
theorem retained_cylindrical_puncture_removal_inputs
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {δc δe B χ : ℝ}
    (hOrdered : OrderedNativeSelectedContinuationLevels (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u δc δe B χ) :
    ∃ (N : ℕ) (F : ContinuationCentreFamily
        (NativeChargedEscapingProfile (fun _ ↦ Aret)
          (fun positive ↦ Lret (if positive then chordFinish else chordStart))
          (fun _ ↦ Uret) (fun _ ↦ Bret) u δe B χ) N)
      (S : OrderedCentreRefinement F) (Zc : Finset ℂ) (vc : R2 → Target),
      (N : ℝ) * χ ≤ B ∧ OrderedCentralLevelOn u S.subsequence δc B Zc vc ∧
      OrderedPunctureRemovalPackets (fun _ ↦ Aret)
        (fun positive ↦ Lret (if positive then chordFinish else chordStart))
        (fun _ ↦ Uret) (fun _ ↦ Bret) Bret u S δe B χ Zc vc ∧
      ∀ V : Set R2, IsCompact V → V ⊆ Floer.closedStrip →
        ∀ a : ℕ → ℝ, (∀ i, Tendsto (fun n ↦ |a n - S.centre i n|) atTop atTop) →
          Tendsto (fun n ↦ continuationNativeWindowMass u V (S.subsequence n) (a n))
            atTop (𝓝 0) := by
  obtain ⟨N,F,S,Zc,vc,hCost,hCentral,hBudget,hResidual⟩ := hOrdered
  exact ⟨N,F,S,Zc,vc,hCost,hCentral,
    retained_cylindrical_ordered_puncture_removal_packets hQ W s p b K c u S hCentral hBudget,
    hResidual⟩

end RetainedCylinder

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.retained_cylindrical_ordered_puncture_removal_packets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.retained_cylindrical_ordered_puncture_removal_packets

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.retained_cylindrical_puncture_removal_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.retained_cylindrical_puncture_removal_inputs
