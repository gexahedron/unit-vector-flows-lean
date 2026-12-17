module

public import JainFirst.Pairwise.NativeTrineRegionalZeroEnergy
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Strips

/-!
# Literal native recovery of every original regional trine zero

The original completed zero has already supplied its whole physical equation,
closed-strip smoothness and finite original energy. Its native strip is now
constructed with exactly its compactified physical map, original full chord
paths and both brane edges. No inverse or inverse-bound premise on this zero,
new choice of zero, smaller source neighbourhood or later neck enters the
construction. Its geometric family remains the originally retained one.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) TrineProduct Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  {I : TrineHeightGluingInverseFamily L R ψ B}

/-- The native smooth finite-energy strip of this exact regional zero. -/
def TrineRegionalZeroData.nativeStrip {ℓ : ℝ}
    (C : TrineRegionalZeroData L R ψ B I ℓ) (hδ : 0 < δ) :
    Strip D input output where
  map := C.physicalMap
  atOutput := C.physicalMap_at_output
  atInput := C.physicalMap_at_input
  atLower := C.physicalMap_boundary hδ.le false
  atUpper := C.physicalMap_boundary hδ.le true
  smooth := C.smooth hδ
  equation := C.physicalMap_equation hδ
  finiteEnergy := C.finiteEnergy hδ

/-- Recovery is literal equality on the entire compactified square. -/
@[simp] theorem TrineRegionalZeroData.nativeStrip_map {ℓ : ℝ}
    (C : TrineRegionalZeroData L R ψ B I ℓ) (hδ : 0 < δ) :
    (C.nativeStrip hδ).map = C.physicalMap := rfl

/-- Every original regional zero has an actual native recovery, without
a smoothness, finite-energy or supplied-native-strip premise. -/
theorem TrineRegionalZeroData.exists_nativeStrip {ℓ : ℝ}
    (C : TrineRegionalZeroData L R ψ B I ℓ) (hδ : 0 < δ) :
    ∃ g : Strip D input output, g.map = C.physicalMap :=
  ⟨C.nativeStrip hδ, rfl⟩

/-- Any supplied native recovery with this same literal physical map is
the native strip constructed from the regional zero. -/
theorem TrineRegionalZeroData.nativeStrip_eq_of_map_eq {ℓ : ℝ}
    (C : TrineRegionalZeroData L R ψ B I ℓ) (hδ : 0 < δ)
    (g : Strip D input output) (hg : g.map = C.physicalMap) :
    C.nativeStrip hδ = g := by
  cases g
  cases hg
  rfl

end JainFirst.Pairwise.TrineAmbient
