module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphGauge

/-! The exact moving graph stays in a single compact set on every fixed
compact central source window, obtained from the retained physical
confinement by the actual inverse graph gauge. -/

@[expose] public noncomputable section

open Function Set Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)

def confinedGraphSet (A : Set R2) (K : Set M) : Set (R2 × M) :=
  (physicalGraphGauge W forward).symm '' (A ×ˢ K)

theorem confinedGraphSet_isCompact {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K) :
    IsCompact (confinedGraphSet W forward A K) :=
  (hA.prod hK).image (physicalGraphGauge W forward).symm.continuous

theorem straightenedSourceGraph_mapsTo_confined {u : C(ChordInterval × ChordInterval, M)}
    {A S : Set R2} {K : Set M} (hSA : S ⊆ A) (hS : S ⊆ closedStrip)
    (hu : MapsTo (stripMap u) S K) :
    MapsTo (straightenedSourceGraph W forward u) S (confinedGraphSet W forward A K) := by
  intro z hz
  refine ⟨(z,stripMap u z),⟨hSA hz,hu hz⟩,?_⟩
  rw [← physicalGraphGauge_recover W forward u (hS hz)]
  exact (physicalGraphGauge W forward).symm_apply_apply _

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.straightenedSourceGraph_mapsTo_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.straightenedSourceGraph_mapsTo_confined
