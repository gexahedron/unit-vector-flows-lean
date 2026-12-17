module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionGauge

/-! The graph of a moving-boundary continuation strip in the original tapered
shear. Its lower track becomes the fixed outgoing brane, while its upper
track remains literally the original one. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Idom" => 𝓘(ℝ, R2)

/-- Smooth extension of the original taper off the closed strip, agreeing
on the whole original source where the equation and both traces live. -/
def originalClockExtended (z : R2) : ℝ :=
  (1 - z.2) * movingBoundaryClock forward (stripParameter z.1)

theorem originalClockExtended_smooth :
    ContDiff ℝ ∞ (originalClockExtended forward) := by
  exact (contDiff_const.sub contDiff_snd).mul
    ((contDiff_movingBoundaryClock_stripParameter forward).comp contDiff_fst)

theorem originalClockExtended_on_strip {z : R2} (hz : z ∈ closedStrip) :
    originalClockExtended forward z =
      taperedGaugeClock forward (stripParameter z.1, chordParameter z.2) := by
  have ht := congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  change (1 - z.2) * _ = (1 - (chordParameter z.2).val) * _
  rw [ht]

/-- The exact moving fibre map, extended smoothly in the two base variables. -/
def physicalFibreMap (z : R2) (x : M) : M :=
  planarGaugeMotion W (originalClockExtended forward z) x

theorem physicalFibreMap_smooth :
    ContMDiff ((Idom).prod I) I ∞ (uncurry (physicalFibreMap (F := F) W forward)) :=
  (contMDiff_planarGaugeMotion W).comp
    (((originalClockExtended_smooth forward).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

/-- A graph read in the actual moving frame, with the same source and
confinement as the physical continuation solution. -/
def straightenedSourceGraph (u : C(ChordInterval × ChordInterval, M)) : R2 → R2 × M :=
  fun z ↦ (z, stripMap (planarGaugePullbackCenter W forward u) z)

theorem straightenedSourceGraph_smooth (u : C(ChordInterval × ChordInterval, M))
    (hu : ContMDiffOn Idom I ∞ (stripMap u) closedStrip) :
    ContMDiffOn Idom ((Idom).prod I) ∞ (straightenedSourceGraph W forward u) closedStrip :=
  contMDiff_id.contMDiffOn.prodMk (planarGaugePullbackCenter_smooth W forward u hu)

theorem straightenedSourceGraph_recover (u : C(ChordInterval × ChordInterval, M))
    {z : R2} (hz : z ∈ closedStrip) :
    physicalFibreMap W forward z ((straightenedSourceGraph W forward u) z).2 = stripMap u z := by
  change planarGaugeMotion W (originalClockExtended forward z)
      (planarGaugePullbackCenter W forward u (stripParameter z.1, chordParameter z.2)) = _
  rw [originalClockExtended_on_strip forward hz, planarGaugePullbackCenter_push]
  rfl

/-- Straightening in the graph target carries the lower physical track to
the one actual outgoing label (no change to its compact factor). -/
theorem straightenedSourceGraph_lower (u : C(ChordInterval × ChordInterval, M))
    (K : Set ((UnitSphere × UnitSphere) × (F → UnitSphere))) {z : R2} (hz : z.2 = 0)
    (htrack : u (stripParameter z.1, chordStart) ∈
      cobordismFixedBoundaryLower (movingProfile W forward (stripParameter z.1)) K) :
    straightenedSourceGraph W forward u z ∈
      {q : R2 | q.2 = 0} ×ˢ cobordismFixedBoundaryLower W.outgoingProfile K := by
  refine ⟨hz, ?_⟩
  have h0 : chordParameter 0 = chordStart := by apply Subtype.ext; simp [chordParameter]
  change planarGaugePullbackCenter W forward u (stripParameter z.1, chordParameter z.2) ∈ _
  rw [hz, h0]
  exact planarGaugePullbackCenter_lower W forward u (stripParameter z.1) K htrack

/-- The upper trace of the graph remains the literal physical upper trace. -/
theorem straightenedSourceGraph_upper (u : C(ChordInterval × ChordInterval, M))
    {L : Set M} {z : R2} (hz : z.2 = 1) (htrack : u (stripParameter z.1, chordFinish) ∈ L) :
    straightenedSourceGraph W forward u z ∈ {q : R2 | q.2 = 1} ×ˢ L := by
  refine ⟨hz, ?_⟩
  have h1 : chordParameter 1 = chordFinish := by apply Subtype.ext; simp [chordParameter]
  change planarGaugePullbackCenter W forward u (stripParameter z.1, chordParameter z.2) ∈ _
  rw [hz, h1, planarGaugePullbackCenter_upper]
  exact htrack

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.straightenedSourceGraph_recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.straightenedSourceGraph_recover
/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.straightenedSourceGraph_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.straightenedSourceGraph_lower
/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.straightenedSourceGraph_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.straightenedSourceGraph_upper
