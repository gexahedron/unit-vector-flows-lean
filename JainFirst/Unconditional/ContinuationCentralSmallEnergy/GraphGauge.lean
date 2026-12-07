module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.MovingGraph

/-! The actual tapered shear as a single smooth diffeomorphism of the
extended graph target over the unchanged source point. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Idom" => 𝓘(ℝ, R2)
local notation "Igraph" => ModelWithCorners.prod 𝓘(ℝ, R2) I

/-- Over the unchanged base point, push the straightened graph into the
physical graph by exactly the already prescribed tapered shear. -/
def physicalGraphGauge : (R2 × M) ≃ₘ^∞⟮Igraph, Igraph⟯ (R2 × M) where
  toFun p := (p.1, physicalFibreMap W forward p.1 p.2)
  invFun p := (p.1, planarGaugeMotion W (-originalClockExtended forward p.1) p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    change planarGaugeMotion W (-originalClockExtended forward p.1)
      (planarGaugeMotion W (originalClockExtended forward p.1) p.2) = p.2
    rw [planarGaugeMotion_add, neg_add_cancel, planarGaugeMotion_zero]
  right_inv p := by
    apply Prod.ext
    · rfl
    change planarGaugeMotion W (originalClockExtended forward p.1)
      (planarGaugeMotion W (-originalClockExtended forward p.1) p.2) = p.2
    rw [planarGaugeMotion_add, add_neg_cancel, planarGaugeMotion_zero]
  contMDiff_toFun := contMDiff_fst.prodMk (physicalFibreMap_smooth W forward)
  contMDiff_invFun := contMDiff_fst.prodMk ((contMDiff_planarGaugeMotion W).comp
    (((originalClockExtended_smooth forward).neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))

theorem physicalGraphGauge_recover (u : C(ChordInterval × ChordInterval, M))
    {z : R2} (hz : z ∈ closedStrip) :
    physicalGraphGauge W forward (straightenedSourceGraph W forward u z) = (z, stripMap u z) :=
  by
    apply Prod.ext
    · rfl
    · exact straightenedSourceGraph_recover W forward u hz

theorem physicalGraphGauge_first (p : R2 × M) :
    (physicalGraphGauge W forward p).1 = p.1 := rfl

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.physicalGraphGauge_recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.physicalGraphGauge_recover
