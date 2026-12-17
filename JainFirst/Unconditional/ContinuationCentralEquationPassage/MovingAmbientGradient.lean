module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphGradient
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.AmbientGraphReadback
import all JainFirst.StripCompactnessRescaling

/-! The inverse tapered gauge acts smoothly on the entire linear ambient
graph. This supplies compact-local first derivatives for the actual
straightened continuation graph without changing either boundary track. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalSelectedComparison
  StripCompactness ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (F → Vec3))
local notation "ι" => (cobordismFixedBoundary_fullAmbientInclusion F)
local notation "ιg" => (Prod.map (id : R2 → R2) (cobordismFixedBoundary_fullAmbientInclusion F))
local notation "L" => Complex.equivRealProdCLM

omit [Fintype F] in
/-- The actual inverse tapered shear on the physical linear ambient,
with the original source variables carried along unchanged. -/
def movingAmbientStraightening (q : R2 × Y) : R2 × Y :=
  (q.1, ((cylindricalTestComplexShear W.C W.H
    (-originalClockExtended forward q.1) q.2.1.1, q.2.1.2), q.2.2))

theorem movingAmbientStraightening_smooth :
    ContDiff ℝ ∞ (movingAmbientStraightening (F := F) W forward) := by
  have hC : ContDiff ℝ ∞ (fun q : R2 × Y ↦ -originalClockExtended forward q.1) :=
    ((originalClockExtended_smooth forward).comp contDiff_fst).neg
  have hP : ContDiff ℝ ∞ (fun q : R2 × Y ↦ q.2.1.1) := contDiff_snd.fst.fst
  have h := (contDiff_cylindricalTestComplexShear W.C W.H).comp (hC.prodMk hP)
  exact contDiff_fst.prodMk ((h.prodMk contDiff_snd.fst.snd).prodMk contDiff_snd.snd)

/-- The ambient formula is the literal embedding of the inverse graph gauge,
at every source point and every physical target point. -/
theorem movingAmbientStraightening_embed (z : R2) (x : M) :
    movingAmbientStraightening W forward (z, ι x) =
      ιg ((physicalGraphGauge W forward).symm (z,x)) := by
  have hInv : (physicalGraphGauge W forward).symm (z,x) =
      (z,planarGaugeMotion W (-originalClockExtended forward z) x) := by
    apply (physicalGraphGauge W forward).symm_apply_eq.2
    change (z,x) = (z,planarGaugeMotion W (originalClockExtended forward z)
      (planarGaugeMotion W (-originalClockExtended forward z) x))
    rw [planarGaugeMotion_add,add_neg_cancel,planarGaugeMotion_zero]
  rw [hInv]
  simp [movingAmbientStraightening, planarGaugeMotion,
    cobordismFixedBoundary_fullAmbientInclusion, cobordismFixedBoundary_sphereInclusion,
    cobordismFixedBoundary_sphereProductInclusion, Prod.map]

/-- On the original closed strip, the ambient forward operation is exactly
the embedded straightened native map, including both boundary lines. -/
theorem movingAmbientStraightening_native
    (u : C(ChordInterval × ChordInterval, M)) {z : R2} (hz : z ∈ Floer.closedStrip) :
    movingAmbientStraightening W forward (z, ι (stripMap u z)) =
      ιg (straightenedSourceGraph W forward u z) := by
  rw [movingAmbientStraightening_embed]
  rw [← physicalGraphGauge_recover W forward u hz]
  rw [Diffeomorph.symm_apply_apply]

/-- A compact-local physical first-derivative bound gives the corresponding
bound on the true straightened graph for either selected direction. -/
theorem moving_graph_compact_gradient
    {form : SmoothTwoForm I M} {D : ContinuationData form}
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    {K : Set M} (hK : IsCompact K)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (hConf : ∀ n, MapsTo (stripMap (u n).map) Floer.closedStrip K)
    {Q : Set ℂ} (hQ : IsCompact Q) (hQS : Q ⊆ complexStrip)
    (hGrad : ∃ B, ∀ n, ∀ q ∈ L '' Q,
      ‖fderivWithin ℝ (ι ∘ stripMap (u n).map) Floer.closedStrip q‖ ≤ B) :
    ∃ B, ∀ n, ∀ z ∈ Q, ‖fderivWithin ℝ
      (ιg ∘ straightenedSourceGraph W forward (u n).map ∘ L) complexStrip z‖ ≤ B := by
  obtain ⟨B,hB⟩ := embedded_graph_compact_gradient
    ((ι).contMDiff.of_le (by simp))
    ((movingAmbientStraightening_smooth W forward).of_le (by simp)) hK u hConf hQ hQS hGrad
  refine ⟨B,fun n z hz ↦ ?_⟩
  have heq : EqOn
      ((movingAmbientStraightening W forward ∘ fun q ↦ (q, ι (stripMap (u n).map q))) ∘ L)
      (ιg ∘ straightenedSourceGraph W forward (u n).map ∘ L) complexStrip := by
    intro w hw
    exact movingAmbientStraightening_native W forward (u n).map hw
  rw [← fderivWithin_congr heq (heq (hQS hz))]
  exact hB n z hz

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.movingAmbientStraightening_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.movingAmbientStraightening_smooth

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.movingAmbientStraightening_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.movingAmbientStraightening_native

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.moving_graph_compact_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.moving_graph_compact_gradient
