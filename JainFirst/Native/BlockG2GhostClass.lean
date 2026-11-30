module

public import JainFirst.Native.BlockGDiscCoordinates
public import JainFirst.Native.BlockC2Classes
import all JainFirst.Native.GluingConstantStrip
import all JainFirst.Native.BlockGDiscCoordinates
import all JainFirst.Floer.StripClass
import all JainFirst.Floer.Disc
import all TauCeti.Topology.Category.TopPair
import all Mathlib.Topology.Category.TopPair

/-!
# Integral classes of constant main components

The actual constant main strip has zero class in the full labelled mapping-cone
group, by SLC2's integral-class theorem. Thus every stationary bubble's class is
exactly its single labelled disc class, without a Maslov quotient. This module
consumes SLC2's theorem rather than repeating its cutting-prism proof.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Slice.Block

variable {t : ℝ} (p : Corner t)

/-- The actual constant main strip contributes zero in the integral labelled class group. -/
theorem constantStrip_polygonClass_eq_zero :
    (Gluing.constantStrip stripData stripData_hamiltonian p).polygonClass = 0 :=
  stationary_strip_polygonClass_zero _
    (Gluing.constantStrip_not_nonstationary stripData stripData_hamiltonian p)

local notation "B" => NativeInterface.ConstantStripBubble stripData stripData_hamiltonian p
  (potentialProductStructure (Fin 3)) (BlockG.lowerMaslov t) BlockG.upperMaslov

/-- The unique stationary main component of any actual bubble has integral class zero. -/
theorem stationaryBubbleMain_class_eq_zero (b : B) : b.1.val.polygonClass = 0 :=
  stationary_strip_polygonClass_zero b.1.val b.1.property

/-- The actual disc class, inserted on the bubble's retained boundary label. -/
def bubbleDiscClass (b : B) : BlockG.StripRelativeClass t :=
  match b.2 with
  | .inl u => PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (TiltedTorus.vertexTorus t) trine) false u.1.val
  | .inr u => PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere))
      (stripLabels (TiltedTorus.vertexTorus t) trine) true u.1.val

/-- A bubble's retained total class is precisely its actual disc class on its actual label. -/
theorem constantStripBubbleClass_eq_disc (b : B) :
    BlockG.constantStripBubbleClass p b = bubbleDiscClass p b := by
  rw [BlockG.constantStripBubbleClass, bubbleDiscClass,
    stationaryBubbleMain_class_eq_zero, zero_add]
  rfl

end JainFirst.Native.BlockG2
