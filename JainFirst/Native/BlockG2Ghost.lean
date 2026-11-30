module

public import JainFirst.Native.BlockG2Translation
import all JainFirst.Native.BlockGDiscCoordinates
import all JainFirst.Native.GluingConstantStrip
import all JainFirst.Floer.Strip

/-!
# The marked constant-strip ghost in the vertex block

Every actual nodal configuration retains its boundary label. Its attaching point
on the main strip can be translated to length zero in exactly one way. The point
is distinct from both ends, giving the three special boundary points of the
constant main component. These are source stabilization results, not smoothing
or evaluation-operator regularity statements.
-/

public noncomputable section

open Filter Function Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false

private theorem stripParameter_eq_midpoint_iff (s : ℝ) :
    stripParameter s = stripParameter 0 ↔ s = 0 := by
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    have hd : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
    change (1 + s / Real.sqrt (1 + s ^ 2)) / 2 =
      (1 + (0 : ℝ) / Real.sqrt (1 + 0 ^ 2)) / 2 at hv
    norm_num at hv
    exact hv.resolve_right hd.ne'
  · rintro rfl
    rfl

/-- A marked native boundary point has a unique real translation taking it to length zero. -/
theorem exists_unique_node_translation (s : ℝ) :
    ∃! a : ℝ, lengthShift a (stripParameter s) = stripParameter 0 := by
  refine ⟨-s, by simp, ?_⟩
  intro a ha
  have h := (stripParameter_eq_midpoint_iff (s + a)).mp
    ((lengthShift_stripParameter a s).symm.trans ha)
  linarith

open Slice.Block

variable {t : ℝ} (p : Corner t)

local notation "B" => NativeInterface.ConstantStripBubble stripData stripData_hamiltonian p
  (potentialProductStructure (Fin 3)) (BlockG.lowerMaslov t) BlockG.upperMaslov

/-- The actual label of the boundary point where a bubble attaches to the constant strip. -/
def bubbleBoundary (b : B) : ChordInterval :=
  match b.2 with
  | .inl _ => chordStart
  | .inr _ => chordFinish

/-- The attaching point in the actual native compactified main strip at a finite length. -/
def ghostNode (b : B) (s : ℝ) : ChordInterval × ChordInterval :=
  (stripParameter s, bubbleBoundary p b)

/-- The marked node matches the actual constant main strip at the prescribed corner. -/
theorem ghostNode_evaluation (b : B) (s : ℝ) :
    b.1.val.map (ghostNode p b s) = p.val := by
  rw [Gluing.stationary_strip_map stripData stripData_hamiltonian b.1.val b.1.property]
  rfl

/-- The attaching point at length zero differs from the output puncture. -/
theorem ghostNode_ne_output (b : B) :
    (ghostNode p b 0).1 ≠ chordStart := by
  intro h
  have hv := congrArg Subtype.val h
  norm_num [ghostNode, stripParameter] at hv

/-- The attaching point at length zero differs from the input puncture. -/
theorem ghostNode_ne_input (b : B) :
    (ghostNode p b 0).1 ≠ chordFinish := by
  intro h
  have hv := congrArg Subtype.val h
  norm_num [ghostNode, stripParameter] at hv

/-- Source stabilization preserves the actual bubble boundary label and is unique modulo
the native longitudinal translations. Both chord punctures remain fixed by `lengthShift`. -/
theorem ghost_stabilization (b : B) (s : ℝ) :
    ∃! a : ℝ,
      (lengthShift a (ghostNode p b s).1, (ghostNode p b s).2) = ghostNode p b 0 := by
  obtain ⟨a, ha, hu⟩ := exists_unique_node_translation s
  refine ⟨a, Prod.ext ha rfl, fun c hc ↦ hu c ?_⟩
  exact congrArg Prod.fst hc

end JainFirst.Native.BlockG2
