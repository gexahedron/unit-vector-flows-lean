module

public import JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection
public import JainFirst.SquareThomWinding
import all JainFirst.SquareThomWinding

/-!
# The literal closed difference of the original collared strips

Matching the complete ordered chord paths and the two endpoint clock
values identifies the whole collar end paths.  This constructs the
closed labelled class needed by the geometric Maslov character.  No
single open strip class is assigned an absolute Maslov number.
-/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredMaslov

open Floer _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.GraphTrace
  _root_.JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)

variable {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {D D' : ContinuationData form}
  {lower upper lower' upper' : ChordInterval →
    Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {clock clock' : ChordInterval → ℝ}
  (hclock : Continuous clock) (hclock' : Continuous clock')
  (u : ContinuationStrip D lower upper input output)
  (v : ContinuationStrip D' lower' upper' input output)
  (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
  (U : Set (CobordismFixedBoundaryAmbient (ι → UnitSphere)))
  (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
  (hUpper : ∀ c, upper c = U)
  (hLower' : ∀ c, lower' c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock' c)) L)
  (hUpper' : ∀ c, upper' c = U)
  (hStart : clock chordStart = clock' chordStart)
  (hFinish : clock chordFinish = clock' chordFinish)

local notation "Labels" => stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U

include hStart hFinish in
/-- The original full exterior paths remain identical after adjoining
their literal collars; the paths need not be constant in the plane. -/
theorem actualCollaredSquare_end_paths_eq :
    (∀ t, actualCollaredSquare W hclock u L hLower (chordStart, t) =
      actualCollaredSquare W hclock' v L hLower' (chordStart, t)) ∧
    (∀ t, actualCollaredSquare W hclock u L hLower (chordFinish, t) =
      actualCollaredSquare W hclock' v L hLower' (chordFinish, t)) := by
  constructor
  · intro t
    rw [actualCollaredSquare_output, actualCollaredSquare_output, hStart]
  · intro t
    rw [actualCollaredSquare_input, actualCollaredSquare_input, hFinish]

/-- The actual full-product class on which the relative Maslov is
evaluated. The closedness proof is obtained from the two entire end
paths, without replacing them by their initial points. -/
def actualCollaredClosedDifference :
    (PolygonClass.boundary (X := TopCat.of M) Labels).ker :=
  closedSignedSquareDifference (X := TopCat.of M) Labels false true
    (actualCollaredSquare W hclock u L hLower)
    (actualCollaredSquare W hclock' v L hLower')
    (actualCollaredSquare_lower_mem W hclock u L hLower)
    (actualCollaredSquare_upper_mem W hclock u L U hLower hUpper)
    (actualCollaredSquare_lower_mem W hclock' v L hLower')
    (actualCollaredSquare_upper_mem W hclock' v L U hLower' hUpper')
    (actualCollaredSquare_end_paths_eq W hclock hclock' u v L hLower hLower' hStart hFinish).1
    (actualCollaredSquare_end_paths_eq W hclock hclock' u v L hLower hLower' hStart hFinish).2

/-- Readback in precisely the original class convention of the collar
and cap construction. This is the unflattened original collar. -/
@[simp] theorem actualCollaredClosedDifference_val :
    (actualCollaredClosedDifference W hclock hclock' u v L U
      hLower hUpper hLower' hUpper' hStart hFinish).val =
      actualCollaredClass W hclock u L U hLower hUpper -
        actualCollaredClass W hclock' v L U hLower' hUpper' := rfl

/-- The exact endpoint-correction chains cancel in the SAME closed
class, even when the two interior clocks and continuation data differ. -/
theorem actualSewnWholeClass_sub_eq_closedDifference :
    actualSewnWholeClass W hclock u L U hLower hUpper -
        actualSewnWholeClass W hclock' v L U hLower' hUpper' =
      (actualCollaredClosedDifference W hclock hclock' u v L U
        hLower hUpper hLower' hUpper' hStart hFinish).val := by
  rw [actualCollaredClosedDifference_val]
  exact actualSewnWholeClass_sub_eq_original_of_endClocks W hclock u L U hLower hUpper
    hclock' v hLower' hUpper' hStart hFinish

end JainFirst.Unconditional.ContinuationCollaredMaslov
