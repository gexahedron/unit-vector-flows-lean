module

public import JainFirst.Pairwise.TrineNativeClassArea
public import JainFirst.Pairwise.TrineNativeEnergyIdentity

/-!
# Area of the native class at the four prescribed trine chords

Every actual strip between two of the prescribed chords has the native
relative-class area supplied by the energy identity. At the downward endpoints
of either clean circle the Hamiltonian correction is exactly `2 * ε`.
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (D : StripData trineProductForm) (ε : ℝ)
  (hH : ∀ t x, D.hamiltonian (t, x) = globalHamiltonian ε x)

/-- The native relative-class area for every ordered pair of the four actual
prescribed chords. This is the area of `u.polygonClass`, with no additional
chart, convergence, index, or confinement hypotheses. -/
theorem prescribedStrip_nativeClassArea_any_ends
    (otherIn input otherOut output : Bool)
    (u : Strip D (prescribedArcChord D ε hH otherIn input)
      (prescribedArcChord D ε hH otherOut output)) :
    trineNativeClassArea u.polygonClass =
      u.energy - ((if input then ε else -ε) - (if output then ε else -ε)) := by
  have h := trineNativeClassArea_eq_energy_sub_hamiltonian u
    (prescribedArcChord_apply D ε hH otherOut output)
    (prescribedArcChord_apply D ε hH otherIn input)
  simpa only [prescribedArcChord_hamiltonianIntegral] using h

/-- For an actual strip from the upper to the lower prescribed endpoint of
either clean circle, its native relative class has area `u.energy - 2 * ε`. -/
theorem prescribedStrip_nativeClassArea (other : Bool)
    (u : Strip D (prescribedArcChord D ε hH other true)
      (prescribedArcChord D ε hH other false)) :
    trineNativeClassArea u.polygonClass = u.energy - 2 * ε := by
  simpa only [Bool.true_eq, ↓reduceIte, Bool.false_eq_true, sub_neg_eq_add, ← two_mul]
    using prescribedStrip_nativeClassArea_any_ends D ε hH other true other false u

/-- For two actual strips with the same prescribed ends, the native relative
class difference has area equal to their geometric energy difference. -/
theorem prescribedStrip_nativeClassArea_difference
    (otherIn input otherOut output : Bool)
    (u v : Strip D (prescribedArcChord D ε hH otherIn input)
      (prescribedArcChord D ε hH otherOut output)) :
    trineNativeClassArea (u.polygonClass - v.polygonClass) = u.energy - v.energy := by
  rw [map_sub, prescribedStrip_nativeClassArea_any_ends D ε hH otherIn input otherOut output u,
    prescribedStrip_nativeClassArea_any_ends D ε hH otherIn input otherOut output v]
  exact sub_sub_sub_cancel_right _ _ _

section GlobalData

variable (ε : ℝ)

/-- The four-chord identity on the particular global trine Floer datum. -/
theorem globalStrip_nativeClassArea_any_ends
    (otherIn input otherOut output : Bool)
    (u : Strip (globalData ε) (globalArcChord otherIn ε input)
      (globalArcChord otherOut ε output)) :
    trineNativeClassArea u.polygonClass =
      u.energy - ((if input then ε else -ε) - (if output then ε else -ε)) := by
  exact prescribedStrip_nativeClassArea_any_ends (globalData ε) ε
    (globalData_hamiltonian ε) otherIn input otherOut output u

/-- The actual global same-circle strip class has the exact downward correction. -/
theorem globalStrip_nativeClassArea (other : Bool)
    (u : Strip (globalData ε) (globalArcChord other ε true) (globalArcChord other ε false)) :
    trineNativeClassArea u.polygonClass = u.energy - 2 * ε := by
  exact prescribedStrip_nativeClassArea (globalData ε) ε (globalData_hamiltonian ε) other u

end GlobalData

end JainFirst.Pairwise.TrineAmbient
