module

public import JainFirst.Pairwise.NativeContinuationEndpointActualSewing
public import JainFirst.Pairwise.NativeSelectedContinuationSectionGauge

/-!
# The literal fold of the original moving collar

The first half of the actual unflattened collar is precisely the added
native lower graph band; the second half reads the original strip with
no shear. This is a pointwise readback on the whole closed square,
including both complete original ends and the transverse seam.
-/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer GraphTrace

set_option autoImplicit false

/-- The original strip coordinate after folding the lower half to its
original bottom edge. -/
def literalPrismFoldChord (t : ChordInterval) : ChordInterval :=
  chordParameter (max (2 * (t : ℝ) - 1) 0)

/-- The applied portion of the exact original inverse gauge. -/
def literalPrismFoldShear (t : ChordInterval) : ℝ :=
  max (1 - 2 * (t : ℝ)) 0

/-- The shear is a unit-interval coordinate for the common labelled prism. -/
theorem literalPrismFoldShear_mem (t : ChordInterval) :
    literalPrismFoldShear t ∈ Icc (0 : ℝ) 1 := by
  unfold literalPrismFoldShear
  refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
  linarith [t.property.1]

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

variable {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {D : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (ι → UnitSphere))}

/-- The literal old A1 is the common folded source read by the very same
physical strip and moving clock. It is not the tapered centre and is
not the flattened window used for smooth radial caps. -/
theorem actualCollaredSquare_eq_literalPrismFold
    {clock : ChordInterval → ℝ} (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (c t : ChordInterval) :
    actualCollaredSquare W hclock u L hlower (c, t) =
      planarGaugeMotion W (-(literalPrismFoldShear t * clock c))
        (u.map (c, literalPrismFoldChord t)) := by
  rw [actualCollaredSquare_eq_endpointSewnPath W hclock u L hlower c t]
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · have hq : 2 * (t : ℝ) - 1 ≤ 0 := by linarith
    have hr : 0 ≤ 1 - 2 * (t : ℝ) := by linarith
    have hzero : chordParameter (0 : ℝ) = chordStart := by
      simp only [chordParameter, projIcc_left]
    simp only [endpointSewnPath, ite_eq_left ht, endpointShearedPath,
      literalPrismFoldChord, literalPrismFoldShear, max_eq_right hq, max_eq_left hr, hzero]
  · have ht' : 1 / 2 < (t : ℝ) := lt_of_not_ge ht
    have hq : 0 ≤ 2 * (t : ℝ) - 1 := by linarith
    have hr : 1 - 2 * (t : ℝ) ≤ 0 := by linarith
    simp only [endpointSewnPath, ite_eq_right ht, literalPrismFoldChord,
      literalPrismFoldShear, max_eq_left hq, max_eq_right hr, zero_mul, neg_zero,
      planarGaugeMotion_zero]

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredSquare_eq_literalPrismFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualCollaredSquare_eq_literalPrismFold

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
