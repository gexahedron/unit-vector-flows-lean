module

public import JainFirst.Pairwise.TrineReversalFreeness
public import JainFirst.Floer.CompactStripShift
import all JainFirst.Floer.CompactStripShift
import all JainFirst.Floer.CompactLengthShiftCore
import all JainFirst.Pairwise.TrineAmbientAntipodal
import all JainFirst.Pairwise.TrineAmbientOtherCircle

/-!
# Freeness of the two commuting trine symmetries

The factor swap has no fixed point on the actual trine. The antipode and
the antipode followed by that swap have no fixed point anywhere in the
ambient product. The associated ordinary and reversed maps are never
longitudinal translates of the original compactified strip.

These are assertions about the actual maps and boundary labels. They do
not impose a symmetry on a Floer datum or assert equivariant transversality.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

local notation "Square" => (ChordInterval × ChordInterval)

/-- The two actual target involutions commute. -/
theorem swapLast_ambientAntipode (p : TrineProduct) :
    swapLast (ambientAntipode p) = ambientAntipode (swapLast p) := rfl

/-- Swapping the last two factors has no fixed point on the native trine. -/
theorem swapLast_ne_self_of_mem_globalTrine {p : TrineProduct} (hp : p ∈ globalTrine) :
    swapLast p ≠ p := by
  intro h
  have hlast : p.2.2 = p.2.1 := congrArg (fun z : TrineProduct ↦ z.2.1) h
  have hm := (trineMoment_eq_zero_iff p).mp ((trineMomentCoordinates_eq_zero_iff p).mp hp)
  rw [hlast] at hm
  have hfirst : (p.1 : Vec3) = -(2 : ℝ) • (p.2.1 : Vec3) := by
    ext i
    have hi := congrArg (fun z : Vec3 ↦ z i) hm
    change (p.1 : Vec3) i + ((p.2.1 : Vec3) i + (p.2.1 : Vec3) i) = 0 at hi
    change (p.1 : Vec3) i = -2 * (p.2.1 : Vec3) i
    linarith
  have hnorm := congrArg norm hfirst
  rw [norm_smul, mem_sphere_zero_iff_norm.mp p.1.property,
    mem_sphere_zero_iff_norm.mp p.2.1.property] at hnorm
  norm_num at hnorm

/-- The third nonidentity target involution also has no ambient fixed point. -/
theorem swapLast_ambientAntipode_ne_self (p : TrineProduct) :
    swapLast (ambientAntipode p) ≠ p := by
  intro h
  have hfirst : -p.1 = p.1 := congrArg (fun z : TrineProduct ↦ z.1) h
  apply ambientAntipode_ne_self (p.1, (p.1, p.1))
  simp only [ambientAntipode, hfirst]

/-- Their composition is itself an actual involution. -/
theorem swapLast_ambientAntipode_twice (p : TrineProduct) :
    swapLast (ambientAntipode (swapLast (ambientAntipode p))) = p := by
  rw [swapLast_ambientAntipode, swapLast_twice, ambientAntipode_twice]

private theorem fixedPointFree_reversal_not_translation
    (f : TrineProduct → TrineProduct) (hfree : ∀ p, f p ≠ p)
    (u : C(Square, TrineProduct)) :
    ¬ ∃ a : ℝ, ∀ (s : ℝ) (t : ChordInterval),
      f (u (stripParameter (-s), t)) = u (stripParameter (s + a), t) := by
  rintro ⟨a, ha⟩
  have h := ha (-a / 2) chordStart
  have he : -(-a / 2) = -a / 2 + a := by ring
  rw [he] at h
  exact hfree _ h

/-- Antipodal reversal is never a translate, already at the level of plain
compactified maps, without a datum-symmetry hypothesis. -/
theorem ambientAntipode_map_not_translation (u : C(Square, TrineProduct)) :
    ¬ ∃ a : ℝ, ∀ (s : ℝ) (t : ChordInterval),
      ambientAntipode (u (stripParameter (-s), t)) = u (stripParameter (s + a), t) :=
  fixedPointFree_reversal_not_translation ambientAntipode ambientAntipode_ne_self u

/-- The reversal composed with the factor swap is likewise never a translate. -/
theorem swapLast_ambientAntipode_map_not_translation (u : C(Square, TrineProduct)) :
    ¬ ∃ a : ℝ, ∀ (s : ℝ) (t : ChordInterval),
      swapLast (ambientAntipode (u (stripParameter (-s), t))) =
        u (stripParameter (s + a), t) :=
  fixedPointFree_reversal_not_translation (swapLast ∘ ambientAntipode)
    swapLast_ambientAntipode_ne_self u

/-- A compactified map with its incoming lower corner on the native trine
cannot be a translate of its ordinary factor swap. Translation fixes that
corner, and the factor swap has no fixed point there. -/
theorem swapLast_map_not_translation (u : C(Square, TrineProduct))
    (hlower : u (chordFinish, chordStart) ∈ globalTrine) :
    ¬ ∃ a : ℝ, ∀ (s : ℝ) (t : ChordInterval),
      swapLast (u (stripParameter s, t)) = u (stripParameter (s + a), t) := by
  rintro ⟨a, ha⟩
  let Pu : C(Square, TrineProduct) :=
    ⟨fun q ↦ swapLast (u q), swapLast.continuous.comp u.continuous⟩
  have hmap : Pu = compactStripShift a u :=
    compactStripMap_ext (fun s t ↦ (ha s t).trans (compactStripShift_finite a u s t).symm)
  have h := congrArg (fun v : C(Square, TrineProduct) ↦ v (chordFinish, chordStart)) hmap
  change swapLast (u (chordFinish, chordStart)) =
    u (JainFirst.Native.BlockG2.lengthShift a chordFinish, chordStart) at h
  rw [JainFirst.Native.BlockG2.lengthShift_finish] at h
  exact swapLast_ne_self_of_mem_globalTrine hlower h

/-- In particular, ordinary factor swapping never fixes the translation
class of any actual native strip, for arbitrary Floer data. -/
theorem swapLast_strip_not_translation {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) :
    ¬ ∃ a : ℝ, ∀ (s : ℝ) (t : ChordInterval),
      swapLast (u.map (stripParameter s, t)) = u.map (stripParameter (s + a), t) :=
  swapLast_map_not_translation u.map (u.atLower chordFinish)

end JainFirst.Pairwise.TrineAmbient
