module

public import JainFirst.Pairwise.BalancedNativeStrips
public import JainFirst.Floer.SplitProductDataCore
public import JainFirst.Floer.HamiltonianStationaryStripCore

@[expose] public section

/-!
# Adding the four actual normal coordinates

This instantiates the repository's existing product and stationary-strip
constructors.  The lower normal space is `ℝ²`, the upper normal space is `iℝ²`,
and both normal maps are identically zero.  No product Floer theorem is assumed.
-/

noncomputable section

open Set TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Simplification15.BalancedNative

open Floer Simplification14

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Nondegeneracy of the actual constant standard form. -/
theorem planeForm_nondegenerate : planeForm.IsNondegenerate :=
  SymplecticForm.isNondegenerate_constSmooth _

/-- The imaginary axis in one normal complex coordinate. -/
def imaginaryAxis : Set Plane := {x | x.1 = 0}

/-- The stationary normal chord, with the distinct real and imaginary boundaries. -/
def normalChord : HamiltonianChord (stripData 0) realAxis imaginaryAxis :=
  ⟨(realChord 0 0 Real.sin_zero).val,
    (realChord 0 0 Real.sin_zero).property.1, rfl,
    (realChord 0 0 Real.sin_zero).property.2.2⟩

/-- The two normal complex directions carry the actual product data. -/
def normalData : StripData (planeForm.prod planeForm) :=
  SplitProduct.stripDataProduct (stripData 0) (stripData 0)

/-- The actual zero chord in all four normal coordinates. -/
def normalPairChord : HamiltonianChord normalData
    (realAxis ×ˢ realAxis) (imaginaryAxis ×ˢ imaginaryAxis) :=
  SplitProduct.chordPair (stripData 0) (stripData 0) normalData
    planeForm_nondegenerate planeForm_nondegenerate
    (SplitProduct.stripDataProduct_hamiltonian (stripData 0) (stripData 0))
    normalChord normalChord

/-- Actual stationary strip in the normal four-dimensional target. -/
def normalPairStrip : Strip normalData normalPairChord normalPairChord :=
  chordStationaryStrip normalData normalPairChord

/-- The normal directions contribute zero native energy. -/
theorem normalPairStrip_energy : normalPairStrip.energy = 0 :=
  chordStationaryStrip_energy normalData normalPairChord

/-- The complete six-dimensional local model, in the real angle cover. -/
def fullData (ε : ℝ) : StripData (planeForm.prod (planeForm.prod planeForm)) :=
  SplitProduct.stripDataProduct (stripData ε) normalData

/-- A critical real chord in the full model with all normal coordinates zero. -/
def fullChord (ε q : ℝ) (hq : Real.sin q = 0) :
    HamiltonianChord (fullData ε)
      (realAxis ×ˢ (realAxis ×ˢ realAxis))
      (realAxis ×ˢ (imaginaryAxis ×ˢ imaginaryAxis)) :=
  SplitProduct.chordPair (stripData ε) normalData (fullData ε)
    planeForm_nondegenerate (planeForm_nondegenerate.prod planeForm_nondegenerate)
    (SplitProduct.stripDataProduct_hamiltonian (stripData ε) normalData)
    (realChord ε q hq) normalPairChord

/-- The positive arc as an actual native strip in all six coordinates. -/
def positiveFullStrip (ε : ℝ) (hε : 0 < ε) :
    Strip (fullData ε) (fullChord ε Real.pi Real.sin_pi)
      (fullChord ε 0 Real.sin_zero) :=
  SplitProduct.stripPair (stripData ε) normalData (fullData ε)
    planeForm_nondegenerate (planeForm_nondegenerate.prod planeForm_nondegenerate)
    (SplitProduct.stripDataProduct_hamiltonian (stripData ε) normalData)
    (SplitProduct.stripDataProduct_structure (stripData ε) normalData)
    (positiveNativeStrip ε hε) normalPairStrip

/-- The negative arc as an actual native strip in all six coordinates. -/
def negativeFullStrip (ε : ℝ) (hε : 0 < ε) :
    Strip (fullData ε) (fullChord ε (-Real.pi) (by simp))
      (fullChord ε 0 Real.sin_zero) :=
  SplitProduct.stripPair (stripData ε) normalData (fullData ε)
    planeForm_nondegenerate (planeForm_nondegenerate.prod planeForm_nondegenerate)
    (SplitProduct.stripDataProduct_hamiltonian (stripData ε) normalData)
    (SplitProduct.stripDataProduct_structure (stripData ε) normalData)
    (negativeNativeStrip ε hε) normalPairStrip

/-- Both stationary normal directions are zero at every compactified point. -/
theorem normalPairStrip_map (z : ChordInterval × ChordInterval) :
    normalPairStrip.map z = ((0, 0), (0, 0)) := rfl

/-- Full positive solution, including the actual compactification. -/
theorem positiveFullStrip_map (ε : ℝ) (hε : 0 < ε)
    (z : ChordInterval × ChordInterval) :
    (positiveFullStrip ε hε).map z =
      (positiveCompactifiedMap ε hε z, ((0, 0), (0, 0))) := rfl

/-- Full negative solution, including the actual compactification. -/
theorem negativeFullStrip_map (ε : ℝ) (hε : 0 < ε)
    (z : ChordInterval × ChordInterval) :
    (negativeFullStrip ε hε).map z =
      (negativeCompactifiedMap ε hε z, ((0, 0), (0, 0))) := rfl

/-- The actual full-model positive energy is still exactly `2 ε`. -/
theorem positiveFullStrip_energy (ε : ℝ) (hε : 0 < ε) :
    (positiveFullStrip ε hε).energy = 2 * ε := by
  rw [positiveFullStrip, SplitProduct.stripPair_energy,
    positiveNativeStrip_energy, normalPairStrip_energy, add_zero]

/-- The actual full-model negative energy is still exactly `2 ε`. -/
theorem negativeFullStrip_energy (ε : ℝ) (hε : 0 < ε) :
    (negativeFullStrip ε hε).energy = 2 * ε := by
  rw [negativeFullStrip, SplitProduct.stripPair_energy,
    negativeNativeStrip_energy, normalPairStrip_energy, add_zero]

/-- Nonstationarity survives the actual stationary insertion. -/
theorem positiveFullStrip_nonstationary (ε : ℝ) (hε : 0 < ε) :
    (positiveFullStrip ε hε).Nonstationary := by
  obtain ⟨s, s', t, h⟩ := positiveNativeStrip_nonstationary ε hε
  refine ⟨s, s', t, fun he ↦ h ?_⟩
  exact congrArg Prod.fst he

/-- Nonstationarity survives the actual stationary insertion. -/
theorem negativeFullStrip_nonstationary (ε : ℝ) (hε : 0 < ε) :
    (negativeFullStrip ε hε).Nonstationary := by
  obtain ⟨s, s', t, h⟩ := negativeNativeStrip_nonstationary ε hε
  refine ⟨s, s', t, fun he ↦ h ?_⟩
  exact congrArg Prod.fst he

end JainFirst.Simplification15.BalancedNative
