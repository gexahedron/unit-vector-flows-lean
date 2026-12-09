module

public import JainFirst.Pairwise.BalancedNativeData
public import JainFirst.Pairwise.BalancedCompactifiedArcs

@[expose] public section

/-!
# Actual native Floer strips for the lifted balanced model

The maps below inhabit the repository's original `Floer.Strip` type.  Their
Hamiltonian chords, compactified square, boundary conditions, manifold CR
equation, finite native energy, and nonstationarity are all proved here.
The target is the real coordinate cover of the cylinder; descending the angle
and composing an ambient sphere chart are distinct geometric operations.
-/

noncomputable section

open Set MeasureTheory TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Simplification15.BalancedNative

open Floer Simplification14

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The native area density of the positive compactified arc. -/
theorem positiveNativeDensity (ε : ℝ) (hε : 0 < ε) (z : Plane) :
    stripDensity (stripData ε) (positiveCompactifiedMap ε hε) z =
      gradientEnergyDensity ε z.1 := by
  unfold stripDensity stripTimeDerivative
  simp only [stripMap_positiveCompactifiedMap, nativePlaneDerivative_eq,
    (positiveGradientStrip_partials ε z).1, (positiveGradientStrip_partials ε z).2,
    stripData_hamiltonian, nativeBalancedVectorField, planeForm_apply]
  change (ε / Real.cosh (ε * z.1)) *
      (0 - (-ε * Real.sin (positiveGradientAngle ε z.1) * Real.cos 0)) -
      0 * (0 - ε * Real.cos (positiveGradientAngle ε z.1) * Real.sin 0) =
    (ε / Real.cosh (ε * z.1)) ^ 2
  simp [sin_positiveGradientAngle]
  ring

/-- The native area density of the negative compactified arc. -/
theorem negativeNativeDensity (ε : ℝ) (hε : 0 < ε) (z : Plane) :
    stripDensity (stripData ε) (negativeCompactifiedMap ε hε) z =
      gradientEnergyDensity ε z.1 := by
  unfold stripDensity stripTimeDerivative
  simp only [stripMap_negativeCompactifiedMap, nativePlaneDerivative_eq,
    (negativeGradientStrip_partials ε z).1, (negativeGradientStrip_partials ε z).2,
    stripData_hamiltonian, nativeBalancedVectorField, planeForm_apply]
  change (-(ε / Real.cosh (ε * z.1))) *
      (0 - (-ε * Real.sin (negativeGradientAngle ε z.1) * Real.cos 0)) -
      0 * (0 - ε * Real.cos (negativeGradientAngle ε z.1) * Real.sin 0) =
    (ε / Real.cosh (ε * z.1)) ^ 2
  simp [negativeGradientAngle, sin_positiveGradientAngle]
  ring

/-- The positive arc as an actual native Floer strip from `π` to `0`. -/
def positiveNativeStrip (ε : ℝ) (hε : 0 < ε) :
    Strip (stripData ε) (realChord ε Real.pi Real.sin_pi)
      (realChord ε 0 Real.sin_zero) where
  map := positiveCompactifiedMap ε hε
  atOutput t := positiveCompactifiedMap_start ε hε t
  atInput t := positiveCompactifiedMap_finish ε hε t
  atLower s := positiveCompactifiedMap_snd ε hε s chordStart
  atUpper s := positiveCompactifiedMap_snd ε hε s chordFinish
  smooth := by
    rw [stripMap_positiveCompactifiedMap]
    exact (contMDiff_iff_contDiff.mpr (contDiff_positiveGradientStrip ε)).contMDiffOn
  equation z _ := by
    rw [nativeStripResidual_eq, stripMap_positiveCompactifiedMap]
    exact positiveGradientStrip_equation ε z
  finiteEnergy := by
    rw [funext (positiveNativeDensity ε hε)]
    exact integrable_stripGradientEnergy hε.le

/-- The negative arc as an actual native Floer strip from `-π` to `0`. -/
def negativeNativeStrip (ε : ℝ) (hε : 0 < ε) :
    Strip (stripData ε) (realChord ε (-Real.pi) (by simp))
      (realChord ε 0 Real.sin_zero) where
  map := negativeCompactifiedMap ε hε
  atOutput t := negativeCompactifiedMap_start ε hε t
  atInput t := negativeCompactifiedMap_finish ε hε t
  atLower s := negativeCompactifiedMap_snd ε hε s chordStart
  atUpper s := negativeCompactifiedMap_snd ε hε s chordFinish
  smooth := by
    rw [stripMap_negativeCompactifiedMap]
    exact (contMDiff_iff_contDiff.mpr (contDiff_negativeGradientStrip ε)).contMDiffOn
  equation z _ := by
    rw [nativeStripResidual_eq, stripMap_negativeCompactifiedMap]
    exact negativeGradientStrip_equation ε z
  finiteEnergy := by
    rw [funext (negativeNativeDensity ε hε)]
    exact integrable_stripGradientEnergy hε.le

/-- The positive strip's energy is the native integral, exactly `2 ε`. -/
theorem positiveNativeStrip_energy (ε : ℝ) (hε : 0 < ε) :
    (positiveNativeStrip ε hε).energy = 2 * ε := by
  change (∫ z in openStrip, stripDensity (stripData ε) (positiveCompactifiedMap ε hε) z) = _
  simpa only [positiveNativeDensity] using integral_stripGradientEnergy hε

/-- The negative strip has the same exact native energy. -/
theorem negativeNativeStrip_energy (ε : ℝ) (hε : 0 < ε) :
    (negativeNativeStrip ε hε).energy = 2 * ε := by
  change (∫ z in openStrip, stripDensity (stripData ε) (negativeCompactifiedMap ε hε) z) = _
  simpa only [negativeNativeDensity] using integral_stripGradientEnergy hε

/-- The positive solution is nonstationary in the actual native definition. -/
theorem positiveNativeStrip_nonstationary (ε : ℝ) (hε : 0 < ε) :
    (positiveNativeStrip ε hε).Nonstationary := by
  refine ⟨0, 1, chordStart, ?_⟩
  change positiveCompactifiedMap ε hε (stripParameter 0, chordStart) ≠
    positiveCompactifiedMap ε hε (stripParameter 1, chordStart)
  rw [positiveCompactifiedMap_finite, positiveCompactifiedMap_finite]
  intro h
  exact ((positiveGradientAngle_strictMono hε) (by norm_num : (0 : ℝ) < 1)).ne
    (congrArg Prod.fst h)

/-- The negative solution is nonstationary in the actual native definition. -/
theorem negativeNativeStrip_nonstationary (ε : ℝ) (hε : 0 < ε) :
    (negativeNativeStrip ε hε).Nonstationary := by
  refine ⟨0, 1, chordStart, ?_⟩
  change negativeCompactifiedMap ε hε (stripParameter 0, chordStart) ≠
    negativeCompactifiedMap ε hε (stripParameter 1, chordStart)
  rw [negativeCompactifiedMap_finite, negativeCompactifiedMap_finite]
  intro h
  have he := congrArg Prod.fst h
  exact ((positiveGradientAngle_strictMono hε) (by norm_num : (0 : ℝ) < 1)).ne
    (neg_injective he)

end JainFirst.Simplification15.BalancedNative
