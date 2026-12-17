module

public import JainFirst.Unconditional.ContinuationPreglueCloseness.EnergyExhaustion
public import JainFirst.Unconditional.ContinuationLimitUniqueness.Density

/-!
# Residual-window vanishing for the original continuation breaking readings

The actual central continuation strip stays untranslated.  The autonomous
component is read at the same supplied escaping centres.  Its original
closed-strip smooth reading and the exact endpoint equation give the
physical density readings used by energy exhaustion.  Both signs use the
original total energy, including the complete central component.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationPreglueCloseness

open Floer ContinuationCentralEquationPassage ContinuationLimitUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  {A : StripData form} {A₀ A₁ : Set M} {i o : HamiltonianChord A A₀ A₁}
  {centralInput centralOutput : C(ChordInterval, M)}

/-- The native energy statement uses the literal energies of the supplied
continuation and autonomous components, with no replaced energy functional. -/
theorem native_densityExhaustion_residualWindowMass
    (w : ℕ → ContinuationStrip D lower upper input output)
    (centre : ContinuationStrip D lower upper centralInput centralOutput)
    (u : Strip A i o) (a b : ℕ → ℝ)
    (ha : Tendsto (fun n ↦ |a n|) atTop atTop)
    (hb : Tendsto (fun n ↦ |b n|) atTop atTop)
    (hba : Tendsto (fun n ↦ |b n - a n|) atTop atTop)
    (hCentral : DensityReading w (fun _ ↦ 0) (continuationDensity D centre.map))
    (hEndpoint : DensityReading w a (stripDensity A u.map))
    (hEnergy : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (centre.energy + u.energy)))
    (W : Set Point) (hW : IsCompact W) (hWS : W ⊆ closedStrip) :
    Tendsto (fun n ↦ continuationNativeWindowMass w W n (b n)) atTop (𝓝 0) := by
  have hCmass : (∫ q in closedStrip, continuationDensity D centre.map q) = centre.energy :=
    integral_closedStrip_eq_openStrip _
  have hUmass : (∫ q in closedStrip, stripDensity A u.map q) = u.energy :=
    integral_closedStrip_eq_openStrip _
  exact densityExhaustion_residualWindowMass w a b ha hb hba
    (continuationDensity D centre.map) (stripDensity A u.map) hCentral hEndpoint
    (by simpa only [hCmass, hUmass] using hEnergy) W hW hWS

variable [FiniteDimensional ℝ E]

/-- Negative breaking: the original smooth readings and original total
energy give vanishing mass at every compact window escaping both retained
centres.  No finite-energy, neck-confinement or no-loss premise is added. -/
theorem negativeSmoothReading_residualWindowMass
    (hω : form.IsNondegenerate) {c : ℝ} (hExact : D.ExactOnStripData A (Iic c))
    (w : ℕ → ContinuationStrip D lower upper input output)
    (centre : ContinuationStrip D lower upper centralInput centralOutput)
    (u : Strip A i o) (a b : ℕ → ℝ) (ha : Tendsto a atTop atBot)
    (hCentral : SmoothReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) centre.map)
    (hEndpoint : SmoothReading (I := I) (fun n ↦ (w n).map) a u.map)
    (hEnergy : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (centre.energy + u.energy)))
    (W : Set Point) (hW : IsCompact W) (hWS : W ⊆ closedStrip)
    (hb : Tendsto (fun n ↦ |b n|) atTop atTop)
    (hba : Tendsto (fun n ↦ |b n - a n|) atTop atTop) :
    Tendsto (fun n ↦ continuationNativeWindowMass w W n (b n)) atTop (𝓝 0) := by
  have haAbs : Tendsto (fun n ↦ |a n|) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ neg_le_abs (a n)) (tendsto_neg_atBot_atTop.comp ha)
  exact native_densityExhaustion_residualWindowMass w centre u a b haAbs hb hba
    (central_densityReading hω w centre hCentral.firstJetReading)
    (negative_end_densityReading hω w u a hEndpoint.firstJetReading hExact ha)
    hEnergy W hW hWS

/-- Positive breaking: the same energy-exhaustion argument keeps the
original positive centres and the unchanged central continuation strip. -/
theorem positiveSmoothReading_residualWindowMass
    (hω : form.IsNondegenerate) {c : ℝ} (hExact : D.ExactOnStripData A (Ici c))
    (w : ℕ → ContinuationStrip D lower upper input output)
    (centre : ContinuationStrip D lower upper centralInput centralOutput)
    (u : Strip A i o) (a b : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (hCentral : SmoothReading (I := I) (fun n ↦ (w n).map) (fun _ ↦ 0) centre.map)
    (hEndpoint : SmoothReading (I := I) (fun n ↦ (w n).map) a u.map)
    (hEnergy : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (centre.energy + u.energy)))
    (W : Set Point) (hW : IsCompact W) (hWS : W ⊆ closedStrip)
    (hb : Tendsto (fun n ↦ |b n|) atTop atTop)
    (hba : Tendsto (fun n ↦ |b n - a n|) atTop atTop) :
    Tendsto (fun n ↦ continuationNativeWindowMass w W n (b n)) atTop (𝓝 0) := by
  have haAbs : Tendsto (fun n ↦ |a n|) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_abs_self (a n)) ha
  exact native_densityExhaustion_residualWindowMass w centre u a b haAbs hb hba
    (central_densityReading hω w centre hCentral.firstJetReading)
    (positive_end_densityReading hω w u a hEndpoint.firstJetReading hExact ha)
    hEnergy W hW hWS

end JainFirst.Unconditional.ContinuationPreglueCloseness
