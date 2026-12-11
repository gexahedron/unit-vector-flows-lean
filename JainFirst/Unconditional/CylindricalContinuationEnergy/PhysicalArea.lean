module

public import JainFirst.Pairwise.HamiltonianImageContinuationClassArea

/-!
# Energy from the same capped physical windows

The physical full-width area already has the exact native continuation
limit, including its signed Hamiltonian and curvature correction.  If the
areas of the retained capped windows converge and their endpoint correction
vanishes, a lower bound for their actual collar areas gives the corresponding
energy bound.  No convergence of the collar areas is needed.

The geometric consumers derive the two cap limits from the same cap records
and their stabilized relative classes.  This file supplies only the analytic
limit step, with its input sequences explicit.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Unconditional.CylindricalContinuationEnergy

set_option autoImplicit false

/-- A bounded collar can be subtracted after the original capped-window
limit.  The cap correction and the physical area use the same cuts. -/
theorem physicalAreaLimit_le_of_capped_windows
    {physical collar capped : ℕ → ℝ} {A L B : ℝ}
    (hPhysical : Tendsto physical atTop (𝓝 L))
    (hCapped : Tendsto capped atTop (𝓝 A))
    (hCorrection : Tendsto (fun n ↦ capped n - (physical n + collar n))
      atTop (𝓝 0))
    (hCollar : ∀ n, -B ≤ collar n) :
    L ≤ A + B := by
  have hTogether : Tendsto (fun n ↦ physical n + collar n) atTop (𝓝 A) := by
    have hSum : (fun n ↦ physical n + collar n) =
        (fun n ↦ capped n - (capped n - (physical n + collar n))) := by
      funext n
      ring
    rw [hSum]
    simpa only [sub_zero] using hCapped.sub hCorrection
  apply le_of_tendsto_of_tendsto' hPhysical (hTogether.add_const B)
  intro n
  linarith [hCollar n]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : Floer.ContinuationData form}
  {lower upper : Floer.ChordInterval → Set M}
  {input output : C(Floer.ChordInterval, M)}

open Floer

/-- The native energy is bounded by the limiting area of the same capped
windows, the actual collar allowance and the signed analytic correction.
The full-window area limit is proved from the original Floer equation. -/
theorem energy_le_of_capped_windows
    (hω : form.IsNondegenerate)
    (u : ContinuationStrip D lower upper input output)
    {R : ℝ} {Hm Hp : ℝ → M → ℝ} (hEnds : D.CylindricalEnds R Hm Hp)
    (hHm : Continuous (uncurry Hm)) (hHp : Continuous (uncurry Hp))
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    {collar capped : ℕ → ℝ} {A B C : ℝ}
    (hCapped : Tendsto capped atTop (𝓝 A))
    (hCorrection : Tendsto (fun n ↦ capped n -
      ((∫ z in Icc (a n) (b n) ×ˢ Icc (0 : ℝ) 1,
        stripSymplecticAreaDensity form (stripMap u.map) z) + collar n))
      atTop (𝓝 0))
    (hCollar : ∀ n, -B ≤ collar n)
    (hAnalytic : continuationEndIntegral Hp input - continuationEndIntegral Hm output -
      (∫ z in openStrip, D.curvature z (stripMap u.map z)) ≤ C) :
    u.energy ≤ A + B + C := by
  have hPhysical := u.tendsto_integral_symplecticArea_full_windows_with_curvature
    hω hEnds hHm hHp ha hb
  have h := physicalAreaLimit_le_of_capped_windows hPhysical hCapped hCorrection hCollar
  linarith

end JainFirst.Unconditional.CylindricalContinuationEnergy
