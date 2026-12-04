module

public import JainFirst.Unconditional.EquationData.Translation

/-!
# Action `equation-convergence--physical-data` for every member of the class

`principalWindowDataConverges`: for every member `P` of `OrdinaryStageFamily G φ a F aL` and every
stage `s`, the pulled-back data of the same datum `P.data s` converge on every principal window (the
general `levelGaugeDataConverges` at `A := P.data s`).

`stripReadingDataConverges`: the two strip readings of the small-energy estimate for the constant
family of the same datum (the existing `stripLower_halfChartDataConvergeWithin_const`,
`stripUpper_halfChartDataConvergeWithin_const` at `P₀ := P.data s`).

Nothing about `P` beyond its datum is used: the statements hold for every strip datum, in particular
for the member that `mixed-regularity` will select inside the class.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.EquationData

open JainFirst.Floer JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

/-- **Action `equation-convergence--physical-data`.** Every member, every stage, every principal
window: the pulled-back data of `P.data s` converge to the data of `P.data s` on the limit domain. -/
theorem principalWindowDataConverges : PrincipalWindowDataConverges G φ a F aL :=
  fun P s ↦ levelGaugeDataConverges (P.data s)

/-- The two strip readings of the small-energy estimate, for the constant family of every stage
datum of every member. -/
theorem stripReadingDataConverges : StripReadingDataConverges G φ a F aL := fun P s U ↦
  ⟨stripLower_halfChartDataConvergeWithin_const
      (sphereProductForm_isSymplectic (Dart E)).isNondegenerate (P.data s) U,
    stripUpper_halfChartDataConvergeWithin_const
      (sphereProductForm_isSymplectic (Dart E)).isNondegenerate (P.data s) U⟩

end JainFirst.Unconditional.EquationData
