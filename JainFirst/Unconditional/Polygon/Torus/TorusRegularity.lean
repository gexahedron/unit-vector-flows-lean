module

public import JainFirst.Unconditional.Polygon.Torus.ConstantDartGap

/-!
# `TorusStripRegularity` without hypotheses (gate2-torus3)

`torusStripRegularity G φ : TorusStripRegularity G φ`: every nonstationary strip of the four torus
pairs `pair₀ X Y` has a spatial chart at `δ⋆` whose literal linearization is onto. Assembled from
`torusStripRegularity_of_constantDarts_of_zeroSets` (Theorem A + decaying frames, gate2-torus /
gate2-torus2) with its two inputs proved here: `torusDartZeroSets` (G7) and
`torusConstantDartFrames` (G5c + G8).
-/

public noncomputable section

namespace JainFirst.Unconditional.Polygon.Torus

set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **`TorusStripRegularity G φ`, unconditionally.** -/
theorem torusStripRegularity : TorusStripRegularity G φ :=
  torusStripRegularity_of_constantDarts_of_zeroSets G φ
    (fun _ _ hX hY ↦ torusConstantDartFrames G φ hX hY)
    (fun X Y _ _ ↦ torusDartZeroSets G φ X Y)

end JainFirst.Unconditional.Polygon.Torus
