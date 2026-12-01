module

public import JainFirst.Unconditional.Extraction.EnergyArea.SelectedArea
public import JainFirst.Unconditional.Extraction.EnergyArea.SelectedCurvatureCost
public import JainFirst.Unconditional.Extraction.EnergyArea.EndEnergyInterface

/-!
# The energy–area acceptance reduced to the class energy identity

With the uniform curvature cost of the selected geometry proved
(`selectedGeometry_uniformCurvatureCost`, Seidel §8g after (8.12) and §9i, Lemma 9.5), the
acceptance statement `EnergyAreaAcceptance G φ` of node `energy-area-bound` follows from the
class energy identity alone (Seidel (8.12), monotone form; McDuff–Salamon §8.1).

`energyAreaAcceptance_of_classEnergyIdentity` is an **intermediate result**: the hypothesis
`∀ a, ClassEnergyIdentity (Polygon.selectedGeometry G φ a) (selectedArea G φ)` (packages EA-2 and
EA-3) remains open.
-/

public noncomputable section

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false

open JainFirst.Floer

local notation "Λ" => V5.Native.HamiltonianSeedParameters

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **Reduction of the node to the class energy identity.** Intermediate result: the class
energy identity of the selected geometry is a hypothesis. -/
theorem energyAreaAcceptance_of_classEnergyIdentity
    (hE : ∀ a : Λ, ClassEnergyIdentity (Polygon.selectedGeometry G φ a) (selectedArea G φ)) :
    EnergyAreaAcceptance G φ :=
  energyAreaAcceptance_of_identity G φ (selectedGeometry_uniformCurvatureCost G φ) hE

/-- **Reduction of the node to EA-2 and EA-3.** Intermediate result: the integrated energy identity
with end terms (`EndEnergyIdentity`, EA-2) and the class area identity (`ClassAreaIdentity`, EA-3)
of the selected geometry are hypotheses. -/
theorem energyAreaAcceptance_of_end_area
    (h2 : ∀ a : Λ, EndEnergyIdentity (Polygon.selectedGeometry G φ a))
    (h3 : ∀ a : Λ, ClassAreaIdentity (Polygon.selectedGeometry G φ a) (selectedArea G φ)) :
    EnergyAreaAcceptance G φ :=
  energyAreaAcceptance_of_classEnergyIdentity G φ fun a ↦
    classEnergyIdentity_of_end_area _ (h2 a) (h3 a)

end JainFirst.Unconditional.Extraction.EnergyArea
