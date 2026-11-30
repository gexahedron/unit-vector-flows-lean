module

public import JainFirst.Floer.V5.Coefficients
public import JainFirst.Floer.V3.Cards.NormalizationPinned
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V5.Coefficients
import all JainFirst.Floer.V3.Cards.NormalizationPinned

/-!
# The completed character on hybrid classes

The existing tautological holonomy character is independent of the placement. Its sum
with the algebra-map image of the base character supplies the all-class equation and,
when universal winding vanishes on source classes, the prescribed source restriction.
-/

public noncomputable section

open CategoryTheory TauCeti

namespace JainFirst.Floer.V5

variable {V E : Type} [Fintype E] (G : Graph V E) (g : TorusPlacement E)

/-- The completion character is fixed by the base character and the universal winding. -/
def normalizationPinnedCharacter (roots : Dart E → Kˣ)
    (w : HybridClass (G := G) (g := g) →+ Additive Kˣ)
    (ν : HybridClass (G := G) (g := g) →+ (Dart E → ℤ)) :
    HybridClass (G := G) (g := g) →+ Additive (EquatorJacobian.Completion roots)ˣ :=
  ((Units.map (algebraMap K (EquatorJacobian.Completion roots)).toMonoidHom).toAdditive.comp
    w) + (V3.normalizationHolonomyCharacter roots).comp ν

/-- Vanishing on source classes discharges every clause of the pinned-weight card. -/
theorem PinnedWeights_holds (roots : Dart E → Kˣ)
    (w : HybridClass (G := G) (g := g) →+ Additive Kˣ)
    (ν : HybridClass (G := G) (g := g) →+ (Dart E → ℤ))
    (hν : ∀ B, ν (sourceClassMap G g B) = 0) :
    PinnedWeights G g roots w ν (normalizationPinnedCharacter G g roots w ν) := by
  refine ⟨hν, ?_, fun _ ↦ rfl⟩
  intro B
  change Units.map _ (Additive.toMul (w (sourceClassMap G g B))) *
    V3.tautologicalHolonomy roots (ν (sourceClassMap G g B)) = _
  rw [hν]
  simp [V3.tautologicalHolonomy]

end JainFirst.Floer.V5
