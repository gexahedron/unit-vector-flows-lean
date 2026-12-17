module

public import JainFirst.Floer.V5_1.PinnedNorms
import all JainFirst.Floer.V5_1.PinnedNorms
import all JainFirst.Floer.V5_1.Geometry
import all JainFirst.Floer.V5_1.Native

/-!
# Energy control after introducing K

Compactness must use the curvature of K. With Tau Ceti's convention
omega(X_H,v) = dH(v), the density identity has area minus the integral of
partial_x K_y - partial_y K_x - omega(X_Kx,X_Ky), since K vanishes at the boundary.
The actual energy/class identity and its uniform estimate remain open analytic work.
The root requires a uniform bound for both energy and the absolute curvature integral
in the dimensions used for counts and gluing; it does not reuse the H=0 identity.
-/

public noncomputable section

open MeasureTheory TauCeti
open scoped BigOperators

namespace JainFirst.Floer.V5_1

open V5

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E))

/-- The actual sum of the perturbed disc energies of a tree. -/
def treeEnergy {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) : ℝ :=
  ∑ v, ∫ z in openDisc,
    (polygonData D K _ (X ∘ u.shape.position v) (u.domain v)).energyDensity
      (closedExtension (u.map v)) z

/-- The curvature cost summed over all actual components, before any class specialization. -/
def treeCurvatureCost {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) : ℝ :=
  ∑ v, ∫ z in openDisc,
    |hamiltonianCurvature K _ (X ∘ u.shape.position v) (u.domain v) z
      (closedExtension (u.map v) z)|

/-- Each curvature integral must be finite; total integrals alone do not certify this. -/
def TreeCurvatureIntegrable {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) : Prop :=
  ∀ v, IntegrableOn (fun z ↦
    |hamiltonianCurvature K _ (X ∘ u.shape.position v) (u.domain v) z
      (closedExtension (u.map v) z)|) openDisc

/-- Energy and curvature of a raw native configuration; pure flow has no disc energy. -/
def rawEnergyCost : ∀ n X, RawConfiguration (V := V) (E := E) n X → ℝ × ℝ
  | 0, _, u => (treeEnergy D K u, treeCurvatureCost K u)
  | 1, _, .inl u => (treeEnergy D K u, treeCurvatureCost K u)
  | 1, _, .inr _ => (0, 0)
  | _ + 2, _, u => (treeEnergy D K u, treeCurvatureCost K u)

/-- Curvature integrability of every component of the native configuration. -/
def RawCurvatureIntegrable : ∀ n X, RawConfiguration (V := V) (E := E) n X → Prop
  | 0, _, u => TreeCurvatureIntegrable K u
  | 1, _, .inl u => TreeCurvatureIntegrable K u
  | 1, _, .inr _ => True
  | _ + 2, _, u => TreeCurvatureIntegrable K u

/-- The exact uniform energy and curvature bounds needed by zero- and one-dimensional
native compactness. Derive them using the K-curvature energy identity and monotonicity. -/
def EnergyControl (A : NativeAnalyticData D K φ F) : Prop :=
  ∀ n X x z, ∃ C > (0 : ℝ),
    ∀ u : NativeConfiguration D K φ F (n + 1) X x z,
      GoodRepresentative D K φ F u →
      (quotientIndex D K φ F A u = 0 ∨ quotientIndex D K φ F A u = 1) →
      let r := rawConfiguration D K φ F (n + 1) X x z u
      RawCurvatureIntegrable K (n + 1) X r ∧
        |(rawEnergyCost D K (n + 1) X r).1| ≤ C ∧
        (rawEnergyCost D K (n + 1) X r).2 ≤ C

end JainFirst.Floer.V5_1
