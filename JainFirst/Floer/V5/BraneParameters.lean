module

public import JainFirst.Floer.V4.Cards.Generators2Branes
public import TauCeti.Geometry.Manifold.Morse.Generic.Basic
public import TauCeti.Geometry.Manifold.IsManifold.Pi
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.TrineLagrangian

/-!
# Compact parameter manifolds used by the hybrid Morse generators

The checked V4 parameter maps and their ranges are reused. This small adapter avoids
importing the unfinished immersion proofs in `Generators2Parameters`. No immersion or
generic flow-tree theorem is asserted here.
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V5

variable {V E : Type} [Fintype V] [Fintype E]

/-- The three compact parameter manifolds of the graph branes. -/
abbrev braneSpace (V E : Type) : V2.Label → Type
  | .vertex => V → TrineLevel
  | .edge => E → UnitSphere
  | .torus => Dart E → Circle

/-- Their product normed model spaces. -/
abbrev braneModelSpace (V E : Type) : V2.Label → Type
  | .vertex => V → Fin 3 → ℝ
  | .edge => E → EuclideanSpace ℝ (Fin 2)
  | .torus => Dart E → EuclideanSpace ℝ (Fin 1)

/-- The models have their concrete product norms. -/
instance (X : V2.Label) : NormedAddCommGroup (braneModelSpace V E X) := by
  cases X <;> dsimp [braneModelSpace] <;> infer_instance

/-- The parameter models are real vector spaces. -/
instance (X : V2.Label) : NormedSpace ℝ (braneModelSpace V E X) := by
  cases X <;> dsimp [braneModelSpace] <;> infer_instance

/-- The actual product topology, before introducing Morse data. -/
instance (X : V2.Label) : TopologicalSpace (braneSpace V E X) := by
  cases X <;> dsimp [braneSpace] <;> infer_instance

/-- The parameter manifolds are Hausdorff. -/
instance (X : V2.Label) : T2Space (braneSpace V E X) := by
  cases X <;> dsimp [braneSpace] <;> infer_instance

/-- Every parameter manifold is compact, including empty products. -/
instance (X : V2.Label) : CompactSpace (braneSpace V E X) := by
  cases X <;> dsimp [braneSpace] <;> infer_instance

/-- The actual product atlases. -/
abbrev braneChartSpace (V E : Type) : V2.Label → Type
  | .vertex => ModelPi (fun _ : V ↦ Fin 3 → ℝ)
  | .edge => ModelPi (fun _ : E ↦ EuclideanSpace ℝ (Fin 2))
  | .torus => ModelPi (fun _ : Dart E ↦ EuclideanSpace ℝ (Fin 1))

/-- The tagged product chart types carry their usual topology. -/
instance (X : V2.Label) : TopologicalSpace (braneChartSpace V E X) := by
  cases X <;> dsimp [braneChartSpace] <;> infer_instance

/-- The parameter atlas uses Mathlib's tagged product chart type. -/
instance (X : V2.Label) : ChartedSpace (braneChartSpace V E X) (braneSpace V E X) := by
  cases X <;> dsimp [braneChartSpace, braneSpace] <;> infer_instance


/-- Smooth product models on the three actual parameter manifolds. -/
abbrev braneModel (V E : Type) [Fintype V] [Fintype E] (X : V2.Label) :
    ModelWithCorners ℝ (braneModelSpace V E X) (braneChartSpace V E X) :=
  match X with
  | .vertex => ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)
  | .edge => sphereProductModel E
  | .torus => ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1

/-- The parameter manifolds are smooth. -/
instance (X : V2.Label) : IsManifold (braneModel V E X) ∞ (braneSpace V E X) := by
  cases X <;> dsimp [braneModel, braneSpace, braneModelSpace] <;> infer_instance

/-- There is no boundary on any parameter manifold. -/
instance (X : V2.Label) : (braneModel V E X).Boundaryless := by
  cases X <;> dsimp [braneModel, braneModelSpace] <;> infer_instance

/-- The models are finite dimensional for a finite graph. -/
instance (X : V2.Label) : FiniteDimensional ℝ (braneModelSpace V E X) := by
  cases X <;> dsimp [braneModelSpace] <;> infer_instance

/-- Existing generic Morse theory supplies finite critical sets on these actual manifolds.
This does not supply a unique minimum or any Morse incidence transversality. -/
theorem exists_braneMorse (X : V2.Label) :
    ∃ f : braneSpace V E X → ℝ, IsMorse (braneModel V E X) f ∧
      (criticalPoints (braneModel V E X) f).Finite := by
  obtain ⟨f, hf⟩ := exists_isMorse (I := braneModel V E X) (M := braneSpace V E X)
  exact ⟨f, hf, by simpa using hf.finite_criticalPoints_inter isCompact_univ⟩

end JainFirst.Floer.V5
