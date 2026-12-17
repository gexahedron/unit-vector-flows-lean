module

public import JainFirst.Floer.V4.PairExistence.FiniteProductOrientation
public import JainFirst.NativeInterface.V2.Application
public import JainFirst.TrineOrientation
public import TauCeti.Geometry.Manifold.Orientation.Sphere
import all JainFirst.NativeInterface.V2.Application

/-! The literal trine, antidiagonal and torus brane parametrizations carry their product orientations. -/

public noncomputable section

open Complex Manifold Module TauCeti
open scoped Manifold

namespace JainFirst.Floer.V4

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1700
set_option maxHeartbeats 4000000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Each actual graph brane parametrization is oriented. The orientations use the
ordered trine, outward sphere and counterclockwise circle conventions in the literal
products used by the three embeddings. -/
def graphBraneProductOrientation (a : V2.Label) :
    TauCeti.Manifold.Orientation (graphBranes G φ a).model
      (graphBranes G φ a).carrier (Fin (finrank ℝ (graphBranes G φ a).modelSpace)) := by
  cases a
  · change TauCeti.Manifold.Orientation
      (ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)) (V → TrineLevel)
      (Fin (finrank ℝ (V → Fin 3 → ℝ)))
    exact (fintypeProductManifoldOrientation trineLevelOrientation).reindex
      (finCongr (by simp [Module.finrank_pi_fintype]))
  · let : Fact (finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩
    let o : TauCeti.Manifold.Orientation (𝓡 2) UnitSphere (Fin 2) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
    change TauCeti.Manifold.Orientation (ModelWithCorners.pi fun _ : E ↦ 𝓡 2) (E → UnitSphere)
      (Fin (finrank ℝ (E → EuclideanSpace ℝ (Fin 2))))
    exact (fintypeProductManifoldOrientation o).reindex
      (finCongr (by simp [Module.finrank_pi_fintype]))
  · let : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    let o : TauCeti.Manifold.Orientation (𝓡 1) Circle (Fin 1) :=
      Complex.orientation.sphereOrientation
    change TauCeti.Manifold.Orientation (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1) (Dart E → Circle)
      (Fin (finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 1))))
    exact (fintypeProductManifoldOrientation o).reindex
      (finCongr (by simp [Module.finrank_pi_fintype]))

end JainFirst.Floer.V4

