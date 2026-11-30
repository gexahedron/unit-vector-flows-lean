module

public import JainFirst.TrineTopology
public import TauCeti.Geometry.Manifold.Orientation.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Orientation.Stiefel

/-!
# Orientation of the ordered trine

Pull the normal orientation of the Stiefel manifold of orthonormal two-frames
back along the Gram--Schmidt diffeomorphism.
-/

public noncomputable section

open scoped ContDiff Manifold

namespace JainFirst

local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

local instance : Fact (Module.finrank ℝ Vec3 = 1 + 1 + 1) := ⟨by simp⟩

/-- The normal Stiefel orientation pulled back to the ordered-trine manifold. -/
def trineLevelOrientation : TauCeti.Manifold.Orientation Iₜ TrineLevel (Fin 3) := by
  let b : Module.Basis (Fin 6) ℝ (Fin 2 → Vec3) :=
    Module.finBasisOfFinrankEq ℝ _ (by simp [Module.finrank_pi_fintype])
  exact (b.orientation.stiefelTwoOrientation (n := 1)).pullback
    (trineDiffeomorphStiefel.contMDiff.of_le (by simp))
    (fun _ => trineDiffeomorphStiefel.isInvertible_mfderiv (by simp)) (by simp)

/-- The ordered-trine manifold is orientable. -/
instance trineLevelOrientable : TauCeti.Orientable Iₜ TrineLevel := by
  exact ⟨⟨trineLevelOrientation.reindex (finCongr (by simp))⟩⟩

end JainFirst
