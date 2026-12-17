module

public import JainFirst.Floer.V4.PairExistence.ActualTrineRotationAxes
public import JainFirst.Floer.V4.PairExistence.TrineRotationAxisLift
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Floer.V4.PairExistence.ActualTrineRotationAxes
import all TauCeti.Geometry.Symplectic.Coadjoint.Sphere

/-!
# Actual vertex-brane rotation lift on every dart

The vertex product differential reads the actual trine tangent on each of
the three incident darts. The polynomial axis correction therefore gives
one identical axis on all three darts at a vertex.
-/

public noncomputable section

open Function Manifold Matrix WithLp LieAlgebra.Orthogonal TauCeti
open scoped ContDiff Manifold BigOperators

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "R³" => (Fin 3 → ℝ)

/-- The actual ambient coordinate velocity of a native sphere tangent. -/
def sphereRawTangent (x : UnitSphere) (v : TangentSpace (𝓡 2) x) : R³ :=
  ofLp (mvfderiv (𝓡 2) (fun y : UnitSphere ↦ (y : Vec3)) x v)

/-- An ambient reading of a sphere tangent is orthogonal to the actual sphere point. -/
theorem sphereRawTangent_dotProduct (x : UnitSphere) (v : TangentSpace (𝓡 2) x) :
    sphereRawTangent x v ⬝ᵥ ofLp (x : Vec3) = 0 := by
  exact TauCeti.dotProduct_mvfderiv_eq_zero x v

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ Iₜ)
local notation "Iₛ" => sphereProductModel (Dart E)

/-- The ambient reading of a native tangent in the actual dart-sphere product. -/
def dartRawTangent (x : Dart E → UnitSphere) (v : TangentSpace Iₛ x) (d : Dart E) : R³ :=
  sphereRawTangent (x d) (v d)

/-- The actual differential of the vertex-brane parametrization on the
specified dart agrees with the differential of the constituent trine coordinate. -/
theorem vertexBraneParam_mfderiv_dart (p : V → TrineLevel) (v : TangentSpace Iᵥ p)
    (j : V) (i : Fin 3) :
    mfderiv Iᵥ Iₛ (vertexBraneParam G φ) p v (φ j i).val =
      mfderiv Iₜ (𝓡 2) (fun q ↦ trineLevelCoordinate q i) (p j) (v j) := by
  let π : (Dart E → UnitSphere) → UnitSphere := fun q ↦ q (φ j i).val
  let ρ : (V → TrineLevel) → TrineLevel := fun q ↦ q j
  let f : TrineLevel → UnitSphere := fun q ↦ trineLevelCoordinate q i
  have hπ : ContMDiff Iₛ (𝓡 2) ∞ π := contMDiff_apply
  have hρ : ContMDiff Iᵥ Iₜ ∞ ρ := contMDiff_apply
  have hd := mfderiv_comp p (hπ.mdifferentiableAt (by simp))
    ((contMDiff_vertexBraneParam G φ).mdifferentiableAt (by simp))
  have he : π ∘ vertexBraneParam G φ = f ∘ ρ := funext fun q ↦
    vertexBraneParam_apply G φ q j i
  rw [he, mfderiv_comp p ((contMDiff_trineLevelCoordinate i).mdifferentiableAt (by simp))
    (hρ.mdifferentiableAt (by simp))] at hd
  dsimp only [π, ρ] at hd
  rw [TauCeti.mfderiv_apply, TauCeti.mfderiv_apply] at hd
  exact (DFunLike.congr_fun hd v).symm

/-- A native vertex-brane tangent has one common physical rotation axis
for each actual vertex fibre. -/
theorem exists_vertexBraneParam_rotationAxes (p : V → TrineLevel) (v : TangentSpace Iᵥ p) :
    ∃ a : V → R³, ∀ (j : V) (i : Fin 3),
      dartRawTangent (vertexBraneParam G φ p) (mfderiv Iᵥ Iₛ (vertexBraneParam G φ) p v)
          (φ j i).val =
        a j ⨯₃ ofLp (vertexBraneParam G φ p (φ j i).val : Vec3) := by
  classical
  choose a ha using fun j : V ↦ exists_trineLevel_commonRotationAxis (p j) (v j)
  refine ⟨a, fun j i ↦ ?_⟩
  let f (x : UnitSphere) (w : EuclideanSpace ℝ (Fin 2)) : R³ := sphereRawTangent x w
  change f (vertexBraneParam G φ p (φ j i).val)
    (mfderiv Iᵥ Iₛ (vertexBraneParam G φ) p v (φ j i).val) = _
  rw [vertexBraneParam_mfderiv_dart G φ, vertexBraneParam_apply]
  exact ha j i

/-- The polynomial trine correction is diagonal on the differential of the
actual vertex embedding. The statement uses the original dart enumeration. -/
theorem trineRotationAxis_on_vertexBraneParam (p : V → TrineLevel) (v : TangentSpace Iᵥ p) :
    ∃ a : V → R³, ∀ (j : V) (i : Fin 3),
      trineRotationAxis (fun k ↦ ofLp (vertexBraneParam G φ p (φ j k).val : Vec3))
        (fun k ↦ dartRawTangent (vertexBraneParam G φ p)
          (mfderiv Iᵥ Iₛ (vertexBraneParam G φ) p v) (φ j k).val) i = a j := by
  obtain ⟨a, ha⟩ := exists_vertexBraneParam_rotationAxes G φ p v
  refine ⟨a, fun j i ↦ ?_⟩
  rw [funext (ha j)]
  simp only [vertexBraneParam_apply]
  obtain ⟨hunit, hgram, hsum⟩ := trineLevel_raw_coordinates (p j)
  exact trineRotationAxis_of_common_axis _ hunit hgram hsum (a j) i

end JainFirst.Floer.V4
