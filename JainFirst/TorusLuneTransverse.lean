module

public import JainFirst.TorusLuneAvoidance
import all JainFirst.TiltedTorusLocal
import all JainFirst.TiltedTorusTransverse

/-!
# Actual transversality of the two torus supports

The sphere and circle equations have no common nonzero tangent at a corner.
These are the actual manifold derivatives of defining equations, and the
kernels are complementary. The embedding-map consequence is proved separately
in `TorusLuneEmbeddings`.
-/

@[expose] public noncomputable section

open Function Matrix Module Set TauCeti WithLp
open JainFirst.Floer
open scoped BigOperators ContDiff Manifold

namespace JainFirst.TorusLune

open TiltedTorus

set_option backward.isDefEq.respectTransparency false

/-- The common sphere and two-circle tangent equations have only the zero solution. -/
theorem circle_second_tangent_eq_zero {r : ℝ} (hr : r ≠ 0) (s : ℝ)
    (p : UnitSphere) (hp : p ∈ circle s ∩ secondCircle r s) (v : Vec3)
    (hv : ofLp (p : Vec3) ⬝ᵥ ofLp v = 0)
    (hz : v 2 = s * v 0)
    (he : -2 * r * v 1 + (1 - r ^ 2) * v 2 = (1 + r ^ 2) * s * v 0) :
    v = 0 := by
  obtain ⟨hpz, hpy⟩ := (mem_circle_secondCircle_iff hr s p).1 hp
  have hx := corner_abscissa_ne_zero hr p hp
  have hy : v 1 = -r * s * v 0 := by
    have hh : 2 * r * (v 1 + r * s * v 0) = 0 := by
      linear_combination -he + (1 - r ^ 2) * hz
    have hh' := (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hr)
    linarith only [hh']
  have hdot : (p : Vec3) 0 * (1 + s ^ 2 * (1 + r ^ 2)) * v 0 = 0 := by
    calc
      _ = (p : Vec3) 0 * v 0 + (p : Vec3) 1 * v 1 + (p : Vec3) 2 * v 2 := by
        rw [hpz, hpy, hz, hy]
        ring
      _ = 0 := by simpa only [dotProduct, Fin.sum_univ_three] using hv
  have hx0 : v 0 = 0 := (mul_eq_zero.mp hdot).resolve_left
    (mul_ne_zero hx (by positivity))
  ext i
  fin_cases i <;> simp [hx0, hz, hy]

/-- The ambient linear functional defining a second circle. -/
def secondNormalLinear (r s : ℝ) : Vec3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ -2 * r * v 1 + (1 - r ^ 2) * v 2 - (1 + r ^ 2) * s * v 0
      map_add' := by intros; simp [PiLp.add_apply]; ring
      map_smul' := by intros; simp [PiLp.smul_apply]; ring }

/-- The second torus defining equations on the actual sphere product. -/
def secondEquations {D : Type} [Fintype D] (r : ℝ) (s : D → ℝ)
    (p : D → UnitSphere) (i : D) : ℝ := secondNormalLinear r (s i) (p i)

/-- The linearized second-circle equations in genuine ambient tangent readings. -/
def secondDifferential {D : Type} [Fintype D] (r : ℝ) (s : D → ℝ)
    (p : D → UnitSphere) : TangentSpace (sphereProductModel D) p →ₗ[ℝ] (D → ℝ) where
  toFun v i := secondNormalLinear r (s i) (ambientTangent p v i)
  map_add' v w := by funext i; simp only [map_add, Pi.add_apply]
  map_smul' a v := by funext i; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

/-- The defining map cuts out precisely the second torus support. -/
theorem secondEquations_eq_zero_iff {D : Type} [Fintype D] (r : ℝ) (s : D → ℝ)
    (p : D → UnitSphere) : secondEquations r s p = 0 ↔ p ∈ secondTorus r s := by
  constructor
  · intro h d
    exact sub_eq_zero.mp (congrFun h d)
  · intro h
    funext d
    exact sub_eq_zero.mpr (h d)

/-- The second defining equations are differentiable on the actual sphere product. -/
theorem secondEquations_differentiable {D : Type} [Fintype D]
    (r : ℝ) (s : D → ℝ) (p : D → UnitSphere) :
    MDifferentiableAt (sphereProductModel D) 𝓘(ℝ, D → ℝ) (secondEquations r s) p :=
  mdifferentiableAt_pi_space.2 fun i ↦ (secondNormalLinear r (s i)).mdifferentiableAt.comp p
    (sphereRead_differentiable p i)

/-- Differentiating the second equations reads the genuine ambient sphere tangent. -/
theorem mvfderiv_secondEquations {D : Type} [Fintype D] (r : ℝ) (s : D → ℝ)
    (p : D → UnitSphere) (v : TangentSpace (sphereProductModel D) p) (i : D) :
    mvfderiv (sphereProductModel D) (secondEquations r s) p v i =
      secondNormalLinear r (s i) (ambientTangent p v i) := by
  have h := DFunLike.congr_fun
    (TauCeti.mvfderiv_apply (secondEquations_differentiable r s p) i) v
  change mvfderiv (sphereProductModel D) (fun q ↦ secondEquations r s q i) p v =
    mvfderiv (sphereProductModel D) (secondEquations r s) p v i at h
  rw [← h]
  change mvfderiv (sphereProductModel D)
    ((secondNormalLinear r (s i)) ∘ (fun q : D → UnitSphere ↦ (q i : Vec3))) p v = _
  rw [(secondNormalLinear r (s i)).mvfderiv_comp_apply
    (sphereRead_differentiable p i) v, sphereRead_derivative]
  rfl

/-- The explicit second differential is the actual manifold differential. -/
theorem mvfderiv_secondEquations_toLinearMap {D : Type} [Fintype D] (r : ℝ) (s : D → ℝ)
    (p : D → UnitSphere) :
    (mvfderiv (sphereProductModel D) (secondEquations r s) p).toLinearMap =
      secondDifferential r s p := by
  ext v i
  exact mvfderiv_secondEquations r s p v i

/-- The two explicit tangent kernels are complementary at every torus corner. -/
theorem torus_tangent_isCompl {D : Type} [Fintype D] {r : ℝ} (hr : r ≠ 0)
    (s : D → ℝ) (p : D → UnitSphere)
    (hp : p ∈ productSet (fun i ↦ circle (s i)) ∩ secondTorus r s) :
    IsCompl (pencilDifferential s p).ker (secondDifferential r s p).ker := by
  have hdim : finrank ℝ (TangentSpace (sphereProductModel D) p) ≤
      finrank ℝ (pencilDifferential s p).ker + finrank ℝ (secondDifferential r s p).ker := by
    have ha := (pencilDifferential s p).finrank_range_add_finrank_ker
    have hb := (secondDifferential r s p).finrank_range_add_finrank_ker
    have hla := (pencilDifferential s p).range.finrank_le
    have hlb := (secondDifferential r s p).range.finrank_le
    simp only [finrank_pi_fintype, finrank_self, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one] at hla hlb
    have hd : finrank ℝ (TangentSpace (sphereProductModel D) p) =
        2 * Fintype.card D := by simp [sphereProductModel, finrank_pi_fintype, mul_comm]
    omega
  apply (Submodule.isCompl_iff_disjoint _ _ hdim).2
  apply Submodule.disjoint_def.mpr
  intro v hv hw
  apply ambientTangent_injective p
  rw [map_zero]
  funext i
  exact circle_second_tangent_eq_zero hr (s i) (p i) ⟨hp.1 i, hp.2 i⟩ _
    (sphereDerivative_orthogonal (p i) (v i)) (sub_eq_zero.mp (congrFun hv i))
    (sub_eq_zero.mp (congrFun hw i))

/-- The actual defining-map tangent kernels are complementary at every torus corner. -/
theorem torus_mvfderiv_isCompl {D : Type} [Fintype D] {r : ℝ} (hr : r ≠ 0)
    (s : D → ℝ) (p : D → UnitSphere)
    (hp : p ∈ productSet (fun i ↦ circle (s i)) ∩ secondTorus r s) :
    IsCompl (mvfderiv (sphereProductModel D) (pencilEquations s) p).ker
      (mvfderiv (sphereProductModel D) (secondEquations r s) p).ker := by
  rw [show (mvfderiv (sphereProductModel D) (pencilEquations s) p).ker =
      (pencilDifferential s p).ker from congrArg LinearMap.ker (mvfderiv_pencilEquations s p),
    show (mvfderiv (sphereProductModel D) (secondEquations r s) p).ker =
      (secondDifferential r s p).ker from
        congrArg LinearMap.ker (mvfderiv_secondEquations_toLinearMap r s p)]
  exact torus_tangent_isCompl hr s p hp

end JainFirst.TorusLune
