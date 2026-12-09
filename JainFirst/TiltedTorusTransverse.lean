module

public import JainFirst.TiltedTorusLocal
public import JainFirst.Floer.SphereProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Complementary tangent kernels at the explicit vertex intersections

The sphere differentials read tangent vectors in ambient three-space. The actual
manifold differentials of the great-circle and vertex-sum defining maps have
complementary kernels at all four intersections.
-/

@[expose] public noncomputable section

open Metric Matrix Module TauCeti WithLp
open scoped BigOperators ContDiff Manifold

namespace JainFirst.TiltedTorus

set_option backward.isDefEq.respectTransparency false

/-- The standard smooth model of the three round spheres. -/
abbrev vertexModel := JainFirst.Floer.sphereProductModel (Fin 3)

private instance : Fact (finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩

/-- The vector-valued derivative of the sphere inclusion. -/
abbrev sphereDerivative (p : UnitSphere) : TangentSpace (𝓡 2) p →L[ℝ] Vec3 :=
  mvfderiv (𝓡 2) (Subtype.val : UnitSphere → Vec3) p

/-- The ambient reading of a tangent vector in the three-sphere product. -/
def ambientTangent {D : Type} [Fintype D] (p : D → UnitSphere) :
    TangentSpace (JainFirst.Floer.sphereProductModel D) p →ₗ[ℝ] (D → Vec3) where
  toFun v i := sphereDerivative (p i) (v i)
  map_add' v w := by funext i; exact map_add (sphereDerivative (p i)) (v i) (w i)
  map_smul' r v := by funext i; exact map_smul (sphereDerivative (p i)) r (v i)

private theorem ambientTangent_injective {D : Type} [Fintype D] (p : D → UnitSphere) :
    Function.Injective (ambientTangent p) := by
  intro v w h
  funext i
  exact injective_mvfderiv_subtypeVal_sphere (n := 2) (p i) (congrFun h i)

private theorem sphereDerivative_orthogonal (p : UnitSphere) (v : TangentSpace (𝓡 2) p) :
    ofLp (p : Vec3) ⬝ᵥ ofLp (sphereDerivative p v) = 0 := by
  have hmem : sphereDerivative p v ∈ (ℝ ∙ (p : Vec3))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := 2) p]
    exact LinearMap.mem_range_self (sphereDerivative p).toLinearMap v
  have h : inner ℝ (p : Vec3) (sphereDerivative p v) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using h

/-- The ambient linear functional defining a great circle. -/
def normalLinear (t : ℝ) : Vec3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v 2 - t * v 0
      map_add' := by intros; simp [PiLp.add_apply]; ring
      map_smul' := by intros; simp [PiLp.smul_apply]; ring }

/-- The three great-circle defining equations on the actual sphere product. -/
def normalEquations (t : ℝ) (p : Fin 3 → UnitSphere) (i : Fin 3) : ℝ :=
  normalLinear (![0, t, -t] i) (p i)

/-- The vertex defining equation on the actual sphere product. -/
def vertexSum (p : Fin 3 → UnitSphere) : Vec3 := ∑ i, (p i : Vec3)

/-- The linearized great-circle equations in the actual tangent space. -/
def torusDifferential (t : ℝ) (p : Fin 3 → UnitSphere) :
    TangentSpace vertexModel p →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v i := normalLinear (![0, t, -t] i) (ambientTangent p v i)
  map_add' v w := by funext i; simp only [map_add, Pi.add_apply]
  map_smul' r v := by funext i; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

/-- The linearized vertex sum in the actual tangent space. -/
def vertexDifferential (p : Fin 3 → UnitSphere) : TangentSpace vertexModel p →ₗ[ℝ] Vec3 where
  toFun v := ∑ i, ambientTangent p v i
  map_add' v w := by simp [map_add, Finset.sum_add_distrib]
  map_smul' r v := by simp [map_smul, Finset.smul_sum]

/-- The two tangent kernels are complementary at every explicit vertex intersection. -/
theorem vertex_tangent_isCompl {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Fin 3 → UnitSphere) (hp : p ∈ vertexTorus t ∩ trine) :
    IsCompl (torusDifferential t p).ker (vertexDifferential p).ker := by
  have hdim : finrank ℝ (TangentSpace vertexModel p) ≤
      finrank ℝ (torusDifferential t p).ker + finrank ℝ (vertexDifferential p).ker := by
    have ha := (torusDifferential t p).finrank_range_add_finrank_ker
    have hb := (vertexDifferential p).finrank_range_add_finrank_ker
    have hla := (torusDifferential t p).range.finrank_le
    have hlb := (vertexDifferential p).range.finrank_le
    simp only [finrank_fin_fun, Fintype.card_fin, finrank_euclideanSpace] at hla hlb
    have hd : finrank ℝ (TangentSpace vertexModel p) = 6 := by
      simp [vertexModel, JainFirst.Floer.sphereProductModel, Module.finrank_pi_fintype]
    omega
  apply (Submodule.isCompl_iff_disjoint _ _ hdim).2
  apply Submodule.disjoint_def.mpr
  intro v hv hw
  apply ambientTangent_injective p
  rw [map_zero]
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  change ambientTangent p v 0 2 - 0 * ambientTangent p v 0 0 = 0 at h0
  change ambientTangent p v 1 2 - t * ambientTangent p v 1 0 = 0 at h1
  change ambientTangent p v 2 2 - (-t) * ambientTangent p v 2 0 = 0 at h2
  apply vertex_tangent_eq_zero ht0 ht p hp _ _ (by simpa using h0)
    (sub_eq_zero.mp h1) (sub_eq_zero.mp h2) hw
  exact fun i ↦ sphereDerivative_orthogonal (p i) (v i)

private theorem sphereRead_differentiable {D : Type} [Fintype D]
    (p : D → UnitSphere) (i : D) :
    MDifferentiableAt (JainFirst.Floer.sphereProductModel D) 𝓘(ℝ, Vec3)
      (fun q : D → UnitSphere ↦ (q i : Vec3)) p :=
  (contMDiff_coe_sphere (n := 2) (m := ∞)).mdifferentiableAt (by simp) |>.comp p
    mdifferentiableAt_apply

private theorem sphereRead_derivative {D : Type} [Fintype D] (p : D → UnitSphere)
    (v : TangentSpace (JainFirst.Floer.sphereProductModel D) p) (i : D) :
    mvfderiv (JainFirst.Floer.sphereProductModel D)
      (fun q : D → UnitSphere ↦ (q i : Vec3)) p v =
      sphereDerivative (p i) (v i) := by
  have h := mvfderiv_comp_apply p
    ((contMDiff_coe_sphere (n := 2) (m := ∞)).mdifferentiableAt (by simp))
    (mdifferentiableAt_apply (i := i)) v
  rw [TauCeti.mfderiv_apply] at h
  exact h

private theorem normalEquations_differentiable (t : ℝ) (p : Fin 3 → UnitSphere) :
    MDifferentiableAt vertexModel 𝓘(ℝ, Fin 3 → ℝ) (normalEquations t) p :=
  mdifferentiableAt_pi_space.2 fun i ↦ (normalLinear (![0, t, -t] i)).mdifferentiableAt.comp p
    (sphereRead_differentiable p i)

/-- The displayed circle linearization equals the actual vector-valued manifold derivative. -/
theorem mvfderiv_normalEquations (t : ℝ) (p : Fin 3 → UnitSphere) :
    (mvfderiv vertexModel (normalEquations t) p).toLinearMap = torusDifferential t p := by
  ext v i
  have h := DFunLike.congr_fun (TauCeti.mvfderiv_apply
    (normalEquations_differentiable t p) i) v
  change _ = mvfderiv vertexModel (normalEquations t) p v i at h
  change mvfderiv vertexModel (normalEquations t) p v i = _
  rw [← h]
  change mvfderiv vertexModel
    ((normalLinear (![0, t, -t] i)) ∘ (fun q : Fin 3 → UnitSphere ↦ (q i : Vec3))) p v = _
  rw [(normalLinear (![0, t, -t] i)).mvfderiv_comp_apply (sphereRead_differentiable p i) v,
    sphereRead_derivative]
  rfl

/-- The displayed sum linearization equals the actual vector-valued manifold derivative. -/
theorem mvfderiv_vertexSum (p : Fin 3 → UnitSphere) :
    (mvfderiv vertexModel vertexSum p).toLinearMap = vertexDifferential p := by
  have h := TauCeti.mvfderiv_fun_sum (u := Finset.univ)
    (fun i _ ↦ sphereRead_differentiable p i)
  change mvfderiv vertexModel vertexSum p = _ at h
  ext v : 1
  change mvfderiv vertexModel vertexSum p v = _
  rw [DFunLike.congr_fun h v]
  simp only [sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ sphereRead_derivative p v i

/-- Transversality in terms of the actual manifold derivatives of the defining equations. -/
theorem vertex_mvfderiv_isCompl {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Fin 3 → UnitSphere) (hp : p ∈ vertexTorus t ∩ trine) :
    IsCompl (mvfderiv vertexModel (normalEquations t) p).ker
      (mvfderiv vertexModel vertexSum p).ker := by
  rw [show (mvfderiv vertexModel (normalEquations t) p).ker =
    (torusDifferential t p).ker from congrArg LinearMap.ker (mvfderiv_normalEquations t p),
    show (mvfderiv vertexModel vertexSum p).ker = (vertexDifferential p).ker from
      congrArg LinearMap.ker (mvfderiv_vertexSum p)]
  exact vertex_tangent_isCompl ht0 ht p hp

/-- The defining equations of an arbitrary finite pencil torus. -/
def pencilEquations {D : Type} [Fintype D] (s : D → ℝ) (p : D → UnitSphere) (i : D) : ℝ :=
  normalLinear (s i) (p i)

/-- The actual differential of arbitrary pencil equations, in ambient tangent readings. -/
def pencilDifferential {D : Type} [Fintype D] (s : D → ℝ) (p : D → UnitSphere) :
    TangentSpace (JainFirst.Floer.sphereProductModel D) p →ₗ[ℝ] (D → ℝ) where
  toFun v i := normalLinear (s i) (ambientTangent p v i)
  map_add' v w := by funext i; simp only [map_add, Pi.add_apply]
  map_smul' r v := by funext i; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

/-- Differentiating any finite family of pencil-circle equations gives the stated map. -/
theorem mvfderiv_pencilEquations {D : Type} [Fintype D] (s : D → ℝ) (p : D → UnitSphere) :
    (mvfderiv (JainFirst.Floer.sphereProductModel D) (pencilEquations s) p).toLinearMap =
      pencilDifferential s p := by
  have hd : MDifferentiableAt (JainFirst.Floer.sphereProductModel D) 𝓘(ℝ, D → ℝ)
      (pencilEquations s) p :=
    mdifferentiableAt_pi_space.2 fun i ↦ (normalLinear (s i)).mdifferentiableAt.comp p
      (sphereRead_differentiable p i)
  ext v i
  have h := DFunLike.congr_fun (TauCeti.mvfderiv_apply hd i) v
  change mvfderiv (JainFirst.Floer.sphereProductModel D)
    (fun y ↦ pencilEquations s y i) p v =
    mvfderiv (JainFirst.Floer.sphereProductModel D) (pencilEquations s) p v i at h
  change mvfderiv (JainFirst.Floer.sphereProductModel D) (pencilEquations s) p v i = _
  rw [← h]
  change mvfderiv (JainFirst.Floer.sphereProductModel D)
    ((normalLinear (s i)) ∘ (fun q : D → UnitSphere ↦ (q i : Vec3))) p v = _
  rw [(normalLinear (s i)).mvfderiv_comp_apply (sphereRead_differentiable p i) v,
    sphereRead_derivative]
  rfl

/-- The sum differential on an arbitrary finite family of spheres. -/
def sumDifferential {D : Type} [Fintype D] (p : D → UnitSphere) :
    TangentSpace (JainFirst.Floer.sphereProductModel D) p →ₗ[ℝ] Vec3 where
  toFun v := ∑ i, ambientTangent p v i
  map_add' v w := by simp [map_add, Finset.sum_add_distrib]
  map_smul' r v := by simp [map_smul, Finset.smul_sum]

/-- The Euclidean sum differential is the actual vector-valued derivative. -/
theorem mvfderiv_sphereSum {D : Type} [Fintype D] (p : D → UnitSphere) :
    (mvfderiv (JainFirst.Floer.sphereProductModel D)
      (fun q : D → UnitSphere ↦ ∑ i, (q i : Vec3)) p).toLinearMap = sumDifferential p := by
  have h := TauCeti.mvfderiv_fun_sum (u := Finset.univ)
    (fun i _ ↦ sphereRead_differentiable p i)
  ext v : 1
  change mvfderiv (JainFirst.Floer.sphereProductModel D)
    (fun q : D → UnitSphere ↦ ∑ i, (q i : Vec3)) p v = _
  rw [DFunLike.congr_fun h v]
  simp only [sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ sphereRead_derivative p v i

/-- Two different pencil circles are transverse to the antidiagonal: their normal
kernel and the antidiagonal tangent kernel are complementary in the actual tangent space. -/
theorem edge_tangent_isCompl {s t : ℝ} (hst : s ≠ t) (p : Fin 2 → UnitSphere)
    (hp0 : p 0 ∈ circle s) (hp1 : p 1 ∈ circle t) (hanti : (p 1 : Vec3) = -(p 0 : Vec3)) :
    IsCompl (pencilDifferential ![s, t] p).ker (sumDifferential p).ker := by
  have hrange : (sumDifferential p).range ≤ (ℝ ∙ (p 0 : Vec3))ᗮ := by
    rintro z ⟨v, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have h0 := sphereDerivative_orthogonal (p 0) (v 0)
    have h1 := sphereDerivative_orthogonal (p 1) (v 1)
    rw [hanti] at h1
    change inner ℝ (p 0 : Vec3) (∑ i, ambientTangent p v i) = 0
    rw [Fin.sum_univ_two, inner_add_right]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simp only [ofLp_neg, neg_dotProduct, neg_eq_zero] at h1
    change ofLp (p 0 : Vec3) ⬝ᵥ ofLp (sphereDerivative (p 0) (v 0)) +
      ofLp (p 0 : Vec3) ⬝ᵥ ofLp (sphereDerivative (p 1) (v 1)) = 0
    linarith only [h0, h1]
  let A : TangentSpace (JainFirst.Floer.sphereProductModel (Fin 2)) p →ₗ[ℝ]
      (Fin 2 → ℝ) := pencilDifferential ![s, t] p
  let B : TangentSpace (JainFirst.Floer.sphereProductModel (Fin 2)) p →ₗ[ℝ] Vec3 :=
    sumDifferential p
  have hd : finrank ℝ (TangentSpace
      (JainFirst.Floer.sphereProductModel (Fin 2)) p) = 4 := by
    simp [JainFirst.Floer.sphereProductModel, Module.finrank_pi_fintype]
  have ha : finrank ℝ A.range + finrank ℝ A.ker = 4 :=
    A.finrank_range_add_finrank_ker.trans hd
  have hb : finrank ℝ B.range + finrank ℝ B.ker = 4 :=
    B.finrank_range_add_finrank_ker.trans hd
  have hla : finrank ℝ A.range ≤ 2 := by
    exact A.range.finrank_le.trans_eq (by simp)
  have hlb : finrank ℝ B.range ≤ 2 := by
    have h := Submodule.finrank_mono hrange
    rw [Submodule.finrank_orthogonal_span_singleton (n := 2)
      (ne_zero_of_mem_unit_sphere (p 0))] at h
    exact h
  have hdim : finrank ℝ (TangentSpace (JainFirst.Floer.sphereProductModel (Fin 2)) p) ≤
      finrank ℝ (pencilDifferential ![s, t] p).ker + finrank ℝ (sumDifferential p).ker := by
    change finrank ℝ (TangentSpace (JainFirst.Floer.sphereProductModel (Fin 2)) p) ≤
      finrank ℝ A.ker + finrank ℝ B.ker
    omega
  apply (Submodule.isCompl_iff_disjoint _ _ hdim).2
  apply Submodule.disjoint_def.mpr
  intro v hv hw
  have hn0 := congrFun hv 0
  have hn1 := congrFun hv 1
  change ambientTangent p v 0 2 - s * ambientTangent p v 0 0 = 0 at hn0
  change ambientTangent p v 1 2 - t * ambientTangent p v 1 0 = 0 at hn1
  have hs : ambientTangent p v 0 + ambientTangent p v 1 = 0 := by
    change (sumDifferential p) v = 0 at hw
    change (∑ i, ambientTangent p v i) = 0 at hw
    simpa only [Fin.sum_univ_two] using hw
  have he : ambientTangent p v 1 = -ambientTangent p v 0 := eq_neg_of_add_eq_zero_right hs
  have hpm : p 0 ∈ circle s ∩ circle t := by
    refine ⟨hp0, ?_⟩
    change (p 0 : Vec3) 2 = t * (p 0 : Vec3) 0
    change (p 1 : Vec3) 2 = t * (p 1 : Vec3) 0 at hp1
    rw [hanti] at hp1
    simpa only [PiLp.neg_apply, mul_neg, neg_inj] using hp1
  have hz0 : ambientTangent p v 0 = 0 := by
    apply circle_tangent_eq_zero hst _ hpm _
      (sphereDerivative_orthogonal (p 0) (v 0)) (sub_eq_zero.mp hn0)
    rw [he] at hn1
    simp only [PiLp.neg_apply, mul_neg] at hn1
    change ambientTangent p v 0 2 = t * ambientTangent p v 0 0
    linarith only [hn1]
  apply ambientTangent_injective p
  rw [map_zero]
  funext i
  fin_cases i
  · exact hz0
  · change ambientTangent p v 1 = 0
    rw [he, hz0, neg_zero]

/-- The local antidiagonal transversality statement using the actual defining maps. -/
theorem edge_mvfderiv_isCompl {s t : ℝ} (hst : s ≠ t) (p : Fin 2 → UnitSphere)
    (hp0 : p 0 ∈ circle s) (hp1 : p 1 ∈ circle t) (hanti : (p 1 : Vec3) = -(p 0 : Vec3)) :
    IsCompl (mvfderiv (JainFirst.Floer.sphereProductModel (Fin 2))
      (pencilEquations ![s, t]) p).ker
      (mvfderiv (JainFirst.Floer.sphereProductModel (Fin 2))
        (fun q : Fin 2 → UnitSphere ↦ ∑ i, (q i : Vec3)) p).ker := by
  rw [show (mvfderiv (JainFirst.Floer.sphereProductModel (Fin 2))
      (pencilEquations ![s, t]) p).ker = (pencilDifferential ![s, t] p).ker from
        congrArg LinearMap.ker (mvfderiv_pencilEquations ![s, t] p),
    show (mvfderiv (JainFirst.Floer.sphereProductModel (Fin 2))
      (fun q : Fin 2 → UnitSphere ↦ ∑ i, (q i : Vec3)) p).ker = (sumDifferential p).ker from
        congrArg LinearMap.ker (mvfderiv_sphereSum p)]
  exact edge_tangent_isCompl hst p hp0 hp1 hanti

end JainFirst.TiltedTorus
