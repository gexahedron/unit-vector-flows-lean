module

public import JainFirst.Pairwise.TrineGlobalStrips
public import JainFirst.TrineLagrangian
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic

/-! Concrete compact Lagrangian parameterizations and the Euclidean embedding
for the actual global vertex pair. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped Manifold ContDiff EuclideanSpace

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "IT" => ModelWithCorners.prod (𝓡 1) (ModelWithCorners.prod (𝓡 1) (𝓡 1))

local instance : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨by simp [Complex.finrank_real_complex]⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2+1) := ⟨finrank_euclideanSpace_fin⟩

/-- The actual inclusion of the three round spheres into a normed vector space. -/
def globalEuclideanEmbedding (p : TrineProduct) : Vec3 × (Vec3 × Vec3) :=
  ((p.1 : Vec3),((p.2.1 : Vec3),(p.2.2 : Vec3)))

/-- Smoothness of the explicit ambient inclusion in the native sphere atlases. -/
theorem contMDiff_globalEuclideanEmbedding :
    ContMDiff I₃ 𝓘(ℝ,Vec3 × (Vec3 × Vec3)) ∞ globalEuclideanEmbedding := by
  have h : ContMDiff (𝓡 2) 𝓘(ℝ,Vec3) ∞ (fun p : UnitSphere ↦ (p : Vec3)) :=
    contMDiff_coe_sphere
  exact (h.comp contMDiff_fst).prodMk_space
    ((h.comp (contMDiff_fst.comp contMDiff_snd)).prodMk_space
      (h.comp (contMDiff_snd.comp contMDiff_snd)))

/-- The concrete ambient inclusion is a topological embedding. -/
theorem isEmbedding_globalEuclideanEmbedding : Topology.IsEmbedding globalEuclideanEmbedding :=
  Topology.IsEmbedding.subtypeVal.prodMap
    (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal)

/-- The existing compact trine manifold has exactly the required global range. -/
theorem range_globalTrineEmbedding :
    range (Subtype.val : TrineLevel → TrineProduct)=globalTrine := by
  ext p
  simp [globalTrine]

/-- The planar linear isometry whose unit circle is the round equator. -/
def equatorialLinearIsometry : ℂ →ₗᵢ[ℝ] Vec3 where
  toFun z := !₂[z.re,z.im,0]
  map_add' := by
    intro z w
    ext i
    fin_cases i <;> simp
  map_smul' := by
    intro a z
    ext i
    fin_cases i <;> simp
  norm_map' := by
    intro z
    change ‖(!₂[z.re,z.im,0] : Vec3)‖=‖z‖
    have h : ‖(!₂[z.re,z.im,0] : Vec3)‖^2=‖z‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq,Complex.sq_norm]
      simp [Fin.sum_univ_succ,Complex.normSq_apply,pow_two]
    nlinarith [norm_nonneg (!₂[z.re,z.im,0] : Vec3),norm_nonneg z]

/-- The compact circle parameter for one native round equator. -/
def globalEquatorParam : Circle → UnitSphere := equatorialLinearIsometry.unitSphereMap

/-- The equator map is a smooth embedding by the unit-sphere functor for a
linear isometry. -/
theorem isSmoothEmbedding_globalEquatorParam :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ globalEquatorParam :=
  equatorialLinearIsometry.isSmoothEmbedding_unitSphereMap

/-- Every sphere point of height zero is represented by its two horizontal
coordinates; hence this compact parameter has the literal desired range. -/
theorem range_globalEquatorParam :
    range globalEquatorParam={p : UnitSphere | (p : Vec3) 2=0} := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    change (globalEquatorParam z : Vec3) 2=0
    simp [globalEquatorParam,equatorialLinearIsometry]
  · intro hp
    change (p : Vec3) 2=0 at hp
    let z : ℂ := ⟨(p : Vec3) 0,(p : Vec3) 1⟩
    have hp1 : ‖(p : Vec3)‖=1 := mem_sphere_zero_iff_norm.mp p.property
    have hz : ‖z‖=1 := by
      have h := congrArg (fun x : ℝ ↦ x^2) hp1
      rw [EuclideanSpace.real_norm_sq_eq] at h
      have hs : ‖z‖^2=1 := by
        rw [Complex.sq_norm,Complex.normSq_apply]
        simpa [z,pow_two,Fin.sum_univ_succ,hp] using h
      nlinarith [norm_nonneg z]
    refine ⟨⟨z,mem_sphere_zero_iff_norm.mpr hz⟩,?_⟩
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [globalEquatorParam,equatorialLinearIsometry,z,hp]

/-- A smooth embedded curve in the round symplectic two-sphere is Lagrangian. -/
theorem globalEquatorParam_lagrangian :
    isSymplectic_sphereAreaForm.isNondegenerate.IsLagrangianEmbedding
      (𝓡 1) globalEquatorParam := by
  have hs := isSmoothEmbedding_globalEquatorParam
  have hi : isSymplectic_sphereAreaForm.isNondegenerate.IsIsotropicMap
      (𝓡 1) globalEquatorParam := by
    rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero hs.isImmersion.contMDiff]
    apply Subtype.ext
    funext p
    apply ContinuousAlternatingMap.eq_zero_of_finrank_lt
    simp
  exact hi.isLagrangianEmbedding_of_finrank hs (by simp)

/-- The compact three-torus parameter for the actual global upper boundary. -/
def globalTorusParam : Circle × (Circle × Circle) → TrineProduct :=
  Prod.map globalEquatorParam (Prod.map globalEquatorParam globalEquatorParam)

/-- Product Lagrangian embeddedness in the native three-sphere product. -/
theorem globalTorusParam_lagrangian :
    ambientForm_nondegenerate.IsLagrangianEmbedding IT globalTorusParam :=
  globalEquatorParam_lagrangian.prodMap
    (globalEquatorParam_lagrangian.prodMap globalEquatorParam_lagrangian)

/-- The range is exactly the boundary set of the four existing global strips. -/
theorem range_globalTorusParam : range globalTorusParam=globalEquators := by
  rw [globalTorusParam,range_prodMap,range_prodMap,range_globalEquatorParam]
  rfl

/-- The literal trine boundary set is compact. -/
theorem isCompact_globalTrine : IsCompact globalTrine := by
  rw [← range_globalTrineEmbedding]
  exact isCompact_range isLagrangianEmbedding_trineLevel.isImmersion.contMDiff.continuous

/-- The literal equator boundary set is compact. -/
theorem isCompact_globalEquators : IsCompact globalEquators := by
  rw [← range_globalTorusParam]
  exact isCompact_range globalTorusParam_lagrangian.isImmersion.contMDiff.continuous

end JainFirst.Pairwise.TrineAmbient
