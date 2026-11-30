module

public import JainFirst.TrineGeometry
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Level
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RegularLevel
public import TauCeti.Geometry.Manifold.RegularValue.Level
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# The trine as a regular zero level

The diagonal rotation action on the product of three unit spheres has moment
map given by the sum of the three vectors under the standard identification
of the dual of the rotation Lie algebra with Euclidean three-space.
At a trine the action has zero infinitesimal isotropy, so the regular zero
level is a compact Lagrangian submanifold.
-/

@[expose] public noncomputable section

open Metric Module Matrix WithLp LieAlgebra.Orthogonal TauCeti
open scoped BigOperators ContDiff Manifold EuclideanSpace

namespace JainFirst

/-- The three sphere factors in the local vertex problem. -/
abbrev TrineProduct := UnitSphere × UnitSphere × UnitSphere

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The area form on the three sphere factors. -/
def trineProductForm : SmoothTwoForm I₃ TrineProduct :=
  sphereAreaForm.prod (sphereAreaForm.prod sphereAreaForm)

/-- The diagonal infinitesimal action of the rotation Lie algebra. -/
def trineRotationAction : InfinitesimalAction (so (Fin 3) ℝ) I₃ TrineProduct :=
  sphereRotationAction.prod (sphereRotationAction.prod sphereRotationAction)

/-- Sum of the three moment maps for rotations of the individual factors. -/
def trineMoment (p : TrineProduct) : Module.Dual ℝ (so (Fin 3) ℝ) :=
  soThreeDualEquiv ℝ (ofLp (p.1 : Vec3)) +
    (soThreeDualEquiv ℝ (ofLp (p.2.1 : Vec3)) + soThreeDualEquiv ℝ (ofLp (p.2.2 : Vec3)))

/-- The sum is a moment map for the diagonal rotation action. -/
theorem isMomentMap_trineMoment : trineProductForm.IsMomentMap trineRotationAction trineMoment :=
  isMomentMap_sphereRotationAction.prod
    (isMomentMap_sphereRotationAction.prod isMomentMap_sphereRotationAction)

/-- The zero level is the trine constraint. -/
theorem trineMoment_eq_zero_iff (p : TrineProduct) :
    trineMoment p = 0 ↔ (p.1 : Vec3) + ((p.2.1 : Vec3) + (p.2.2 : Vec3)) = 0 := by
  rw [trineMoment, ← map_add, ← map_add, LinearEquiv.map_eq_zero_iff,
    ← ofLp_add, ← ofLp_add, ofLp_eq_zero]

private theorem cross_eq_zero_of_rotation_fixed (a : Fin 3 → ℝ) (x : UnitSphere)
    (h : sphereRotationAction (soThreeEquiv ℝ a) x = 0) : a ⨯₃ ofLp (x : Vec3) = 0 := by
  have hv := mvfderiv_sphereRotationAction_apply (soThreeEquiv ℝ a) x
  rw [h, map_zero, coe_soThreeEquiv, crossProductMatrix_mulVec] at hv
  simpa only [ofLp_toLp, ofLp_zero] using congrArg WithLp.ofLp hv.symm

/-- A rotation infinitesimally fixing all entries of a trine is zero. -/
theorem trineRotation_isotropy_eq_bot (p : TrineProduct) (hp : trineMoment p = 0) :
    trineRotationAction.isotropy p = ⊥ := by
  have hsum := (trineMoment_eq_zero_iff p).mp hp
  apply bot_unique
  intro A hA
  rw [LieSubalgebra.mem_bot]
  obtain ⟨a, rfl⟩ := (soThreeEquiv ℝ).surjective A
  simp only [trineRotationAction, InfinitesimalAction.isotropy_prod, LieSubalgebra.mem_inf,
    InfinitesimalAction.mem_isotropy_iff] at hA
  have hz := axis_eq_zero_of_trine a p.1 p.2.1 p.2.2 (by rwa [add_assoc])
    (cross_eq_zero_of_rotation_fixed a p.1 hA.1)
    (cross_eq_zero_of_rotation_fixed a p.2.1 hA.2.1)
  simp [hz]

/-- The product of the three sphere area forms is symplectic. -/
theorem isSymplectic_trineProductForm : trineProductForm.IsSymplectic :=
  isSymplectic_sphereAreaForm.prod
    (isSymplectic_sphereAreaForm.prod isSymplectic_sphereAreaForm)

/-- The trine constraint is a regular level of the moment map. -/
theorem trineMoment_differential_surjective (p : TrineProduct) (hp : trineMoment p = 0) :
    Function.Surjective (isMomentMap_trineMoment.differential p) :=
  (isMomentMap_trineMoment.differential_surjective_iff
    (isSymplectic_trineProductForm.isNondegenerate.nondegenerate_bilinFormAt p)).2
      (trineRotation_isotropy_eq_bot p hp)

/-- The trine moment map has zero infinitesimal equivariance cocycle. -/
theorem momentCocycle_trineMoment (p : TrineProduct) :
    trineProductForm.momentCocycle trineRotationAction trineMoment p = 0 := by
  apply SmoothTwoForm.momentCocycle_eq_zero_iff.mpr
  intro A B
  have h (x : UnitSphere) :=
    SmoothTwoForm.momentCocycle_eq_zero_iff.mp (momentCocycle_sphereRotationAction x) A B
  simp only [trineProductForm, trineRotationAction, trineMoment,
    InfinitesimalAction.prod_apply, SmoothTwoForm.eval₂_prod,
    Manifold.tangentSpaceProdEquiv_prodVectorField, LinearMap.add_apply, h]

/-- The tangent kernel of the trine level is Lagrangian in the product of spheres. -/
theorem trineMoment_ker_isLagrangian (p : TrineProduct) (hp : trineMoment p = 0) :
    (isSymplectic_trineProductForm.isNondegenerate.symplecticFormAt p).IsLagrangian
      (LinearMap.ker (isMomentMap_trineMoment.differential p)) := by
  have hfixed : lieAnnihilator ℝ (so (Fin 3) ℝ) (trineMoment p) = ⊤ := by
    rw [hp]
    exact (lieAnnihilator_eq_top_iff ℝ (so (Fin 3) ℝ)).2 (by simp)
  apply (isMomentMap_trineMoment.isLagrangian_ker_differential_iff
    isSymplectic_trineProductForm.isNondegenerate (momentCocycle_trineMoment p) hfixed
    (trineRotation_isotropy_eq_bot p hp)).mpr
  simp [finrank_so_three, Module.finrank_prod]

/-! ### The regular level as an embedded Lagrangian -/

local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

/-- Identify the standard basis of three-space with the infinitesimal coordinate rotations. -/
def trineRotationBasis : Basis (Fin 3) ℝ (so (Fin 3) ℝ) :=
  (Pi.basisFun ℝ (Fin 3)).map (soThreeEquiv ℝ)

/-- Coordinates of the trine moment map in the basis of rotations. -/
def trineMomentCoordinates (p : TrineProduct) (i : Fin 3) : ℝ :=
  trineMoment p (trineRotationBasis i)

/-- The trine moment map is smooth in these coordinates. -/
theorem contMDiff_trineMomentCoordinates : ContMDiff I₃ Iₜ ∞ trineMomentCoordinates :=
  contMDiff_pi_module_iff.2 (fun i => isMomentMap_trineMoment.contMDiff (trineRotationBasis i))

/-- Reading a functional in the rotation basis preserves its zero set. -/
theorem trineMomentCoordinates_eq_zero_iff (p : TrineProduct) :
    trineMomentCoordinates p = 0 ↔ trineMoment p = 0 := by
  constructor
  · intro hp
    apply trineRotationBasis.ext
    intro i
    change trineMomentCoordinates p i = 0
    exact congrFun hp i
  · intro hp
    funext i
    simp [trineMomentCoordinates, hp]

/-- The regular level is the ordered-trine space, read in product coordinates. -/
theorem trineMomentCoordinates_eq_zero_iff_mem_trine (p : TrineProduct) :
    trineMomentCoordinates p = 0 ↔ ![p.1, p.2.1, p.2.2] ∈ trine := by
  rw [trineMomentCoordinates_eq_zero_iff, trineMoment_eq_zero_iff]
  change _ ↔ (∑ i : Fin 3, (![p.1, p.2.1, p.2.2] i : Vec3)) = 0
  simp [Fin.sum_univ_three, add_assoc]

/-- Zero is a regular value of the trine moment map in coordinates. -/
theorem isRegularValue_trineMomentCoordinates :
    IsRegularValue I₃ Iₜ trineMomentCoordinates 0 := by
  rw [isRegularValue_iff]
  intro p hp
  exact (isMomentMap_trineMoment.isRegularPoint_iff_isotropy_eq_bot trineRotationBasis
    (isSymplectic_trineProductForm.isNondegenerate.nondegenerate_bilinFormAt p)).2
    (trineRotation_isotropy_eq_bot p ((trineMomentCoordinates_eq_zero_iff p).1 hp))

/-- The regular level defining the trine manifold. -/
abbrev TrineLevel := {p : TrineProduct // trineMomentCoordinates p = 0}

private theorem trineLevel_dimension :
    finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2)) - finrank ℝ (Fin 3 → ℝ) = 3 := by
  simp [Module.finrank_prod]

/-- The regular-level atlas on the trine manifold. -/
noncomputable instance trineLevelChartedSpace : ChartedSpace (Fin 3 → ℝ) TrineLevel :=
  regularLevelChartedSpace (fun _ _ => contMDiff_trineMomentCoordinates.contMDiffAt.of_le (by simp))
    isRegularValue_trineMomentCoordinates (by simp [Module.finrank_prod])

/-- The trine is a smooth three-manifold in the regular-level atlas. -/
instance trineLevelIsManifold : IsManifold Iₜ ∞ TrineLevel :=
  isManifold_regularLevel (by simp) (fun _ _ => contMDiff_trineMomentCoordinates.contMDiffAt)
    isRegularValue_trineMomentCoordinates trineLevel_dimension

/-- The trine level is closed in the compact product of spheres. -/
instance trineLevelCompactSpace : CompactSpace TrineLevel :=
  isCompact_iff_compactSpace.mp
    ((isClosed_eq contMDiff_trineMomentCoordinates.continuous continuous_const).isCompact)

/-- The smooth trine level embeds as a Lagrangian in the product of three spheres. -/
theorem isLagrangianEmbedding_trineLevel :
    isSymplectic_trineProductForm.isNondegenerate.IsLagrangianEmbedding Iₜ
      (Subtype.val : TrineLevel → TrineProduct) := by
  have hEmbed : Manifold.IsSmoothEmbedding Iₜ I₃ ∞ (Subtype.val : TrineLevel → TrineProduct) :=
    isSmoothEmbedding_coe_regularLevel (by simp)
      (fun _ _ => contMDiff_trineMomentCoordinates.contMDiffAt)
      isRegularValue_trineMomentCoordinates trineLevel_dimension
  apply (SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_iff_of_isSmoothEmbedding hEmbed).2
  have hzero (p : TrineLevel) : trineMoment p.val = 0 :=
    (trineMomentCoordinates_eq_zero_iff p.val).1 p.property
  have hfixed : lieAnnihilator ℝ (so (Fin 3) ℝ) (0 : Module.Dual ℝ (so (Fin 3) ℝ)) = ⊤ :=
    (lieAnnihilator_eq_top_iff ℝ (so (Fin 3) ℝ)).2 (by simp)
  exact isMomentMap_trineMoment.isLagrangianMap_of_forall_eq
    isSymplectic_trineProductForm.isNondegenerate hzero
    (fun p => trineRotation_isotropy_eq_bot p.val (hzero p))
    (fun p => momentCocycle_trineMoment p.val) hfixed
    (hEmbed.isImmersion.mfderiv_injective (by simp))
    (by simp [finrank_so_three]) (by simp [finrank_so_three, Module.finrank_prod])

end JainFirst
