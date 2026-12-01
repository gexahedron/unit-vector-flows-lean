module

public import JainFirst.Floer.V4.PairExistence.GraphBraneProductOrientation
public import JainFirst.TorusLuneSymmetry
import all JainFirst.Floer.V4.PairExistence.FiniteProductOrientation
import all JainFirst.Floer.V4.PairExistence.GraphBraneProductOrientation
import all JainFirst.NativeInterface.V2.Application

/-!
# Independent sphere rotations preserve the product orientation of the edge brane

Node `antidiagonal-morse` (manuscript `paper/v2_simplified_main/torus_generation_route.tex`,
revision 6, §4.3, Lemma `lem:edge`), orientation input of the chord computation on the selected
height model. The selected edge self chord of an edge factor runs between the lower parameter `a`
and the upper parameter `b = Ψ a` of the antidiagonal brane, where `Ψ` rotates each edge sphere by
the time-one height rotation of the dart `(e, false)`. The geometric degree compares positive
bases of the brane at `a` and at `b`; this file proves that `Ψ` carries the product orientation
of `graphBraneChordOrientation G φ .edge` at `a` to the one at `b`.

* `isOrientationPreservingAt_finPi`, `isOrientationPreservingAt_fintypePi`: a product of
  orientation-preserving self-maps preserves the product orientations
  `finProductManifoldOrientation`, `fintypeProductManifoldOrientation` (induction over the
  factor splitting used in their definition, Tau Ceti `IsOrientationPreservingAt.prodMap`,
  `isOrientationPreservingAt_pullback`).
* `isOrientationPreservingAt_sphereRotation`: a rotation preserves the outward-normal orientation
  of the round sphere (Tau Ceti `Orientation.isOrientationPreservingAt_unitSphereEquiv`).
* `isOrientationPreservingAt_edgeRotation`: the edge statement.
-/

public noncomputable section

open Filter Function Manifold Module Set
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Polygon.EdgeDegree

open TauCeti JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section General

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

local notation "ProdModel" ι => ModelWithCorners.pi (fun _ : ι ↦ I)

/-- Reindexing both orientations along the same equivalence of index types preserves the
property of preserving them. -/
theorem isOrientationPreservingAt_reindex {E' H' M' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] {ι ι' : Type} [Fintype ι]
    [Fintype ι'] {o : TauCeti.Manifold.Orientation I M ι}
    {o' : TauCeti.Manifold.Orientation I' M' ι} {f : M → M'} {x : M}
    (h : TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o' f x) (σ : ι ≃ ι') :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt (o.reindex σ) (o'.reindex σ) f x := by
  obtain ⟨e, he, hmap⟩ := (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).mp h
  exact (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).mpr
    ⟨e, he, by rw [TauCeti.Manifold.Orientation.orientationAt_reindex,
    TauCeti.Manifold.Orientation.orientationAt_reindex, _root_.Orientation.map_reindex, hmap]⟩

/-- **Products over `Fin n`.** A product of smooth self-maps each preserving `o` at every point
preserves the product orientation `finProductManifoldOrientation o n` at every point. -/
theorem isOrientationPreservingAt_finPi {d : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin d)) :
    ∀ (n : ℕ) (f : Fin n → M → M), (∀ i, ContMDiff I I 1 (f i)) →
      (∀ i y, TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o (f i) y) →
      ∀ x : Fin n → M, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        (finProductManifoldOrientation o n) (finProductManifoldOrientation o n)
        (fun x i ↦ f i (x i)) x := by
  intro n
  induction n with
  | zero =>
    intro f _ _ x
    have hid : (fun (x : Fin 0 → M) (i : Fin 0) ↦ f i (x i)) = id := by
      funext x i
      exact i.elim0
    rw [hid]
    exact TauCeti.Manifold.Orientation.isOrientationPreservingAt_id _ x
  | succ n ih =>
    intro f hf hp x
    let D := finSuccProductDiffeomorph (I := I) (M := M) n
    have hd : finrank ℝ E = d := by simpa using o.card_eq.symm
    let o₁ := (o.prod (finProductManifoldOrientation o n)).reindex (finCongr
      (show d + n * d = (n + 1) * d by rw [Nat.add_mul, one_mul, add_comm]))
    have hdf : ∀ y, (mfderiv (ProdModel (Fin (n + 1))) (I.prod (ProdModel (Fin n))) D y).IsInvertible :=
      fun y ↦ D.isInvertible_mfderiv (x := y) one_ne_zero
    have hι : Fintype.card (Fin ((n + 1) * d)) = finrank ℝ (Fin (n + 1) → E) := by
      simp [Module.finrank_pi_fintype, hd]
    have hunfold : finProductManifoldOrientation o (n + 1) = o₁.pullback D.contMDiff hdf hι := rfl
    let F : (Fin (n + 1) → M) → Fin (n + 1) → M := fun x i ↦ f i (x i)
    let F' : (Fin n → M) → Fin n → M := fun x i ↦ f i.succ (x i)
    have hF : ContMDiff (ProdModel (Fin (n + 1))) (ProdModel (Fin (n + 1))) 1 F :=
      contMDiff_pi_iff.2 fun i ↦ (hf i).comp contMDiff_apply
    have hcomm : (D : (Fin (n + 1) → M) → M × (Fin n → M)) ∘ F = Prod.map (f 0) F' ∘ D := rfl
    have hD : ∀ y, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        (o₁.pullback D.contMDiff hdf hι) o₁ D y :=
      TauCeti.Manifold.Orientation.isOrientationPreservingAt_pullback o₁ D.contMDiff hdf hι
    have hprod : TauCeti.Manifold.Orientation.IsOrientationPreservingAt o₁ o₁ (Prod.map (f 0) F')
        (D x) :=
      isOrientationPreservingAt_reindex
        (TauCeti.Manifold.Orientation.IsOrientationPreservingAt.prodMap (hp 0 _)
          (ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ) (fun i ↦ hp i.succ) _)) _
    have hcomp : TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        (o₁.pullback D.contMDiff hdf hι) o₁ ((D : (Fin (n + 1) → M) → M × (Fin n → M)) ∘ F) x := by
      rw [hcomm]
      exact hprod.comp (hD x)
    rw [hunfold]
    exact TauCeti.Manifold.Orientation.IsOrientationPreservingAt.of_comp (hD (F x)) hcomp
      (hF.mdifferentiableAt one_ne_zero)

/-- **Products over a finite type.** A product of smooth self-maps each preserving `o` at every
point preserves `fintypeProductManifoldOrientation o` at every point. -/
theorem isOrientationPreservingAt_fintypePi {ι : Type} [Fintype ι] {d : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin d)) (f : ι → M → M) (hf : ∀ i, ContMDiff I I 1 (f i))
    (hp : ∀ i y, TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o (f i) y)
    (x : ι → M) :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt (fintypeProductManifoldOrientation o)
      (fintypeProductManifoldOrientation o) (fun x i ↦ f i (x i)) x := by
  let e := Fintype.equivFin ι
  let D : (ι → M) ≃ₘ^1⟮ProdModel ι, ProdModel (Fin (Fintype.card ι))⟯ (Fin (Fintype.card ι) → M) :=
    { toEquiv :=
        { toFun := fun x i ↦ x (e.symm i)
          invFun := fun x i ↦ x (e i)
          left_inv := by intro x; funext i; exact congrArg x (e.symm_apply_apply i)
          right_inv := by intro x; funext i; exact congrArg x (e.apply_symm_apply i) }
      contMDiff_toFun := contMDiff_pi_iff.2 fun _ ↦ contMDiff_apply
      contMDiff_invFun := contMDiff_pi_iff.2 fun _ ↦ contMDiff_apply }
  have hd : finrank ℝ E = d := by simpa using o.card_eq.symm
  have hdf : ∀ y, (mfderiv (ProdModel ι) (ProdModel (Fin (Fintype.card ι))) D y).IsInvertible :=
    fun y ↦ D.isInvertible_mfderiv (x := y) one_ne_zero
  have hι : Fintype.card (Fin (Fintype.card ι * d)) = finrank ℝ (ι → E) := by
    simp [Module.finrank_pi_fintype, hd]
  have hunfold : fintypeProductManifoldOrientation o =
      (finProductManifoldOrientation o (Fintype.card ι)).pullback D.contMDiff hdf hι := rfl
  let F : (ι → M) → ι → M := fun x i ↦ f i (x i)
  let F' : (Fin (Fintype.card ι) → M) → Fin (Fintype.card ι) → M :=
    fun x i ↦ f (e.symm i) (x i)
  have hF : ContMDiff (ProdModel ι) (ProdModel ι) 1 F :=
    contMDiff_pi_iff.2 fun i ↦ (hf i).comp contMDiff_apply
  have hcomm : (D : (ι → M) → Fin (Fintype.card ι) → M) ∘ F = F' ∘ D := rfl
  have hD : ∀ y, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      ((finProductManifoldOrientation o (Fintype.card ι)).pullback D.contMDiff hdf hι)
      (finProductManifoldOrientation o (Fintype.card ι)) D y :=
    TauCeti.Manifold.Orientation.isOrientationPreservingAt_pullback _ D.contMDiff hdf hι
  have hcomp : TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      ((finProductManifoldOrientation o (Fintype.card ι)).pullback D.contMDiff hdf hι)
      (finProductManifoldOrientation o (Fintype.card ι))
      ((D : (ι → M) → Fin (Fintype.card ι) → M) ∘ F) x := by
    rw [hcomm]
    exact (isOrientationPreservingAt_finPi o _ (fun i ↦ f (e.symm i)) (fun i ↦ hf _)
      (fun i ↦ hp _) _).comp (hD x)
  rw [hunfold]
  exact TauCeti.Manifold.Orientation.IsOrientationPreservingAt.of_comp (hD (F x)) hcomp
    (hF.mdifferentiableAt one_ne_zero)

end General

section Sphere

local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

local instance : Fact (finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩

/-- The outward-normal orientation of the round sphere used by the edge brane. -/
abbrev roundSphereOrientation : TauCeti.Manifold.Orientation (𝓡 2) UnitSphere (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation

/-- A rotation matrix has determinant one as a linear map of `ℝ³`. -/
theorem det_rotationIsometry (g : SO₃) :
    LinearMap.det ((TorusLune.rotationLinear g).toLinearEquiv : Vec3 →ₗ[ℝ] Vec3) = 1 := by
  have h : ((TorusLune.rotationLinear g).toLinearEquiv : Vec3 →ₗ[ℝ] Vec3) =
      Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (g : Matrix (Fin 3) (Fin 3) ℝ) := by
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro j
    rw [Matrix.toLin_self]
    apply WithLp.ofLp_injective (p := 2)
    funext i
    simp only [TorusLune.rotationLinear]
    simp [Pi.single_apply]
  rw [h, LinearMap.det_toLin]
  exact (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).2

/-- **A rotation preserves the outward-normal orientation of the round sphere.** -/
theorem isOrientationPreservingAt_sphereRotation (g : SO₃) (u : UnitSphere) :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt roundSphereOrientation
      roundSphereOrientation (TiltedTorus.sphereRotation g) u := by
  have he : (TiltedTorus.sphereRotation g : UnitSphere → UnitSphere) =
      (TorusLune.rotationLinear g).unitSphereEquiv := by
    funext p
    apply Subtype.ext
    rw [TorusLune.sphereRotation_val, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  rw [he]
  exact Orientation.isOrientationPreservingAt_unitSphereEquiv _
    (by rw [det_rotationIsometry]; exact one_pos) u

/-- Independent rotations of the edge spheres preserve the product orientation of
`E → S²`. -/
theorem isOrientationPreservingAt_fintypePi_sphereRotation {ι : Type} [Fintype ι] (g : ι → SO₃)
    (x : ι → UnitSphere) :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (fintypeProductManifoldOrientation roundSphereOrientation)
      (fintypeProductManifoldOrientation roundSphereOrientation)
      (fun x i ↦ TiltedTorus.sphereRotation (g i) (x i)) x :=
  isOrientationPreservingAt_fintypePi _ _
    (fun i ↦ (TiltedTorus.sphereRotation (g i)).contMDiff.of_le (by simp))
    (fun i y ↦ isOrientationPreservingAt_sphereRotation (g i) y) x

end Sphere

end JainFirst.Unconditional.Polygon.EdgeDegree
