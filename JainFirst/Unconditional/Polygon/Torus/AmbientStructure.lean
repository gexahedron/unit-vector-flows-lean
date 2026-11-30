module

public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
public import JainFirst.TiltedTorusRotations
public import JainFirst.Native.SliceBlockGeometry
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization

/-!
# The ambient complex structure of a height pair (gate2-torus, package G3, first part)

For a height pair `pair₀ X Y` (`J_t = J₀` at every time) the ambient extension
`roundSpatialAmbientStructure (Dart E) (pair₀ X Y).complexStructure` used by the spatial strip
coefficients is independent of time (`roundSpatialAmbientStructure_height_time`), and squares to
`-1` on the physical tangent spaces of the sphere product
(`roundSpatialAmbientStructure_height_sq`), and is equivariant under independent rotations of the
sphere factors (`roundSpatialAmbientStructure_height_rotation`):
`Jᵃ(t, ρ y)(ρ w) = ρ(Jᵃ(t, y) w)` on the normalization domain, `ρ = ambientRotation g`. These are the
structural facts of package G3 in research/agents/gate2_torus/STATE.md (the infinitesimal form along
the height flow is obtained by differentiating the equivariance in the rotation parameter).
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Polygon.Torus

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Ambient" => (D → Vec3)
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "P" => (D → UnitSphere)
local notation "Iₐ" => 𝓘(ℝ, Ambient)

/-- The ambient structure of a height pair does not depend on time. -/
theorem roundSpatialAmbientStructure_height_time (X Y : Option V2.Label) (t t' : ℝ)
    (y : Ambient) :
    roundSpatialAmbientStructure D (pair₀ X Y).complexStructure (t, y) =
      roundSpatialAmbientStructure D (pair₀ X Y).complexStructure (t', y) := by
  unfold roundSpatialAmbientStructure spatialAmbientStructure
  rw [roundGraphHeightPairData_complexStructure, roundGraphHeightPairData_complexStructure]

/-- On a physical tangent vector of the sphere product the ambient structure of a height pair
squares to `-1`. -/
theorem roundSpatialAmbientStructure_height_sq (X Y : Option V2.Label) (t : ℝ)
    (x : D → UnitSphere) (v : TangentSpace Iₛ x) :
    roundSpatialAmbientStructure D (pair₀ X Y).complexStructure (t, sphereProductInclusion D x)
        (roundSpatialAmbientStructure D (pair₀ X Y).complexStructure (t, sphereProductInclusion D x)
          (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) x v)) =
      -mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) x v := by
  rw [roundSpatialAmbientStructure_apply_inclusion, roundSpatialAmbientStructure_apply_inclusion,
    roundGraphHeightPairData_complexStructure, ← map_neg]
  congr 1
  exact (potentialProductStructure D).apply_apply x v

/-! ### Rotation equivariance -/

/-- A rotation of `ℝ³` as a linear isometry. -/
def rotationIsometry (g : SO₃) : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv
    (⟨g.val, g.property.1⟩ : Matrix.orthogonalGroup (Fin 3) ℝ)

theorem coe_sphereRotation (g : SO₃) (p : UnitSphere) :
    (TiltedTorus.sphereRotation g p : Vec3) = rotationIsometry g (p : Vec3) := by
  apply WithLp.ofLp_injective (p := 2)
  rw [TiltedTorus.sphereRotation_coordinates]
  simp only [rotationIsometry, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp]

/-- Independent rotations of the ambient space of the sphere product. -/
def ambientRotation (g : D → SO₃) : Ambient →L[ℝ] Ambient :=
  ContinuousLinearMap.pi fun d ↦
    (rotationIsometry (g d)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj d)

omit [Fintype E] in
theorem ambientRotation_apply (g : D → SO₃) (y : Ambient) (d : D) :
    ambientRotation g y d = rotationIsometry (g d) (y d) := by
  simp [ambientRotation]

theorem sphereProductInclusion_productRotation (g : D → SO₃) (x : P) :
    sphereProductInclusion D (TiltedTorus.productRotation g x) =
      ambientRotation g (sphereProductInclusion D x) := by
  funext d
  exact coe_sphereRotation (g d) (x d)

theorem coe_sphereProductNormalize {y : Ambient} (hy : y ∈ sphereProductAmbientOpen D) (d : D) :
    (sphereProductNormalize D y d : Vec3) = NormedSpace.normalize (y d) := by
  let y' : sphereProductAmbientOpen D := ⟨y, hy⟩
  have h := Subtype.val_injective.extend_apply (sphereProductNormalizeOpen D)
    (fun _ ↦ ambientDefaultSpherePoint D) y'
  change sphereProductNormalize D y = sphereProductNormalizeOpen D y' at h
  rw [h]
  rfl

theorem ambientRotation_mem {y : Ambient} (hy : y ∈ sphereProductAmbientOpen D) (g : D → SO₃) :
    ambientRotation g y ∈ sphereProductAmbientOpen D := by
  intro d
  rw [ambientRotation_apply]
  exact (map_ne_zero_iff _ (rotationIsometry (g d)).injective).mpr (hy d)

theorem sphereProductNormalize_ambientRotation {y : Ambient}
    (hy : y ∈ sphereProductAmbientOpen D) (g : D → SO₃) :
    sphereProductNormalize D (ambientRotation g y) =
      TiltedTorus.productRotation g (sphereProductNormalize D y) := by
  funext d
  apply Subtype.ext
  change (sphereProductNormalize D (ambientRotation g y) d : Vec3) =
    (TiltedTorus.sphereRotation (g d) (sphereProductNormalize D y d) : Vec3)
  rw [coe_sphereProductNormalize (ambientRotation_mem hy g), coe_sphereRotation,
    coe_sphereProductNormalize hy, ambientRotation_apply]
  simp only [NormedSpace.normalize, LinearIsometryEquiv.norm_map, map_smul]

/-- **Rotation equivariance of the ambient structure of a height pair.** -/
theorem roundSpatialAmbientStructure_height_rotation (X Y : Option V2.Label) (t : ℝ)
    (g : D → SO₃) {y : Ambient} (hy : y ∈ sphereProductAmbientOpen D) (w : Ambient) :
    roundSpatialAmbientStructure D (pair₀ X Y).complexStructure (t, ambientRotation g y)
        (ambientRotation g w) =
      ambientRotation g (roundSpatialAmbientStructure D (pair₀ X Y).complexStructure (t, y) w) := by
  have ho := (sphereProductAmbientOpen D).isOpen
  have hρy := ambientRotation_mem hy g
  have hNd (z : Ambient) (hz : z ∈ sphereProductAmbientOpen D) :
      MDifferentiableAt Iₐ Iₛ (sphereProductNormalize D) z :=
    (((contMDiffOn_sphereProductNormalize D) _ hz).contMDiffAt (ho.mem_nhds hz)).mdifferentiableAt
      (by simp)
  have hid (x : P) : MDifferentiableAt Iₛ Iₐ (sphereProductInclusion D) x :=
    (sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp)
  have hRd (x : P) : MDifferentiableAt Iₛ Iₛ (TiltedTorus.productRotation g) x :=
    (TiltedTorus.productRotation g).mdifferentiable (by simp) x
  have hρd (z : Ambient) : MDifferentiableAt Iₐ Iₐ (ambientRotation g) z :=
    (ambientRotation g).differentiableAt.mdifferentiableAt
  have hρ' (z : Ambient) : mfderiv Iₐ Iₐ (ambientRotation g) z = ambientRotation g := by
    rw [mfderiv_eq_fderiv]
    exact (ambientRotation g).fderiv
  have hN : sphereProductNormalize D (ambientRotation g y) =
      TiltedTorus.productRotation g (sphereProductNormalize D y) :=
    sphereProductNormalize_ambientRotation hy g
  have hNe : sphereProductNormalize D ∘ ambientRotation g =ᶠ[nhds y]
      TiltedTorus.productRotation g ∘ sphereProductNormalize D := by
    filter_upwards [ho.mem_nhds hy] with z hz
    exact sphereProductNormalize_ambientRotation hz g
  have hNder : mfderiv Iₐ Iₛ (sphereProductNormalize D) (ambientRotation g y) (ambientRotation g w) =
      mfderiv Iₛ Iₛ (TiltedTorus.productRotation g) (sphereProductNormalize D y)
        (mfderiv Iₐ Iₛ (sphereProductNormalize D) y w) := by
    have h1 := mfderiv_comp y (hNd _ hρy) (hρd y)
    have h2 := mfderiv_comp y (hRd (sphereProductNormalize D y)) (hNd y hy)
    have h3 := hNe.mfderiv_eq (I := Iₐ) (I' := Iₛ)
    rw [hρ'] at h1
    exact congrArg (fun L ↦ L w) (h1.symm.trans (h3.trans h2))
  have hider (x : P) (v : TangentSpace Iₛ x) :
      mfderiv Iₛ Iₐ (sphereProductInclusion D) (TiltedTorus.productRotation g x)
          (mfderiv Iₛ Iₛ (TiltedTorus.productRotation g) x v) =
        ambientRotation g (mfderiv Iₛ Iₐ (sphereProductInclusion D) x v) := by
    have hiR : sphereProductInclusion D ∘ TiltedTorus.productRotation g =
        ambientRotation g ∘ sphereProductInclusion D :=
      funext fun x ↦ sphereProductInclusion_productRotation g x
    have h1 := mfderiv_comp x (hid (TiltedTorus.productRotation g x)) (hRd x)
    have h2 := mfderiv_comp x (hρd (sphereProductInclusion D x)) (hid x)
    rw [hiR] at h1
    rw [hρ'] at h2
    exact congrArg (fun L ↦ L v) (h1.symm.trans h2)
  have hJ (x : P) (v : TangentSpace Iₛ x) :
      mfderiv Iₛ Iₛ (TiltedTorus.productRotation g) x (potentialProductStructure D x v) =
        potentialProductStructure D (TiltedTorus.productRotation g x)
          (mfderiv Iₛ Iₛ (TiltedTorus.productRotation g) x v) := by
    have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply (TiltedTorus.productRotation g)
      (potentialProductStructure D) x v
    rwa [TiltedTorus.pullback_productRotation_J₀ g] at h
  have key : ∀ (p q : P) (_ : p = q) (Z : Dart E → EuclideanSpace ℝ (Fin 2)),
      mfderiv Iₛ Iₐ (sphereProductInclusion D) p (potentialProductStructure D p Z) =
        mfderiv Iₛ Iₐ (sphereProductInclusion D) q (potentialProductStructure D q Z) := by
    intro p q h Z
    subst h
    rfl
  have hA (z v : Ambient) :
      roundSpatialAmbientStructure D (pair₀ X Y).complexStructure (t, z) v =
        mfderiv Iₛ Iₐ (sphereProductInclusion D) (sphereProductNormalize D z)
          (potentialProductStructure D (sphereProductNormalize D z)
            (mfderiv Iₐ Iₛ (sphereProductNormalize D) z v)) := by
    unfold roundSpatialAmbientStructure spatialAmbientStructure
    simp only [roundGraphHeightPairData_complexStructure]
    rfl
  rw [hA, hA, hNder, key _ _ hN, ← hJ, hider]

/-! ### Block form -/

open scoped Classical in
/-- The `d`-th component of the derivative of the normalization only sees the `d`-th
coordinate of the point and of the direction. -/
theorem mfderiv_sphereProductNormalize_component {y y' : Ambient}
    (hy : y ∈ sphereProductAmbientOpen D) (hy' : y' ∈ sphereProductAmbientOpen D) (d : D)
    (hyd : y d = y' d) (W : Ambient) :
    (mfderiv Iₐ Iₛ (sphereProductNormalize D) y W : Dart E → EuclideanSpace ℝ (Fin 2)) d =
      (mfderiv Iₐ Iₛ (sphereProductNormalize D) y' (Pi.single d (W d)) :
        Dart E → EuclideanSpace ℝ (Fin 2)) d := by
  have ho := (sphereProductAmbientOpen D).isOpen
  have hNd (z : Ambient) (hz : z ∈ sphereProductAmbientOpen D) :
      MDifferentiableAt Iₐ Iₛ (sphereProductNormalize D) z :=
    (((contMDiffOn_sphereProductNormalize D) _ hz).contMDiffAt (ho.mem_nhds hz)).mdifferentiableAt
      (by simp)
  have hcomp (z : Ambient) (hz : z ∈ sphereProductAmbientOpen D) (j : D) :
      MDifferentiableAt Iₐ (𝓡 2) (fun z ↦ sphereProductNormalize D z j) z :=
    (mdifferentiableAt_pi_iff.1 (hNd z hz)) j
  have hpi (z : Ambient) (hz : z ∈ sphereProductAmbientOpen D) (V : Ambient) :
      (mfderiv Iₐ Iₛ (sphereProductNormalize D) z V : Dart E → EuclideanSpace ℝ (Fin 2)) d =
        mfderiv Iₐ (𝓡 2) (fun z ↦ sphereProductNormalize D z d) z V := by
    rw [TauCeti.mfderiv_pi (hcomp z hz)]
    rfl
  let L : Ambient →L[ℝ] Ambient :=
    (ContinuousLinearMap.single ℝ (fun _ : D ↦ Vec3) d).comp (ContinuousLinearMap.proj d)
  let A : Ambient → Ambient := fun z ↦ Function.update y' d (z d)
  have hA : A = fun z ↦ (y' - Pi.single d (y' d)) + L z := by
    funext z j
    by_cases hj : j = d
    · subst hj
      simp [A, L]
    · simp [A, L, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  have hAd : HasFDerivAt A L y := by
    rw [hA]
    exact L.hasFDerivAt.const_add _
  have hAy : A y = y' := by
    funext j
    by_cases hj : j = d
    · subst hj
      simp [A, hyd]
    · simp [A, Function.update_of_ne hj]
  have hAmem (z : Ambient) (hz : z ∈ sphereProductAmbientOpen D) :
      A z ∈ sphereProductAmbientOpen D := by
    intro j
    by_cases hj : j = d
    · subst hj
      simpa [A] using hz j
    · simpa [A, Function.update_of_ne hj] using hy' j
  have hEq : (fun z ↦ sphereProductNormalize D z d) =ᶠ[nhds y]
      (fun z ↦ sphereProductNormalize D z d) ∘ A := by
    filter_upwards [ho.mem_nhds hy] with z hz
    apply Subtype.ext
    change (sphereProductNormalize D z d : Vec3) = (sphereProductNormalize D (A z) d : Vec3)
    rw [coe_sphereProductNormalize hz, coe_sphereProductNormalize (hAmem z hz)]
    simp [A]
  have hchain := mfderiv_comp y (hAy ▸ hcomp y' hy' d : MDifferentiableAt Iₐ (𝓡 2)
    (fun z ↦ sphereProductNormalize D z d) (A y)) hAd.differentiableAt.mdifferentiableAt
  have key2 : ∀ (p : Ambient) (_ : p = y') (V : Ambient),
      (mfderiv Iₐ (𝓡 2) (fun z ↦ sphereProductNormalize D z d) p V : EuclideanSpace ℝ (Fin 2)) =
        mfderiv Iₐ (𝓡 2) (fun z ↦ sphereProductNormalize D z d) y' V := by
    intro p h V
    subst h
    rfl
  have hAm : mfderiv Iₐ Iₐ A y = L := hAd.hasMFDerivAt.mfderiv
  rw [hpi y hy, hEq.mfderiv_eq (I := Iₐ) (I' := 𝓡 2), hchain]
  change mfderiv Iₐ (𝓡 2) (fun z ↦ sphereProductNormalize D z d) (A y) (mfderiv Iₐ Iₐ A y W) = _
  rw [hAm, key2 _ hAy, hpi y' hy']
  rfl

open scoped Classical in
/-- **Block form of the ambient structure of a height pair.** The `d`-th component of
`Jᵃ(t, y) W` only depends on `y d` and `W d`. -/
theorem roundSpatialAmbientStructure_height_component (X Y : Option V2.Label) (t : ℝ)
    {y y' : Ambient} (hy : y ∈ sphereProductAmbientOpen D) (hy' : y' ∈ sphereProductAmbientOpen D)
    (d : D) (hyd : y d = y' d) (W : Ambient) :
    roundSpatialAmbientStructure D (pair₀ X Y).complexStructure (t, y) W d =
      roundSpatialAmbientStructure D (pair₀ X Y).complexStructure (t, y') (Pi.single d (W d)) d := by
  have hN : sphereProductNormalize D y d = sphereProductNormalize D y' d := by
    apply Subtype.ext
    rw [coe_sphereProductNormalize hy, coe_sphereProductNormalize hy', hyd]
  have hA (z v : Ambient) :
      roundSpatialAmbientStructure D (pair₀ X Y).complexStructure (t, z) v =
        mfderiv Iₛ Iₐ (sphereProductInclusion D) (sphereProductNormalize D z)
          (potentialProductStructure D (sphereProductNormalize D z)
            (mfderiv Iₐ Iₛ (sphereProductNormalize D) z v)) := by
    unfold roundSpatialAmbientStructure spatialAmbientStructure
    simp only [roundGraphHeightPairData_complexStructure]
    rfl
  rw [hA, hA, sphereProductInclusion_mfderiv_apply, sphereProductInclusion_mfderiv_apply,
    JainFirst.Native.Slice.Block.productStructure_apply,
    JainFirst.Native.Slice.Block.productStructure_apply,
    mfderiv_sphereProductNormalize_component hy hy' d hyd W]
  have key : ∀ (p q : UnitSphere) (_ : p = q) (Z : EuclideanSpace ℝ (Fin 2)),
      mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3) p (TiltedTorus.sphereStructure p Z) =
        mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3) q (TiltedTorus.sphereStructure q Z) := by
    intro p q h Z
    subst h
    rfl
  exact key _ _ hN _

end JainFirst.Unconditional.Polygon.Torus
