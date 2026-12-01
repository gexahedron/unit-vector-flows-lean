module

public import JainFirst.Pairwise.NativeTrineCharacter

@[expose] public section

/-! Antipodal naturality on actual native relative homology. The proof uses
factor-projection degrees and the sphere antipodal theorem, not an ambient
Kunneth decomposition or an antipodal formula for relative intersections. -/

noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Pairwise.CanonicalDoubleWeights
open scoped BigOperators

namespace JainFirst.Pairwise.NativeTrineWeights

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The actual simultaneous antipodal map of the ambient trine product. -/
def trineAmbientAntipode : C(TrineProduct, TrineProduct) :=
  ⟨fun p => (-p.1, -p.2.1, -p.2.2),
    continuous_fst.neg.prodMk (continuous_snd.fst.neg.prodMk continuous_snd.snd.neg)⟩

/-- Antipodal composition preserves the actual native trine zero set. -/
theorem trineAmbientAntipode_mem (p : TrineLevel) :
    trineMomentCoordinates (trineAmbientAntipode p.val) = 0 := by
  apply (trineMomentCoordinates_eq_zero_iff _).2
  apply (trineMoment_eq_zero_iff _).2
  have hp := (trineMoment_eq_zero_iff p.val).1
    ((trineMomentCoordinates_eq_zero_iff p.val).1 p.property)
  change -(p.val.1 : Vec3) + (-(p.val.2.1 : Vec3) + -(p.val.2.2 : Vec3)) = 0
  simpa only [← neg_add, neg_zero] using congrArg Neg.neg hp

/-- The simultaneous antipodal map is an actual map of the native pair. -/
def trineAntipodalPairMap : trinePair ⟶ trinePair :=
  TopPair.ofHom (TopCat.ofHom trineAmbientAntipode)
    (TopCat.ofHom ⟨fun p => ⟨trineAmbientAntipode p.val, trineAmbientAntipode_mem p⟩,
      (trineAmbientAntipode.continuous.comp continuous_subtype_val).subtype_mk _⟩)
    (by ext; rfl)

/-- The actual action on absolute sphere homology. -/
def trineAbsoluteAntipode : IntegralSecondHomology TrineProduct →ₗ[ℤ]
    IntegralSecondHomology TrineProduct :=
  ContinuousMap.singularHomologyMap ℤ 2 trineAmbientAntipode

/-- The actual action on the relative homology of the trine pair. -/
def trineRelativeAntipode : IntegralTrineRelativeSecondHomology →ₗ[ℤ]
    IntegralTrineRelativeSecondHomology :=
  (TopPair.singularHomologyMap trineAntipodalPairMap Zₘ 2).hom

theorem trineAntipode_naturality (s : IntegralSecondHomology TrineProduct) :
    trineRelativeAntipode ((trinePair.singularHomologyπ Zₘ 2).hom s) =
      (trinePair.singularHomologyπ Zₘ 2).hom (trineAbsoluteAntipode s) := by
  have h := TopPair.singularHomologyπ_naturality trineAntipodalPairMap Zₘ 2
  exact (congrArg (fun f => f.hom s) h).symm

theorem nativeTrineDoubleLift_antipode (B : IntegralTrineRelativeSecondHomology) :
    nativeTrineDoubleLift (trineRelativeAntipode B) =
      trineAbsoluteAntipode (nativeTrineDoubleLift B) := by
  exact doubleLift_natural _ nativeTrineInclusion_injective nativeTrineDouble_exists
    trineRelativeAntipode.toAddMonoidHom trineAbsoluteAntipode.toAddMonoidHom
    trineAntipode_naturality B

private theorem projection_antipode (i : Fin 3) :
    (trineSphereProjection i).comp trineAmbientAntipode =
      roundSphereAntipode.comp (trineSphereProjection i) := by
  fin_cases i <;> rfl

private theorem sphere_antipode_apply (s : IntegralSecondHomology UnitSphere) :
    ContinuousMap.singularHomologyMap ℤ 2 roundSphereAntipode s = -s := by
  have h := congrArg (fun f => f.hom s) homologyTwo_antipode
  change ContinuousMap.singularHomologyMap ℤ 2 roundSphereAntipode s = -s at h
  exact h

/-- Each component degree changes sign under the actual antipodal action. -/
theorem trineProjectionDegrees_antipode (s : IntegralSecondHomology TrineProduct) :
    trineProjectionDegrees (trineAbsoluteAntipode s) = -trineProjectionDegrees s := by
  funext i
  change orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 (trineSphereProjection i)
    (ContinuousMap.singularHomologyMap ℤ 2 trineAmbientAntipode s)) =
      -orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 (trineSphereProjection i) s)
  rw [← ContinuousMap.singularHomologyMap_comp, projection_antipode,
    ContinuousMap.singularHomologyMap_comp, sphere_antipode_apply, map_neg]

theorem nativeTrineDoubleDegrees_antipode (B : IntegralTrineRelativeSecondHomology) :
    nativeTrineDoubleDegrees (trineRelativeAntipode B) = -nativeTrineDoubleDegrees B := by
  simp only [nativeTrineDoubleDegrees, AddMonoidHom.comp_apply,
    nativeTrineDoubleLift_antipode]
  exact trineProjectionDegrees_antipode _

/-- Antipodal inversion is proved for the actual native character and actual pair map. -/
theorem nativeTrineCharacter_antipode {K : Type*} [Field K] (lambda : Fin 3 → Kˣ)
    (B : IntegralTrineRelativeSecondHomology) :
    nativeTrineCharacter lambda (trineRelativeAntipode B) = -nativeTrineCharacter lambda B := by
  simp only [nativeTrineCharacter, AddMonoidHom.comp_apply,
    nativeTrineDoubleDegrees_antipode, map_neg]

theorem nativeTrineCharacter_antipode_toMul {K : Type*} [Field K] (lambda : Fin 3 → Kˣ)
    (B : IntegralTrineRelativeSecondHomology) :
    (nativeTrineCharacter lambda (trineRelativeAntipode B)).toMul =
      (nativeTrineCharacter lambda B).toMul⁻¹ := by
  rw [nativeTrineCharacter_antipode]
  rfl

end JainFirst.Pairwise.NativeTrineWeights
