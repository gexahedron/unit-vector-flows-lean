module

public import JainFirst.Pairwise.NativeTrineSymmetry

@[expose] public section

/-! Cyclic naturality for the existing native rotation of the trine pair. -/
noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Pairwise.CanonicalDoubleWeights

namespace JainFirst.Pairwise.NativeTrineWeights
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The ambient continuous map of the existing native cyclic pair map. -/
def trineAmbientRotate : C(TrineProduct, TrineProduct) :=
  (TopPair.Hom.fst trinePairRotate).hom

/-- The absolute homology action of the existing native cyclic pair map. -/
def trineAbsoluteRotate : IntegralSecondHomology TrineProduct →ₗ[ℤ]
    IntegralSecondHomology TrineProduct :=
  ContinuousMap.singularHomologyMap ℤ 2 trineAmbientRotate

/-- The relative homology action of the existing native cyclic pair map. -/
def trineRelativeRotate : IntegralTrineRelativeSecondHomology →ₗ[ℤ]
    IntegralTrineRelativeSecondHomology :=
  (TopPair.singularHomologyMap trinePairRotate Zₘ 2).hom

theorem trineRotate_naturality (s : IntegralSecondHomology TrineProduct) :
    trineRelativeRotate ((trinePair.singularHomologyπ Zₘ 2).hom s) =
      (trinePair.singularHomologyπ Zₘ 2).hom (trineAbsoluteRotate s) := by
  have h := TopPair.singularHomologyπ_naturality trinePairRotate Zₘ 2
  exact (congrArg (fun f => f.hom s) h).symm

theorem nativeTrineDoubleLift_rotate (B : IntegralTrineRelativeSecondHomology) :
    nativeTrineDoubleLift (trineRelativeRotate B) =
      trineAbsoluteRotate (nativeTrineDoubleLift B) := by
  exact doubleLift_natural _ nativeTrineInclusion_injective nativeTrineDouble_exists
    trineRelativeRotate.toAddMonoidHom trineAbsoluteRotate.toAddMonoidHom
    trineRotate_naturality B

private theorem projection_rotate (i : Fin 3) :
    (trineSphereProjection i).comp trineAmbientRotate =
      trineSphereProjection (i + 2) := by
  fin_cases i <;> rfl

/-- Projection degrees rotate in the direction of the actual native pair map. -/
theorem trineProjectionDegrees_rotate (s : IntegralSecondHomology TrineProduct) (i : Fin 3) :
    trineProjectionDegrees (trineAbsoluteRotate s) i = trineProjectionDegrees s (i + 2) := by
  change orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 (trineSphereProjection i)
    (ContinuousMap.singularHomologyMap ℤ 2 trineAmbientRotate s)) =
      orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 (trineSphereProjection (i + 2)) s)
  rw [← ContinuousMap.singularHomologyMap_comp, projection_rotate]

/-- The canonical doubled degrees respect the native cyclic factor rotation. -/
theorem nativeTrineDoubleDegrees_rotate (B : IntegralTrineRelativeSecondHomology) (i : Fin 3) :
    nativeTrineDoubleDegrees (trineRelativeRotate B) i = nativeTrineDoubleDegrees B (i + 2) := by
  simp only [nativeTrineDoubleDegrees, AddMonoidHom.comp_apply,
    nativeTrineDoubleLift_rotate]
  exact trineProjectionDegrees_rotate _ i

end JainFirst.Pairwise.NativeTrineWeights
