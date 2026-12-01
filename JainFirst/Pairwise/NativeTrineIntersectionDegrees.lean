module

public import JainFirst.TrineIntersectionDegrees
public import JainFirst.Pairwise.NativeTrineCharacter

@[expose] public section

/-! The actual native intersection maps determine the canonical projection degrees.
No relative basis or ambient Kunneth isomorphism is used. -/
noncomputable section
open AlgebraicTopology CategoryTheory TauCeti
namespace JainFirst.Pairwise.NativeTrineWeights
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The native intersection coordinates on every absolute class are sums of projection degrees. -/
theorem nativeTrineIntersection_sphere (s : IntegralSecondHomology TrineProduct) (i : Fin 3) :
    trineIntersection ((trinePair.singularHomologyπ Zₘ 2).hom s) i =
      trineProjectionDegrees s (i + 1) + trineProjectionDegrees s (i + 2) :=
  trineIntersection_sphere_projectionDegrees s i

/-- Twice a native intersection coordinate equals the two complementary doubled degrees. -/
theorem nativeTrineIntersection_double (B : IntegralTrineRelativeSecondHomology) (i : Fin 3) :
    2 * trineIntersection B i = nativeTrineDoubleDegrees B (i + 1) +
      nativeTrineDoubleDegrees B (i + 2) := by
  have h := nativeTrineIntersection_sphere (nativeTrineDoubleLift B) i
  rw [nativeTrineDoubleLift_spec, map_nsmul] at h
  simpa only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, nativeTrineDoubleDegrees_apply] using h

/-- The actual native doubled projection degrees follow directly from the actual intersections. -/
theorem nativeTrineDoubleDegrees_eq_intersections
    (B : IntegralTrineRelativeSecondHomology) (i : Fin 3) :
    nativeTrineDoubleDegrees B i =
      trineIntersection B (i + 1) + trineIntersection B (i + 2) - trineIntersection B i := by
  have h0 := nativeTrineIntersection_double B 0
  have h1 := nativeTrineIntersection_double B 1
  have h2 := nativeTrineIntersection_double B 2
  fin_cases i <;> norm_num at h0 h1 h2 ⊢ <;> omega

end JainFirst.Pairwise.NativeTrineWeights
