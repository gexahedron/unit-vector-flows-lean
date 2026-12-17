module

public import JainFirst.Pairwise.MixedStageCobordismRelativeProductRotation
public import JainFirst.Native.SliceBlockGeometry
public import JainFirst.Native.StripAnalysis.StripCompatibleComplexCoordinates
import all JainFirst.Native.SliceBlockGeometry
import all JainFirst.Floer.V4.Cards.PotentialGeometry

/-!
# The pointwise compatible round model in the actual mixed ambient

The actual planar factor, the two distinct trace spheres, and the remaining
round sphere product give one compatible pointwise native form. The chart
differential intertwines this exact componentwise structure with scalar
multiplication by i. No claim is made about a variable perturbed J(t).
-/

public noncomputable section

open Bundle Function Manifold Module Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace
open Native.Slice.Block (productStructure_compatible)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 130000

variable (D : Type) [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Target" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))

/-- The actual componentwise round almost complex structure at a point of
the original fixed-boundary cobordism ambient. -/
def mixedStageCobordismRelativeRoundAt (p : Target D) : AlmostComplexStructure (Rₘ D) :=
  (((AlmostComplexStructure.ofComplexModule ℂ).prod
    ((TiltedTorus.sphereStructure.almostComplexStructureAt p.1.2.1).prod
      (TiltedTorus.sphereStructure.almostComplexStructureAt p.1.2.2))).prod
    ((potentialProductStructure D).almostComplexStructureAt p.2))

/-- The exact linear form on the original real product tangent model. -/
def mixedStageCobordismRelativeProductFormAt (p : Target D) : SymplecticForm (Rₘ D) :=
  ((stdComplexSymplecticForm.prod
    ((isSymplectic_sphereAreaForm.isNondegenerate.symplecticFormAt p.1.2.1).prod
      (isSymplectic_sphereAreaForm.isNondegenerate.symplecticFormAt p.1.2.2))).prod
    ((sphereProductForm_isSymplectic D).isNondegenerate.symplecticFormAt p.2))

theorem mixedStageCobordismRelativeProductFormAt_apply (p : Target D) (x y : Rₘ D) :
    mixedStageCobordismRelativeProductFormAt D p x y = (nativeForm D).eval₂ p x y := by
  let C₀ : SymplecticForm R² := isSymplectic_sphereAreaForm.isNondegenerate.symplecticFormAt p.1.2.1
  let C₁ : SymplecticForm R² := isSymplectic_sphereAreaForm.isNondegenerate.symplecticFormAt p.1.2.2
  let A : SymplecticForm (ℂ × (R² × R²)) := stdComplexSymplecticForm.prod (C₀.prod C₁)
  let B : SymplecticForm (D → R²) := (sphereProductForm_isSymplectic D).isNondegenerate.symplecticFormAt p.2
  change (A.prod B) x y = _
  calc
    _ = A x.1 y.1 + B x.2 y.2 := SymplecticForm.prod_apply A B x y
    _ = (stdComplexSymplecticForm x.1.1 y.1.1 + (C₀.prod C₁) x.1.2 y.1.2) + B x.2 y.2 :=
      congrArg (fun t : ℝ ↦ t + B x.2 y.2) (SymplecticForm.prod_apply stdComplexSymplecticForm
        (C₀.prod C₁) x.1 y.1)
    _ = (stdComplexSymplecticForm x.1.1 y.1.1 + (C₀ x.1.2.1 y.1.2.1 + C₁ x.1.2.2 y.1.2.2)) +
        B x.2 y.2 := congrArg (fun t : ℝ ↦ (stdComplexSymplecticForm x.1.1 y.1.1 + t) +
          B x.2 y.2) (SymplecticForm.prod_apply C₀ C₁ x.1.2 y.1.2)
    _ = (stdComplexSymplecticForm x.1.1 y.1.1 +
          (sphereAreaForm.eval₂ p.1.2.1 x.1.2.1 y.1.2.1 +
            sphereAreaForm.eval₂ p.1.2.2 x.1.2.2 y.1.2.2)) + (sphereProductForm D).eval₂ p.2 x.2 y.2 :=
      congrArg₂ (fun a b : ℝ ↦ a + b)
        (congrArg (fun z : ℝ ↦ stdComplexSymplecticForm x.1.1 y.1.1 + z)
          (congrArg₂ (fun a b : ℝ ↦ a + b)
            (SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply
              isSymplectic_sphereAreaForm.isNondegenerate p.1.2.1 x.1.2.1 y.1.2.1)
            (SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply
              isSymplectic_sphereAreaForm.isNondegenerate p.1.2.2 x.1.2.2 y.1.2.2)))
        (SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply
          (sphereProductForm_isSymplectic D).isNondegenerate p.2 x.2 y.2)
    _ = _ := by
      simp only [SmoothTwoForm.eval₂_prod, Manifold.tangentSpaceProdEquiv_apply,
        SymplecticForm.constSmooth_apply]

/-- At every actual point all four native factors give a single compatible
form and round complex structure on the full real product. -/
theorem mixedStageCobordismRelativeProductFormAt_compatible (p : Target D) :
    (mixedStageCobordismRelativeProductFormAt D p).Compatible
      (mixedStageCobordismRelativeRoundAt D p) := by
  rw [mixedStageCobordismRelativeProductFormAt, mixedStageCobordismRelativeRoundAt]
  exact SymplecticForm.prod_compatible
    (SymplecticForm.prod_compatible stdComplexSymplecticForm_compatible
      (SymplecticForm.prod_compatible
        (Native.Slice.Block.sphere_compatible.compatibleAt p.1.2.1)
        (Native.Slice.Block.sphere_compatible.compatibleAt p.1.2.2)))
    ((productStructure_compatible D).compatibleAt p.2)

/-- The literal native coordinate differential reads the full compatible
product structure as multiplication by i. -/
theorem mixedStageCobordismRelativeRoundAt_readout (p : Target D) (x : Rₘ D) :
    mixedStageCobordismRelativeComplexCoordinateFrame D p (mixedStageCobordismRelativeRoundAt D p x) =
      Complex.I • mixedStageCobordismRelativeComplexCoordinateFrame D p x := by
  let Jc := AlmostComplexStructure.ofComplexModule ℂ
  let J₀ : AlmostComplexStructure R² := TiltedTorus.sphereStructure.almostComplexStructureAt p.1.2.1
  let J₁ : AlmostComplexStructure R² := TiltedTorus.sphereStructure.almostComplexStructureAt p.1.2.2
  let Jr : AlmostComplexStructure (D → R²) := (potentialProductStructure D).almostComplexStructureAt p.2
  let A := Jc.prod (J₀.prod J₁)
  have hJ : mixedStageCobordismRelativeRoundAt D p x =
      ((Complex.I • x.1.1,
        (TiltedTorus.sphereStructure p.1.2.1 x.1.2.1,
          TiltedTorus.sphereStructure p.1.2.2 x.1.2.2)),
        potentialProductStructure D p.2 x.2) := by
    change A.prod Jr x = _
    calc
      _ = (A x.1, Jr x.2) := AlmostComplexStructure.prod_apply A Jr x
      _ = ((Jc x.1.1, (J₀.prod J₁) x.1.2), Jr x.2) := congrArg
        (fun z : ℂ × (R² × R²) ↦ (z, Jr x.2))
        (AlmostComplexStructure.prod_apply Jc (J₀.prod J₁) x.1)
      _ = ((Jc x.1.1, (J₀ x.1.2.1, J₁ x.1.2.2)), Jr x.2) := congrArg
        (fun z : R² × R² ↦ ((Jc x.1.1, z), Jr x.2))
        (AlmostComplexStructure.prod_apply J₀ J₁ x.1.2)
      _ = _ := congrArg₂ Prod.mk
        (congrArg₂ Prod.mk (AlmostComplexStructure.ofComplexModule_apply x.1.1)
          (congrArg₂ Prod.mk
            (TiltedTorus.sphereStructure.almostComplexStructureAt_apply p.1.2.1 x.1.2.1)
            (TiltedTorus.sphereStructure.almostComplexStructureAt_apply p.1.2.2 x.1.2.2)))
        ((potentialProductStructure D).almostComplexStructureAt_apply p.2 x.2)
  rw [hJ, mixedStageCobordismRelativeComplexCoordinateFrame_prod,
    mixedStageCobordismRelativeComplexCoordinateFrame_prod]
  change ((Complex.I • x.1.1,
      (mixedStageCobordismRelativeSphereCoordinateFrame p.1.2.1
          (TiltedTorus.sphereStructure p.1.2.1 x.1.2.1),
        mixedStageCobordismRelativeSphereCoordinateFrame p.1.2.2
          (TiltedTorus.sphereStructure p.1.2.2 x.1.2.2))),
      sphereProductComplexCoordinateFrame D p.2 (potentialProductStructure D p.2 x.2)) = _
  rw [mixedStageCobordismRelativeSphereCoordinateFrame_intertwines,
    mixedStageCobordismRelativeSphereCoordinateFrame_intertwines,
    sphereProductComplexCoordinateFrame_intertwines]
  rfl

end JainFirst.Pairwise
