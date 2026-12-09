module

public import JainFirst.Floer.V5.Coefficients
public import JainFirst.TiltedTorusTransport
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V5.Coefficients
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V4.Cards.PotentialTorusModuli

/-!
# Actual evaluation fibres on the placed torus

The existing diffeomorphism naturality transports the complete Maslov-two fibre and
its relative classes. The resulting hemisphere parametrization proves finiteness at
every placed point for every placement preserving the fixed product structure.
-/

public noncomputable section

open CategoryTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V5

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype E] (G : Graph V E) (g : TorusPlacement E)

private theorem mapsTo_torus : MapsTo g (cliffordTorus (Dart E))
    (placedLabels G g .torus) := fun _ hp ↦ ⟨_, hp, rfl⟩

private theorem mapsTo_inverse_torus : MapsTo g.symm (placedLabels G g .torus)
    (cliffordTorus (Dart E)) := by
  rintro _ ⟨p, hp, rfl⟩
  simpa using hp

/-- The actual placement induces an integral linear equivalence of relative disc classes. -/
def torusClassEquiv : DiscClass (cliffordTorus (Dart E)) ≃ₗ[ℤ]
    DiscClass (placedLabels G g .torus) :=
  TiltedTorus.classEquiv g (mapsTo_torus G g) (mapsTo_inverse_torus G g)

/-- Reading a placed class back undoes the actual forward pair map. -/
theorem torusPairInverse_map (B : DiscClass (cliffordTorus (Dart E))) :
    TopPair.singularHomologyMap (torusPairInverse G g) Zₘ 2
      (TopPair.singularHomologyMap (torusPairMap G g) Zₘ 2 B) = B :=
  TiltedTorus.classMap_symm g (mapsTo_torus G g) (mapsTo_inverse_torus G g) B

/-- The transported Maslov pairing takes its original value on every moved class. -/
theorem torusMaslov_map (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle))
    (he : V3.TorusCoordinates e) (B : DiscClass (cliffordTorus (Dart E))) :
    torusMaslov G g e he (TopPair.singularHomologyMap (torusPairMap G g) Zₘ 2 B) =
      V3.torusMaslov e he B := by
  unfold torusMaslov
  rw [torusPairInverse_map]

private def changeStructure {J K : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    {L : Set (Dart E → UnitSphere)} (h : J = K) (μ : DiscClass L → ℤ) (p : L) :
    MaslovTwoEvaluationFiber J μ p ≃ MaslovTwoEvaluationFiber K μ p :=
  h ▸ Equiv.refl _

private theorem changeStructure_class {J K : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    {L : Set (Dart E → UnitSphere)} (h : J = K) (μ : DiscClass L → ℤ) (p : L)
    (u : MaslovTwoEvaluationFiber J μ p) :
    (changeStructure h μ p u).1.val = u.1.val := by
  subst K
  rfl

/-- The two hemispheres per factor parametrize all actual placed evaluation solutions. -/
def torusEvaluationEquiv
    (hJ : SmoothAlmostComplexStructure.pullback g (V4.potentialProductStructure (Dart E)) =
      V4.potentialProductStructure (Dart E))
    (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)
    (p : placedLabels G g .torus) :
    (Dart E × Bool) ≃ MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
      (torusMaslov G g e he) p := by
  let p₀ : cliffordTorus (Dart E) := ⟨g.symm p, mapsTo_inverse_torus G g p.property⟩
  let a := V4.torusProductEvaluationEquiv (Fintype.equivFin (Dart E)).symm e he p₀
  have b := TiltedTorus.maslovTwoFiberEquiv g (mapsTo_torus G g)
    (mapsTo_inverse_torus G g) (V4.potentialProductStructure (Dart E))
    (V3.torusMaslov e he) (torusMaslov G g e he) (torusMaslov_map G g e he)
    p₀ p (g.apply_symm_apply p.val).symm
  exact (a.trans (changeStructure hJ.symm (V3.torusMaslov e he) p₀)).trans b

/-- The hemisphere parametrization preserves the exact transported relative class. -/
theorem torusEvaluationEquiv_class
    (hJ : SmoothAlmostComplexStructure.pullback g (V4.potentialProductStructure (Dart E)) =
      V4.potentialProductStructure (Dart E))
    (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)
    (p : placedLabels G g .torus) (v : Dart E × Bool) :
    (torusEvaluationEquiv G g hJ e he p v).1.val =
      torusHemisphereClass G g e he v.1 v.2 := by
  change (torusClassEquiv G g) ((changeStructure hJ.symm (V3.torusMaslov e he)
    ⟨g.symm p, mapsTo_inverse_torus G g p.property⟩
    (V4.torusProductEvaluationEquiv (Fintype.equivFin (Dart E)).symm e he _ v)).1.val) = _
  rw [changeStructure_class, V4.torusProductEvaluationEquiv_class]
  rfl

/-- Finiteness is proved for the full actual fibre at every placed point. -/
theorem finite_torusEvaluationFiber
    (hJ : SmoothAlmostComplexStructure.pullback g (V4.potentialProductStructure (Dart E)) =
      V4.potentialProductStructure (Dart E))
    (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)
    (p : placedLabels G g .torus) :
    Finite (MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
      (torusMaslov G g e he) p) :=
  Finite.of_equiv _ (torusEvaluationEquiv G g hJ e he p)

end JainFirst.Floer.V5
