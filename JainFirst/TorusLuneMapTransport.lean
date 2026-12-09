module

public import JainFirst.TorusLuneEmbeddings
public import JainFirst.TorusLuneSymmetry
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Transport of native map transversality

This identifies the transported-fibre formulation with the existing coproduct
formulation and transports it under an actual ambient diffeomorphism.
-/

@[expose] public noncomputable section

open Function Module TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold

namespace JainFirst.TorusLune

set_option backward.isDefEq.respectTransparency false

private theorem transported_coprod_surjective_iff
    {A B : Type} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℝ B] [TopologicalSpace B]
    {D : Type} [Fintype D] (x y : D → UnitSphere) (hxy : x = y)
    (f : A →L[ℝ] TangentSpace (sphereProductModel D) x)
    (g : B →L[ℝ] TangentSpace (sphereProductModel D) y) :
    Surjective (((hxy ▸ f) : A →L[ℝ] TangentSpace (sphereProductModel D) y).coprod g) ↔
      Surjective (f.coprod g) := by
  cases hxy
  rfl

variable {A HA X B HB Y D : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace HA]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace HB]
  {IA : ModelWithCorners ℝ A HA} {IB : ModelWithCorners ℝ B HB}
  [TopologicalSpace X] [ChartedSpace HA X]
  [TopologicalSpace Y] [ChartedSpace HB Y] [Fintype D]

/-- Transporting along the common-point equality is equivalent to the existing
coproduct formulation. Both statements concern the same actual derivatives. -/
theorem mapPairTransverse_iff (f : X → D → UnitSphere) (g : Y → D → UnitSphere) :
    MapPairTransverse (IA := IA) (IB := IB) f g ↔
      ∀ p q, f p = g q → Surjective ((mfderiv IA (sphereProductModel D) f p).coprod
        (mfderiv IB (sphereProductModel D) g q)) := by
  constructor
  · intro h p q hpq
    exact (transported_coprod_surjective_iff (f p) (g q) hpq _ _).1 (h p q hpq)
  · intro h p q hpq
    exact (transported_coprod_surjective_iff (f p) (g q) hpq _ _).2 (h p q hpq)

/-- Simultaneous postcomposition preserves native transversality at every common point. -/
theorem MapPairTransverse.postcompose (f : X → D → UnitSphere) (g : Y → D → UnitSphere)
    (hfg : MapPairTransverse (IA := IA) (IB := IB) f g)
    (h : (D → UnitSphere) ≃ₘ⟮sphereProductModel D, sphereProductModel D⟯
      (D → UnitSphere)) :
    MapPairTransverse (IA := IA) (IB := IB) (h ∘ f) (h ∘ g) := by
  apply (mapPairTransverse_iff _ _).2
  intro p q hpq
  have he : f p = g q := h.injective hpq
  exact postcompose_transverse h f g p q he ((mapPairTransverse_iff f g).1 hfg p q he)

end JainFirst.TorusLune
