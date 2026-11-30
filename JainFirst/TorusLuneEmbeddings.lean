module

public import JainFirst.TorusLuneTransverse
public import JainFirst.TorusLuneEmbeddingFacts
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Analysis.Complex.Circle

/-!
# Transversality of the two actual torus embeddings

The complementary defining-map kernels imply surjectivity of the coproduct
of the actual differentials of the two rotated circle-product embeddings.
-/

@[expose] public noncomputable section

open Function Module Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped BigOperators ContDiff Manifold

namespace JainFirst.TorusLune

open TiltedTorus

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
/-- The second torus parametrized by the actual circle product and common rotation. -/
def secondParam {E : Type} [Fintype E] (r : ℝ) (s : Dart E → ℝ) :
    (Dart E → Circle) → (Dart E → UnitSphere) :=
  productRotation (fun _ : Dart E ↦ separatingRotation r) ∘ tiltedParam s

/-- The second parametrization has precisely the support defined by the rotated equations. -/
theorem range_secondParam {E : Type} [Fintype E] (r : ℝ) (s : Dart E → ℝ) :
    range (secondParam r s) = secondTorus r s := by
  rw [secondParam, range_comp, range_tiltedParam, image_cliffordTorus]
  exact image_productTorus r s

/-- The second torus parametrization is smooth. -/
theorem contMDiff_secondParam {E : Type} [Fintype E] (r : ℝ) (s : Dart E → ℝ) :
    ContMDiff (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
      (sphereProductModel (Dart E)) ∞ (secondParam r s) :=
  (productRotation (fun _ : Dart E ↦ separatingRotation r)).contMDiff.comp
    (contMDiff_firstParam s)

/-- The second torus parametrization has injective actual differential. -/
theorem secondParam_derivative_injective {E : Type} [Fintype E] (r : ℝ)
    (s : Dart E → ℝ) (q : Dart E → Circle) :
    Injective (mfderiv (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
      (sphereProductModel (Dart E)) (secondParam r s) q) := by
  let g := productRotation (fun _ : Dart E ↦ separatingRotation r)
  change Injective (mfderiv (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
    (sphereProductModel (Dart E)) (g ∘ tiltedParam s) q)
  rw [g.mfderiv_diffeomorph_comp (by simp)]
  exact (g.isInvertible_mfderiv (by simp)).injective.comp
    (firstParam_derivative_injective s q)

/-- The second torus tangent image lies in its actual defining-map kernel. -/
theorem secondParam_range_le_kernel {E : Type} [Fintype E] (r : ℝ)
    (s : Dart E → ℝ) (q : Dart E → Circle) :
    (mfderiv (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
      (sphereProductModel (Dart E)) (secondParam r s) q).range ≤
      (mvfderiv (sphereProductModel (Dart E)) (secondEquations r s)
        (secondParam r s q)).ker := by
  apply range_le_kernel_of_zero_comp (secondParam r s) (secondEquations r s) q
    ((contMDiff_secondParam r s).mdifferentiableAt (by simp))
    (secondEquations_differentiable r s _)
  funext x
  apply (secondEquations_eq_zero_iff r s _).2
  rw [← range_secondParam]
  exact mem_range_self x

private theorem transported_coprod_surjective
    {A B : Type} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
    [FiniteDimensional ℝ A] [AddCommGroup B] [Module ℝ B] [TopologicalSpace B]
    [FiniteDimensional ℝ B]
    {D : Type} [Fintype D] (x y : D → UnitSphere) (hxy : x = y)
    (f : A →L[ℝ] TangentSpace (sphereProductModel D) x)
    (g : B →L[ℝ] TangentSpace (sphereProductModel D) y)
    (F G : ∀ z, TangentSpace (sphereProductModel D) z →L[ℝ] (D → ℝ))
    (hf : Injective f) (hg : Injective g)
    (hd : finrank ℝ A + finrank ℝ B = finrank ℝ (TangentSpace (sphereProductModel D) y))
    (hcompl : IsCompl (F y).ker (G y).ker)
    (hfr : f.range ≤ (F x).ker) (hgr : g.range ≤ (G y).ker) :
    Surjective (((hxy ▸ f) : A →L[ℝ] TangentSpace (sphereProductModel D) y).coprod g) := by
  cases hxy
  exact coprod_surjective_of_injective_of_disjoint f.toLinearMap g.toLinearMap hf hg hd
    (hcompl.disjoint.mono hfr hgr)

/-- Actual transversality of two maps, with the first differential transported to the
common corner fibre. This is a pointwise statement about their native derivatives. -/
def MapPairTransverse
    {A HA X B HB Y D : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace HA]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace HB]
    {IA : ModelWithCorners ℝ A HA} {IB : ModelWithCorners ℝ B HB}
    [TopologicalSpace X] [ChartedSpace HA X]
    [TopologicalSpace Y] [ChartedSpace HB Y] [Fintype D]
    (f : X → D → UnitSphere) (g : Y → D → UnitSphere) : Prop :=
  ∀ p q (hpq : f p = g q),
    Surjective (((hpq ▸ mfderiv IA (sphereProductModel D) f p) :
      TangentSpace IA p →L[ℝ] TangentSpace (sphereProductModel D) (g q)).coprod
      (mfderiv IB (sphereProductModel D) g q))

private theorem mapPairTransverse_of_compl
    {A HA X B HB Y D : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace HA]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace HB]
    {IA : ModelWithCorners ℝ A HA} {IB : ModelWithCorners ℝ B HB}
    [TopologicalSpace X] [ChartedSpace HA X]
    [TopologicalSpace Y] [ChartedSpace HB Y] [Fintype D]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (f : X → D → UnitSphere) (g : Y → D → UnitSphere)
    (F G : ∀ z, TangentSpace (sphereProductModel D) z →L[ℝ] (D → ℝ))
    (hf : ∀ p, Injective (mfderiv IA (sphereProductModel D) f p))
    (hg : ∀ q, Injective (mfderiv IB (sphereProductModel D) g q))
    (hd : ∀ (p : X) (q : Y), finrank ℝ (TangentSpace IA p) + finrank ℝ (TangentSpace IB q) =
      finrank ℝ (TangentSpace (sphereProductModel D) (g q)))
    (hc : ∀ p q, f p = g q → IsCompl (F (g q)).ker (G (g q)).ker)
    (hfr : ∀ p, (mfderiv IA (sphereProductModel D) f p).range ≤ (F (f p)).ker)
    (hgr : ∀ q, (mfderiv IB (sphereProductModel D) g q).range ≤ (G (g q)).ker) :
    MapPairTransverse (IA := IA) (IB := IB) f g := by
  intro p q hpq
  exact transported_coprod_surjective (f p) (g q) hpq _ _ F G
    (hf p) (hg q) (hd p q) (hc p q hpq) (hfr p) (hgr q)

/-- The actual circle-product embeddings of the two torus supports are transverse. -/
theorem tiltedParam_secondParam_transverse {E : Type} [Fintype E] {r : ℝ} (hr : r ≠ 0)
    (s : Dart E → ℝ) :
    MapPairTransverse (IA := ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
      (IB := ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
      (tiltedParam s) (secondParam r s) := by
  apply mapPairTransverse_of_compl (tiltedParam s) (secondParam r s)
    (fun u ↦ mvfderiv (sphereProductModel (Dart E)) (pencilEquations s) u)
    (fun u ↦ mvfderiv (sphereProductModel (Dart E)) (secondEquations r s) u)
    (firstParam_derivative_injective s) (secondParam_derivative_injective r s)
  · intro p q
    simp [sphereProductModel, finrank_pi_fintype, Dart, Fintype.card_prod]
    omega
  · intro p q hpq
    apply torus_mvfderiv_isCompl hr s
    constructor
    · rw [← hpq]
      change tiltedParam s p ∈ {u | ∀ d, u d ∈ circle (s d)}
      rw [← image_cliffordTorus, ← range_tiltedParam]
      exact mem_range_self p
    · rw [← range_secondParam]
      exact mem_range_self q
  · exact firstParam_range_le_kernel s
  · exact secondParam_range_le_kernel r s

end JainFirst.TorusLune
