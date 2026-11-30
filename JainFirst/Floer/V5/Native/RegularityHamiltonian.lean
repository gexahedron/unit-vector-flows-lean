module

public import JainFirst.Floer.V5_1.Geometry
public import TauCeti.Geometry.Symplectic.Hamiltonian.Localized.Manifold
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.V5_1.Geometry

/-!
# Interior Hamiltonian directions of the actual polygon section

We vary the imaginary coefficient of the Hamiltonian one-form while keeping the
almost complex structure and strip-like ends fixed. The resulting residual is
affine, with derivative `-X_δK`. Intrinsic localized Hamiltonians therefore realize
every residual vector at an arbitrary interior point, also when the map is constant.

These are pointwise statements about the native equation. They impose no Sobolev
surjectivity assumption and do not construct a coherent global perturbation family.
The support may be confined to any prescribed domain/target neighborhood, in particular
a free region disjoint from all boundary collars and ends.
-/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5.Native

section LinearAlgebra

variable {B : Type*} [AddCommGroup B] [Module ℝ B]

/-- A nonzero real rank-one one-form has nonzero antiholomorphic part.
This uses the existing independence of a nonzero vector and its J-image. -/
theorem rankOne_coefficient_not_complexLinear (J : AlmostComplexStructure B)
    {v : B} (hv : v ≠ 0) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    b • v ≠ J (a • v) := by
  intro heq
  have heq' : b • v + (-a) • J v = 0 := by
    rw [J.apply_smul] at heq
    simpa only [neg_smul, ← sub_eq_add_neg, sub_eq_zero] using heq
  obtain ⟨hb, ha⟩ := LinearIndependent.pair_iff.1 (J.linearIndependent_pair hv) b (-a) heq'
  rcases hab with ha' | hb'
  · exact ha' (neg_eq_zero.1 ha)
  · exact hb' hb

end LinearAlgebra

section Polygon

variable {B H M : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace H] {I : ModelWithCorners ℝ B H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : PolygonDomain n} {σ : SmoothTwoForm I M}

/-- The actual polygon CR residual, in its tangent fiber. -/
def polygonResidual (Q : PolygonData d σ) (u : ℂ → M) (z : ℂ) : TangentSpace I (u z) :=
  Q.derivative u z Complex.I - Q.complexStructure z (u z) (Q.derivative u z 1)

/-- Vary only the imaginary Hamiltonian coefficient; all end charts and J are unchanged. -/
def imaginaryVariation (Q : PolygonData d σ) (δK : ℂ → M → ℝ)
    (hδK : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (uncurry δK)) (a : ℝ) :
    PolygonData d σ where
  hamiltonianReal := Q.hamiltonianReal
  hamiltonianImag := fun z ↦ Q.hamiltonianImag z + a • δK z
  smoothReal := Q.smoothReal
  smoothImag := by
    apply (Q.smoothImag.add ((contMDiffOn_const (c := a)).mul hδK.contMDiffOn)).congr
    intro p hp
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  complexStructure := Q.complexStructure
  smoothStructure := Q.smoothStructure
  compatible := Q.compatible
  endChart := Q.endChart
  separatedEnds := Q.separatedEnds

/-- A variation supported in a free domain region preserves both Hamiltonian coefficients
and the almost complex structure at every point outside that region. -/
theorem imaginaryVariation_eq_on_frozen_region (Q : PolygonData d σ)
    (δK : ℂ → M → ℝ)
    (hδK : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (uncurry δK))
    {U : Set ℂ} (hsupport : tsupport (uncurry δK) ⊆ U ×ˢ univ)
    {z : ℂ} (hz : z ∉ U) (a : ℝ) :
    (imaginaryVariation Q δK hδK a).hamiltonianReal z = Q.hamiltonianReal z ∧
      (imaginaryVariation Q δK hδK a).hamiltonianImag z = Q.hamiltonianImag z ∧
      (imaginaryVariation Q δK hδK a).complexStructure z = Q.complexStructure z := by
  refine ⟨rfl, ?_, rfl⟩
  funext m
  have hzero' : uncurry δK (z, m) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (hsupport h).1
  have hzero : δK z m = 0 := hzero'
  simp only [imaginaryVariation, Pi.add_apply, Pi.smul_apply, hzero, smul_zero, add_zero]

private theorem imaginary_mdifferentiable (Q : PolygonData d σ) {z : ℂ}
    (hz : z ∈ d.surface) (p : M) : MDifferentiableAt I 𝓘(ℝ) (Q.hamiltonianImag z) p := by
  have h := Q.smoothImag.comp (I := I) (s := univ)
    (contMDiffOn_const.prodMk contMDiffOn_id)
    (show MapsTo (fun x : M ↦ (z, x)) univ (d.surface ×ˢ univ) from
      fun x _ ↦ ⟨hz, mem_univ x⟩)
  exact (contMDiffOn_univ.1 h).mdifferentiableAt (by simp)

/-- The coefficient dependence of the native residual is exactly affine, without
any assumption on the derivative or nonconstancy of the map. -/
theorem polygonResidual_imaginaryVariation (Q : PolygonData d σ) (u : ℂ → M)
    (δK : ℂ → M → ℝ)
    (hδK : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (uncurry δK))
    {z : ℂ} (hz : z ∈ d.surface) (a : ℝ) :
    polygonResidual (imaginaryVariation Q δK hδK a) u z =
      polygonResidual Q u z - a • σ.hamiltonianVectorField (δK z) (u z) := by
  have hδ : MDifferentiableAt I 𝓘(ℝ) (δK z) (u z) :=
    (hδK.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  simp only [polygonResidual, PolygonData.derivative, imaginaryVariation,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, zero_smul, sub_zero, one_smul]
  rw [σ.hamiltonianVectorField_add_smul (imaginary_mdifferentiable Q hz (u z)) hδ]
  abel

/-- The derivative in an interior Hamiltonian direction is the negative Hamiltonian vector. -/
theorem hasDerivAt_polygonResidual_imaginaryVariation (Q : PolygonData d σ) (u : ℂ → M)
    (δK : ℂ → M → ℝ)
    (hδK : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (uncurry δK))
    {z : ℂ} (hz : z ∈ d.surface) (a : ℝ) :
    HasDerivAt (fun r : ℝ ↦
      (polygonResidual (imaginaryVariation Q δK hδK r) u z : B))
      (-σ.hamiltonianVectorField (δK z) (u z) : B) a := by
  let v : B := σ.hamiltonianVectorField (δK z) (u z)
  let w : B := polygonResidual Q u z
  have hd : HasDerivAt (fun r : ℝ ↦ w - r • v) (-v) a := by
    simpa only [one_smul, id_eq] using
      (((hasDerivAt_id a).smul_const v).const_sub (F := B) w)
  simpa only [polygonResidual_imaginaryVariation Q u δK hδK hz] using hd

variable [FiniteDimensional ℝ B]

/-- Every pointwise native polygon residual direction is realized by an intrinsic smooth
Hamiltonian supported in any prescribed neighborhood. This includes constant maps. -/
theorem exists_localized_polygonResidual_variation (hσ : σ.IsNondegenerate)
    (Q : PolygonData d σ) (u : ℂ → M) {z : ℂ} (hz : z ∈ d.surface)
    (v : TangentSpace I (u z)) {W : Set (ℂ × M)} (hW : W ∈ 𝓝 (z, u z)) :
    ∃ δK : ℂ → M → ℝ,
      ∃ hδK : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (uncurry δK),
        HasCompactSupport (uncurry δK) ∧ tsupport (uncurry δK) ⊆ W ∧ δK z (u z) = 0 ∧
        (∀ a : ℝ, polygonResidual (imaginaryVariation Q δK hδK a) u z =
          polygonResidual Q u z + a • v) ∧
        ∀ a : ℝ, HasDerivAt (fun r : ℝ ↦
          (polygonResidual (imaginaryVariation Q δK hδK r) u z : B)) (v : B) a := by
  obtain ⟨δK, hδK, hc, hs, hzero, hX⟩ :=
    SmoothTwoForm.exists_contMDiff_hamiltonianVectorField_eq
      (J := 𝓘(ℝ, ℂ)) z (u z) (hσ.isInvertible_flat _) (-v) hW
  refine ⟨δK, hδK, hc, hs, hzero, ?_, ?_⟩
  · intro a
    rw [polygonResidual_imaginaryVariation Q u δK hδK hz a, hX,
      smul_neg, sub_neg_eq_add]
  · intro a
    simpa only [hX, neg_neg] using
      hasDerivAt_polygonResidual_imaginaryVariation Q u δK hδK hz a

omit [FiniteDimensional ℝ B] in
/-- The constant-map equation is exactly vanishing of the antiholomorphic part
of the Hamiltonian one-form, rather than vanishing of its full vector field. -/
theorem constant_polygon_equation_iff (Q : PolygonData d σ) (p : M) (z : ℂ) :
    Q.derivative (fun _ ↦ p) z Complex.I =
      Q.complexStructure z p (Q.derivative (fun _ ↦ p) z 1) ↔
    σ.hamiltonianVectorField (Q.hamiltonianImag z) p =
      Q.complexStructure z p (σ.hamiltonianVectorField (Q.hamiltonianReal z) p) := by
  simp only [PolygonData.derivative, mfderiv_const, zero_apply,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, zero_smul, one_smul,
    sub_zero, zero_sub, map_neg, neg_inj]

omit [FiniteDimensional ℝ B] in
/-- The corrected ghost condition holds for K = H times a nonzero real domain one-form
at any point where the Hamiltonian vector of H is nonzero. -/
theorem constant_polygon_equation_ne_of_rankOne (Q : PolygonData d σ) (p : M) (z : ℂ)
    (H : M → ℝ) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hreal : Q.hamiltonianReal z = a • H) (himag : Q.hamiltonianImag z = b • H)
    (hH : σ.hamiltonianVectorField H p ≠ 0) :
    Q.derivative (fun _ ↦ p) z Complex.I ≠
      Q.complexStructure z p (Q.derivative (fun _ ↦ p) z 1) := by
  intro heq
  have h := (constant_polygon_equation_iff Q p z).1 heq
  rw [hreal, himag, σ.hamiltonianVectorField_const_smul,
    σ.hamiltonianVectorField_const_smul] at h
  exact rankOne_coefficient_not_complexLinear
    ((Q.complexStructure z).almostComplexStructureAt p) hH hab
    (by simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using h)

end Polygon

section Hybrid

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : V5.TorusPlacement E}
  (D : V5.HybridFloerGeometry G g) (K : V5_1.InteriorHamiltonians (E := E))

/-- The localized coefficient-direction theorem for exactly the V5.1 native polygon data. -/
theorem exists_native_polygonResidual_variation (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    (u : ℂ → (Dart E → UnitSphere)) {z : ℂ} (hz : z ∈ d.surface)
    (v : TangentSpace (sphereProductModel (Dart E)) (u z))
    {W : Set (ℂ × (Dart E → UnitSphere))} (hW : W ∈ 𝓝 (z, u z)) :
    ∃ δK : ℂ → (Dart E → UnitSphere) → ℝ,
      ∃ hδK : ContMDiff (𝓘(ℝ, ℂ).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞
          (uncurry δK),
        HasCompactSupport (uncurry δK) ∧ tsupport (uncurry δK) ⊆ W ∧ δK z (u z) = 0 ∧
        (∀ a : ℝ, polygonResidual
          (imaginaryVariation (V5_1.polygonData D K n X d) δK hδK a) u z =
            polygonResidual (V5_1.polygonData D K n X d) u z + a • v) ∧
        ∀ a : ℝ, HasDerivAt (fun r : ℝ ↦ (polygonResidual
          (imaginaryVariation (V5_1.polygonData D K n X d) δK hδK r) u z :
            Dart E → EuclideanSpace ℝ (Fin 2))) v a :=
  exists_localized_polygonResidual_variation
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
    (V5_1.polygonData D K n X d) u hz v hW

end Hybrid

end JainFirst.Floer.V5.Native
