module

public import JainFirst.Floer.V5.Native.RegularityHamiltonian
import all JainFirst.Floer.V5.Native.RegularityHamiltonian
import all JainFirst.Floer.V5_1.Geometry

/-!
# Finite Hamiltonian jets and affine interior-supported families

Intrinsic localized Hamiltonians realize simultaneous prescribed vectors at finitely
many distinct domain points. Their sum is smooth and compactly supported in the
specified free region. Target points may coincide. Thus the construction applies to
constant polygons and does not require injectivity or nonconstancy of a curve.

Affine combinations of actual interior Hamiltonians preserve the boundary-collar,
end and same-support constraints. Vanishing on strips is preserved separately.
These results concern actual coefficient functions. Extending a local direction
coherently over stable domain moduli, and completing a common parameter space with
the required smooth nonlinear equations, remain separate construction problems.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false

section Localized

variable {B H M : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] [TopologicalSpace H] {I : ModelWithCorners ℝ B H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M}

/-- A single smooth Hamiltonian realizes finitely many independent intrinsic jets.
Only the domain points must be distinct; the target values may coincide. -/
theorem exists_finite_localized_hamiltonian {ι : Type*} [Fintype ι]
    (hσ : σ.IsNondegenerate) (z : ι → ℂ) (hz : Injective z)
    (p : ι → M) (v : ∀ i, TangentSpace I (p i))
    {U : Set ℂ} (hU : IsOpen U) (hzU : ∀ i, z i ∈ U) :
    ∃ K : ℂ → M → ℝ,
      ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (uncurry K) ∧
      HasCompactSupport (uncurry K) ∧ tsupport (uncurry K) ⊆ U ×ˢ univ ∧
      ∀ i, K (z i) (p i) = 0 ∧ σ.hamiltonianVectorField (K (z i)) (p i) = v i := by
  classical
  let W (i : ι) : Set ℂ := U \ z '' ({i}ᶜ : Set ι)
  have hWo (i : ι) : IsOpen (W i) :=
    hU.sdiff ((Set.toFinite ({i}ᶜ : Set ι)).image z).isClosed
  have hzW (i : ι) : z i ∈ W i := by
    refine ⟨hzU i, ?_⟩
    rintro ⟨j, hj, hji⟩
    exact hj (hz hji)
  have hW (i : ι) : W i ×ˢ (univ : Set M) ∈ 𝓝 (z i, p i) :=
    (hWo i |>.prod isOpen_univ).mem_nhds ⟨hzW i, mem_univ _⟩
  choose K hKs hKc hKW hK0 hKv using fun i ↦
    SmoothTwoForm.exists_contMDiff_hamiltonianVectorField_eq (J := 𝓘(ℝ, ℂ))
      (z i) (p i) (hσ.isInvertible_flat _) (v i) (hW i)
  let L : ℂ → M → ℝ := fun w q ↦ ∑ i, K i w q
  have hLs : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (uncurry L) :=
    contMDiff_finsetSum fun i _ ↦ hKs i
  have hsupport : tsupport (uncurry L) ⊆ ⋃ i, tsupport (uncurry (K i)) := by
    apply closure_minimal ?_ (isClosed_iUnion_of_finite fun i ↦ isClosed_tsupport _)
    intro q hq
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    exact mem_iUnion.2 ⟨i, subset_tsupport _ hi⟩
  refine ⟨L, hLs, ?_, ?_, ?_⟩
  · exact (isCompact_iUnion fun i ↦ hKc i).of_isClosed_subset
      (isClosed_tsupport _) hsupport
  · refine hsupport.trans (iUnion_subset fun i ↦ ?_)
    exact (hKW i).trans (prod_mono (sdiff_subset) Subset.rfl)
  · intro i
    have heq : L (z i) = K i (z i) := by
      funext q
      apply Finset.sum_eq_single i
      · intro j _ hji
        change uncurry (K j) (z i, q) = 0
        apply image_eq_zero_of_notMem_tsupport
        intro hj
        have hn := (hKW j hj).1.2
        exact hn ⟨i, by simpa only [mem_compl_iff, mem_singleton_iff] using hji.symm,
          rfl⟩
      · simp
    rw [heq]
    exact ⟨hK0 i, hKv i⟩

/-- Finite prescribed nonzero jets violate the actual constant-map equation after any
nonzero scaling of the imaginary Hamiltonian coefficient of a zero-Hamiltonian datum. -/
theorem finite_constant_polygon_obstruction {ι : Type*} [Fintype ι]
    (hσ : σ.IsNondegenerate) {n : ℕ} {d : PolygonDomain n} (Q : PolygonData d σ)
    (hreal : ∀ w q, Q.hamiltonianReal w q = 0)
    (himag : ∀ w q, Q.hamiltonianImag w q = 0)
    (z : ι → ℂ) (hz : Injective z) (p : ι → M)
    (v : ∀ i, TangentSpace I (p i)) (hv : ∀ i, v i ≠ 0)
    {U : Set ℂ} (hU : IsOpen U) (hUd : U ⊆ d.surface) (hzU : ∀ i, z i ∈ U) :
    ∃ K : ℂ → M → ℝ,
      ∃ hK : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (uncurry K),
        HasCompactSupport (uncurry K) ∧ tsupport (uncurry K) ⊆ U ×ˢ univ ∧
        ∀ a : ℝ, a ≠ 0 → ∀ i,
          polygonResidual (imaginaryVariation Q K hK a) (fun _ ↦ p i) (z i) ≠ 0 := by
  obtain ⟨K, hKs, hKc, hKU, hKv⟩ :=
    exists_finite_localized_hamiltonian hσ z hz p v hU hzU
  refine ⟨K, hKs, hKc, hKU, ?_⟩
  intro a ha i
  have hzero : polygonResidual Q (fun _ ↦ p i) (z i) = 0 := by
    have hr : Q.hamiltonianReal (z i) = fun _ ↦ 0 := funext (hreal _)
    have hi : Q.hamiltonianImag (z i) = fun _ ↦ 0 := funext (himag _)
    simp [polygonResidual, PolygonData.derivative, hr, hi,
      SmoothTwoForm.hamiltonianVectorField_const]
  rw [polygonResidual_imaginaryVariation Q _ K hKs (hUd (hzU i)) a,
    hzero, (hKv i).2, zero_sub, neg_ne_zero]
  exact smul_ne_zero ha (hv i)

end Localized

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)

/-- The actual affine coefficient family, with the almost complex structures and end
charts retained by `V5_1.polygonData`. Smoothness is proved by addition and scaling. -/
def affineInteriorHamiltonians (K L : V5_1.InteriorHamiltonians (E := E)) (a : ℝ) :
    V5_1.InteriorHamiltonians (E := E) where
  realPart n X d z p := K.realPart n X d z p + a * L.realPart n X d z p
  imagPart n X d z p := K.imagPart n X d z p + a * L.imagPart n X d z p
  smoothReal n X d := (K.smoothReal n X d).add
    (contMDiffOn_const.mul (L.smoothReal n X d))
  smoothImag n X d := (K.smoothImag n X d).add
    (contMDiffOn_const.mul (L.smoothImag n X d))

/-- Every affine combination of two interior-supported families is interior supported.
Collar neighborhoods are intersected, and the end threshold is their maximum. -/
theorem interiorSupported_affine
    {K L : V5_1.InteriorHamiltonians (E := E)}
    (hK : V5_1.InteriorSupported D K) (hL : V5_1.InteriorSupported D L) (a : ℝ) :
    V5_1.InteriorSupported D (affineInteriorHamiltonians K L a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n X d z hz
    obtain ⟨U, hU, hKU⟩ := hK.1 n X d z hz
    obtain ⟨W, hW, hLW⟩ := hL.1 n X d z hz
    refine ⟨U ∩ W, inter_mem hU hW, ?_⟩
    intro w hw p
    obtain ⟨hr, hi⟩ := hKU w hw.1 p
    obtain ⟨gr, gi⟩ := hLW w hw.2 p
    simp only [affineInteriorHamiltonians, hr, hi, gr, gi, mul_zero, add_zero,
      and_self]
  · intro n X d i
    obtain ⟨R, hR, hKR⟩ := hK.2.1 n X d i
    obtain ⟨S, hS, hLS⟩ := hL.2.1 n X d i
    refine ⟨max R S, lt_max_of_lt_left hR, ?_⟩
    intro s t hst hlarge p
    obtain ⟨hr, hi⟩ := hKR s t hst (lt_of_le_of_lt (le_max_left _ _) hlarge) p
    obtain ⟨gr, gi⟩ := hLS s t hst (lt_of_le_of_lt (le_max_right _ _) hlarge) p
    simp only [affineInteriorHamiltonians, hr, hi, gr, gi, mul_zero, add_zero,
      and_self]
  · intro n X d hsame z p
    obtain ⟨hr, hi⟩ := hK.2.2 n X d hsame z p
    obtain ⟨gr, gi⟩ := hL.2.2 n X d hsame z p
    simp only [affineInteriorHamiltonians, hr, hi, gr, gi, mul_zero, add_zero,
      and_self]

/-- The zero-Hamiltonian strip convention is preserved by the same affine family. -/
theorem affineInteriorHamiltonians_strip_zero
    {K L : V5_1.InteriorHamiltonians (E := E)}
    (hK : ∀ X d z p, K.realPart 1 X d z p = 0 ∧ K.imagPart 1 X d z p = 0)
    (hL : ∀ X d z p, L.realPart 1 X d z p = 0 ∧ L.imagPart 1 X d z p = 0)
    (a : ℝ) : ∀ X d z p,
      (affineInteriorHamiltonians K L a).realPart 1 X d z p = 0 ∧
      (affineInteriorHamiltonians K L a).imagPart 1 X d z p = 0 := by
  intro X d z p
  obtain ⟨hr, hi⟩ := hK X d z p
  obtain ⟨gr, gi⟩ := hL X d z p
  simp only [affineInteriorHamiltonians, hr, hi, gr, gi, mul_zero, add_zero,
    and_self]

/-- Freezing both coefficient functions at a domain point freezes the actual constant-map
residual there. Equality of their scalar values at just one target point would not suffice. -/
theorem affine_constant_polygonResidual_eq
    (K L : V5_1.InteriorHamiltonians (E := E)) {n : ℕ}
    (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) (z : ℂ)
    (hL : ∀ q, L.realPart n X d z q = 0 ∧ L.imagPart n X d z q = 0)
    (p : Dart E → UnitSphere) (a : ℝ) :
    polygonResidual (V5_1.polygonData D (affineInteriorHamiltonians K L a) n X d)
        (fun _ ↦ p) z =
      polygonResidual (V5_1.polygonData D K n X d) (fun _ ↦ p) z := by
  have hr : (affineInteriorHamiltonians K L a).realPart n X d z =
      K.realPart n X d z := by
    funext q
    simp only [affineInteriorHamiltonians, (hL q).1, mul_zero, add_zero]
  have hi : (affineInteriorHamiltonians K L a).imagPart n X d z =
      K.imagPart n X d z := by
    funext q
    simp only [affineInteriorHamiltonians, (hL q).2, mul_zero, add_zero]
  simp only [polygonResidual, PolygonData.derivative, V5_1.polygonData, hr, hi]

/-- A supported affine family preserves the precise `(0,1)` ghost condition when its
directions vanish at a specified collection of actual nonzero-residual witnesses.
Constructing a coherent base family and such frozen witnesses is not asserted here. -/
theorem interiorRegularizing_affine_of_frozen_witnesses
    {K L : V5_1.InteriorHamiltonians (E := E)}
    (hK : V5_1.InteriorRegularizing D K) (hL : V5_1.InteriorSupported D L)
    (hstrip : ∀ X d z p, L.realPart 1 X d z p = 0 ∧ L.imagPart 1 X d z p = 0)
    (hwitness : ∀ n (X : Fin (n + 1) → Option V2.Label) d,
      3 ≤ Nat.card {i : Fin (n + 1) //
        V2.decoration (V5_1.cornerLeft X i) ≠ V2.decoration (V5_1.cornerRight X i)} →
      ∀ p, (∀ i, p ∈ decoratedLabels G g (X i)) →
        ∃ z ∈ openDisc,
          polygonResidual (V5_1.polygonData D K n X d) (fun _ ↦ p) z ≠ 0 ∧
            ∀ q, L.realPart n X d z q = 0 ∧ L.imagPart n X d z q = 0)
    (a : ℝ) : V5_1.InteriorRegularizing D (affineInteriorHamiltonians K L a) := by
  refine ⟨interiorSupported_affine D hK.1 hL a,
    affineInteriorHamiltonians_strip_zero hK.2.1 hstrip a, ?_⟩
  intro n X d hcorn p hp
  obtain ⟨z, hz, hnonzero, hfreeze⟩ := hwitness n X d hcorn p hp
  refine ⟨z, hz, ?_⟩
  intro heq
  have hzero : polygonResidual
      (V5_1.polygonData D (affineInteriorHamiltonians K L a) n X d) (fun _ ↦ p) z = 0 :=
    sub_eq_zero.2 heq
  rw [affine_constant_polygonResidual_eq D K L X d z hfreeze p a] at hzero
  exact hnonzero hzero

end JainFirst.Floer.V5.Native
