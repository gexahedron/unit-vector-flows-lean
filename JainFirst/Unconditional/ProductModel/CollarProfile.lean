module

public import JainFirst.Unconditional.ProductModel.WeinsteinCharts
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# Weinstein charts as diffeomorphisms; collars and collar profiles (node `local-product-data`, 1c)

Manuscript §4.2, proof of Lemma 4.3: *Choose the small Morse Hamiltonian ... in a Weinstein
neighbourhood*. This file provides the fixed geometry chosen before any smallness:

* `WeinsteinChart.mfderiv_injective`, `WeinsteinChart.isLocalDiffeomorphOn`,
  `WeinsteinChart.toPartialDiffeomorph`: a Weinstein chart (of a brane of half the ambient
  dimension) is a diffeomorphism of its domain onto its open image; the inverse is smooth
  (inverse function theorem, Tau Ceti's `isLocalDiffeomorphAt_of_mfderiv_eq` and
  `IsLocalDiffeomorphOn.contMDiffOn_invFunOn`).
* `WeinsteinChart.nonempty_collar`: nested open neighbourhoods of the zero section with compact
  closures in the domain.
* `WeinsteinChart.exists_isCollarProfile`: a smooth profile `H₁ = (ρ · f ∘ π) ∘ W⁻¹`, vanishing
  off the outer set and equal to `f ∘ π` on the inner set.
* `exists_bound_hamiltonianVectorField`, `smallProfileHamiltonian_of_bound`: uniform bounds of
  `H₁` and `X_{H₁}` (round norm), and the Hamiltonian clauses `SmallProfileHamiltonian` for
  `H = ε H₁` with `ε (2B + 1) ≤ κ`.
-/

@[expose] public noncomputable section

open Set Filter TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ProductModel

open JainFirst.Floer JainFirst

set_option autoImplicit false

variable {E : Type} [Fintype E]

variable {F Hm P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Hm] {Im : ModelWithCorners ℝ F Hm}
  [TopologicalSpace P] [ChartedSpace Hm P] [IsManifold Im ∞ P] {emb : P → Dart E → UnitSphere}
  (W : WeinsteinChart Im emb)

omit [FiniteDimensional ℝ F] in
/-- The canonical pairing is nondegenerate. -/
theorem cotangentPairing_eq_zero' {v : F × (F →L[ℝ] ℝ)} (h : ∀ w, cotangentPairing v w = 0) :
    v = 0 :=
  (strongDualCotangentSymplecticForm (V := F)).nondegenerate.1 v fun w ↦
    (strongDualCotangentSymplecticForm_apply (V := F) v w).trans (h w)

omit [FiniteDimensional ℝ F] in
/-- A Weinstein chart is an immersion on its domain. -/
theorem WeinsteinChart.mfderiv_injective {z : CotangentBundle Im P}
    (hz : z ∈ (W.domain : Set (CotangentBundle Im P))) :
    Function.Injective (mfderiv (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (sphereProductModel (Dart E)) W.map z) := by
  intro v w hvw
  have h0 : v - w = 0 := cotangentPairing_eq_zero' fun u ↦ by
    rw [← W.symplectic z hz (v - w) u, map_sub, hvw, sub_self,
      SmoothBundleForm.eval₂_zero_left]
  exact sub_eq_zero.1 h0


/-- A Weinstein chart of a brane of half the ambient dimension is a local diffeomorphism on its
domain. -/
theorem WeinsteinChart.isLocalDiffeomorphOn [Im.Boundaryless]
    (hdim : 2 * Module.finrank ℝ F = Module.finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2))) :
    IsLocalDiffeomorphOn (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (sphereProductModel (Dart E)) ∞ W.map
      W.domain := by
  intro z
  have hinj := W.mfderiv_injective z.2
  have hfin : Module.finrank ℝ (F × (F →L[ℝ] ℝ)) =
      Module.finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) := by
    rw [Module.finrank_prod, ← hdim, two_mul, ← LinearMap.toContinuousLinearMap.finrank_eq,
      Subspace.dual_finrank_eq]
  let D : (F × (F →L[ℝ] ℝ)) →ₗ[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)) :=
    (mfderiv (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (sphereProductModel (Dart E)) W.map z).toLinearMap
  have hbij : Function.Bijective D :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩
  exact isLocalDiffeomorphAt_of_mfderiv_eq W.smooth W.isOpen_domain z.2
    (BoundarylessManifold.isInteriorPoint) (by simp)
    (e := (LinearEquiv.ofBijective D hbij).toContinuousLinearEquiv) rfl

/-- **A Weinstein chart as a partial diffeomorphism** with source its domain. -/
def WeinsteinChart.toPartialDiffeomorph [Im.Boundaryless] [Nonempty P]
    (hdim : 2 * Module.finrank ℝ F = Module.finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2))) :
    PartialDiffeomorph (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (sphereProductModel (Dart E))
      (CotangentBundle Im P) (Dart E → UnitSphere) ∞ :=
  haveI : Nonempty (CotangentBundle Im P) :=
    ⟨⟨Classical.arbitrary P, 0⟩⟩
  (W.isLocalDiffeomorphOn hdim).partialDiffeomorphOfInjOn W.isOpen_domain W.injOn


/-- **Every Weinstein chart of a compact brane has a collar**: nested open neighbourhoods of the
zero section with compact closures inside the domain. -/
theorem WeinsteinChart.nonempty_collar [Im.Boundaryless] [T2Space P] [CompactSpace P] :
    Nonempty (WeinsteinCollar W) := by
  have : LocallyCompactSpace (ModelProd Hm (F →L[ℝ] ℝ)) :=
    (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)).locallyCompactSpace
  have : LocallyCompactSpace (CotangentBundle Im P) :=
    ChartedSpace.locallyCompactSpace (ModelProd Hm (F →L[ℝ] ℝ)) _
  have hK : IsCompact (range fun q : P ↦ (⟨q, 0⟩ : CotangentBundle Im P)) :=
    isCompact_range (Bundle.contMDiff_zeroSection ℝ
      (fun x : P ↦ TangentSpace Im x →L[ℝ] ℝ) (IB := Im) (n := ∞)).continuous
  have hKU : (range fun q : P ↦ (⟨q, 0⟩ : CotangentBundle Im P)) ⊆ W.domain := by
    rintro _ ⟨q, rfl⟩
    exact W.zero_mem q
  obtain ⟨O, hO, hKO, hOU, hOc⟩ := exists_open_between_and_isCompact_closure hK W.isOpen_domain hKU
  obtain ⟨Oi, hOi, hKOi, hOiO, _⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  exact ⟨⟨Oi, O, hOi, hO, fun q ↦ hKOi ⟨q, rfl⟩, hOiO, hOc, hOU⟩⟩

/-- **Every collar carries a collar profile of a smooth function**: a smooth function on the
sphere product, vanishing off the image of the outer set and equal to `f ∘ π` on the inner set,
namely `(ρ · f ∘ π) ∘ W⁻¹` for a smooth cutoff `ρ` equal to `1` near `closure C.inner` with
support in `C.outer`. -/
theorem WeinsteinChart.exists_isCollarProfile [Im.Boundaryless] [T2Space P] [CompactSpace P]
    [Nonempty P]
    (hdim : 2 * Module.finrank ℝ F = Module.finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2)))
    (C : WeinsteinCollar W) {f : P → ℝ} (hf : ContMDiff Im 𝓘(ℝ) ∞ f) :
    ∃ H₁ : (Dart E → UnitSphere) → ℝ, IsCollarProfile C f H₁ := by
  classical
  have : LocallyCompactSpace (ModelProd Hm (F →L[ℝ] ℝ)) :=
    (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)).locallyCompactSpace
  have : LocallyCompactSpace (CotangentBundle Im P) :=
    ChartedSpace.locallyCompactSpace (ModelProd Hm (F →L[ℝ] ℝ)) _
  have : Nonempty (CotangentBundle Im P) := ⟨⟨Classical.arbitrary P, 0⟩⟩
  have hinner : closure C.inner ⊆ W.domain :=
    C.closure_inner_subset.trans (subset_closure.trans C.closure_outer_subset)
  have hK : IsCompact (closure C.inner) :=
    C.isCompact_closure_outer.of_isClosed_subset isClosed_closure
      (C.closure_inner_subset.trans subset_closure)
  obtain ⟨ρ, hρ, hρ1, hρc, hρN, -⟩ := hK.exists_contMDiff_one_nhds_tsupport_subset
    (I := Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) C.isOpen_outer C.closure_inner_subset
  let g : CotangentBundle Im P → ℝ := fun z ↦ ρ z * f z.proj
  have hg : ContMDiff (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ) ∞ g :=
    hρ.mul (hf.comp (Bundle.contMDiff_proj _))
  let inv : (Dart E → UnitSphere) → CotangentBundle Im P := Function.invFunOn W.map W.domain
  have hinv : ContMDiffOn (sphereProductModel (Dart E)) (Im.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ inv
      (W.map '' W.domain) :=
    (W.isLocalDiffeomorphOn hdim).contMDiffOn_invFunOn W.isOpen_domain W.injOn
  let H₁ : (Dart E → UnitSphere) → ℝ := fun x ↦ if x ∈ W.map '' W.domain then g (inv x) else 0
  -- The image of the support of the cutoff is compact.
  have hTc : IsCompact (W.map '' tsupport ρ) :=
    hρc.isCompact.image_of_continuousOn
      (W.smooth.continuousOn.mono (hρN.trans (subset_closure.trans C.closure_outer_subset)))
  have hzero (x : Dart E → UnitSphere) (hx : x ∉ W.map '' tsupport ρ) : H₁ x = 0 := by
    by_cases hxd : x ∈ W.map '' W.domain
    · have hmem := Function.invFunOn_mem (f := W.map) hxd
      have heq := Function.invFunOn_eq (f := W.map) hxd
      have hns : inv x ∉ tsupport ρ := fun h ↦ hx ⟨inv x, h, heq⟩
      simp only [H₁, hxd, ↓reduceIte, g, image_eq_zero_of_notMem_tsupport hns, zero_mul]
    · simp only [H₁, hxd, ↓reduceIte]
  refine ⟨H₁, fun x ↦ ?_, fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hxd : x ∈ W.map '' W.domain
    · have hopen : IsOpen (W.map '' W.domain) := W.isOpen_image
      refine ((hg.contMDiffAt.comp_contMDiffWithinAt x (hinv x hxd)).contMDiffAt
        (hopen.mem_nhds hxd)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hxd] with y hy
      simp only [H₁, hy, ↓reduceIte, Function.comp_apply]
    · have hxT : x ∉ W.map '' tsupport ρ := fun h ↦ hxd
        (image_mono (hρN.trans (subset_closure.trans C.closure_outer_subset)) h)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hTc.isClosed.isOpen_compl.mem_nhds hxT] with y hy
      exact hzero y hy
  · refine hzero x fun h ↦ hx ?_
    exact image_mono hρN h
  · have hzd : z ∈ W.domain := hinner (subset_closure hz)
    have hxd : W.map z ∈ W.map '' W.domain := mem_image_of_mem _ hzd
    have hinvz : inv (W.map z) = z := W.injOn.leftInvOn_invFunOn hzd
    have hρz : ρ z = 1 := (eventually_nhdsSet_iff_forall.1 hρ1 z (subset_closure hz)).self_of_nhds
    simp only [H₁, hxd, ↓reduceIte, g, hinvz, hρz, one_mul]

/-- **A uniform bound for a smooth function and its Hamiltonian vector field** on the sphere
product, the latter in the round norm of the tangent spaces. -/
theorem exists_bound_hamiltonianVectorField {H₁ : (Dart E → UnitSphere) → ℝ}
    (hH : ContMDiff (sphereProductModel (Dart E)) 𝓘(ℝ) ∞ H₁) :
    ∃ B, 0 ≤ B ∧ ∀ x, |H₁ x| ≤ B ∧
      ‖(tangentSpaceCastModel (sphereProductModel (Dart E)) x :
          TangentSpace (sphereProductModel (Dart E)) x →L[ℝ]
            (Dart E → EuclideanSpace ℝ (Fin 2)))
        ((sphereProductForm (Dart E)).hamiltonianVectorField H₁ x)‖ ≤ B := by
  have hσ := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  have hX := hσ.contMDiff_hamiltonianVectorField (n := 1) (by simp)
    (hH.of_le (by simp))
  have hι := V4.sphereProductInclusion_contMDiff (Dart E)
  let V : (Dart E → UnitSphere) → Dart E → JainFirst.Vec3 := fun x ↦
    (tangentMap (sphereProductModel (Dart E)) 𝓘(ℝ, Dart E → JainFirst.Vec3)
      (V4.sphereProductInclusion (Dart E))
      ⟨x, (sphereProductForm (Dart E)).hamiltonianVectorField H₁ x⟩).2
  have hV : Continuous V := by
    have h := (hι.continuous_tangentMap (by simp)).comp hX.continuous
    exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, Dart E → JainFirst.Vec3)).continuous.comp h)
  have hVn (x : Dart E → UnitSphere) : ‖V x‖ =
      ‖(tangentSpaceCastModel (sphereProductModel (Dart E)) x :
          TangentSpace (sphereProductModel (Dart E)) x →L[ℝ]
            (Dart E → EuclideanSpace ℝ (Fin 2)))
        ((sphereProductForm (Dart E)).hamiltonianVectorField H₁ x)‖ :=
    V4.norm_mvfderiv_sphereProductInclusion (Dart E) x _
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((continuous_norm.comp hV).add hH.continuous.abs).continuousOn
  refine ⟨B, (norm_nonneg _).trans (hB (Classical.arbitrary _) (mem_univ _)), fun x ↦ ?_⟩
  have h : ‖V x‖ + |H₁ x| ≤ B := (le_abs_self _).trans (hB x (mem_univ x))
  rw [← hVn]
  constructor <;> nlinarith [norm_nonneg (V x), abs_nonneg (H₁ x)]

/-- **The Hamiltonian clauses at bound `κ`.** If `|H₁| ≤ B` and `‖X_{H₁}‖ ≤ B`, then every strip
datum with Hamiltonian `ε H₁`, `0 < ε` and `ε (2B + 1) ≤ κ`, satisfies `SmallProfileHamiltonian`. -/
theorem smallProfileHamiltonian_of_bound {H₁ : (Dart E → UnitSphere) → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B)
    (hB : ∀ x, |H₁ x| ≤ B ∧
      ‖(tangentSpaceCastModel (sphereProductModel (Dart E)) x :
          TangentSpace (sphereProductModel (Dart E)) x →L[ℝ]
            (Dart E → EuclideanSpace ℝ (Fin 2)))
        ((sphereProductForm (Dart E)).hamiltonianVectorField H₁ x)‖ ≤ B)
    {ε κ : ℝ} (hε : 0 < ε) (hεκ : ε * (2 * B + 1) ≤ κ)
    (A : StripData (sphereProductForm (Dart E))) (hA : ∀ t x, A.hamiltonian (t, x) = ε * H₁ x) :
    SmallProfileHamiltonian A H₁ ε κ := by
  have hεB : ε * B ≤ κ := le_trans (by nlinarith) hεκ
  refine ⟨hε, le_trans (by nlinarith) hεκ, hA, fun t x ↦ ?_, fun t x y ↦ ?_, fun t x ↦ ?_⟩
  · rw [hA, abs_mul, abs_of_pos hε]
    exact le_trans (mul_le_mul_of_nonneg_left (hB x).1 hε.le) hεB
  · rw [hA, hA, ← mul_sub]
    have h1 := (abs_le.1 (hB x).1).2
    have h2 := (abs_le.1 (hB y).1).1
    nlinarith
  · have hfun : (fun y ↦ A.hamiltonian (t, y)) = ε • H₁ := funext fun y ↦ hA t y
    rw [hfun, SmoothTwoForm.hamiltonianVectorField_const_smul,
      map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact le_trans (mul_le_mul_of_nonneg_left (hB x).2 hε.le) hεB

end JainFirst.Unconditional.ProductModel
