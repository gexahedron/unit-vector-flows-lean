module

public import JainFirst.Native.SliceCornerBubbles
public import JainFirst.NativeInterface.Boundary
import all JainFirst.Floer.Triangle
import all JainFirst.Native.SliceCornerBubbles
import all JainFirst.SphereProductMaslovSections
import all JainFirst.TiltedTorusRotations
import all JainFirst.Floer.Disc
import all JainFirst.Floer.StripClass
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import all TauCeti.Topology.Category.TopPair
import all Mathlib.Topology.Category.TopPair
import all Mathlib.CategoryTheory.MorphismProperty.Comma

/-!
# Disc coordinates at a native block corner

The upper SLICE2 fibre is written on the nested three-sphere product. The strip
and frozen constant-strip bubble carrier use `Fin 3 → UnitSphere`. This module
identifies these coordinates, retaining the integral relative class and the
actual marked-disc quotient. It does not construct a disc smoothing.
-/

public noncomputable section

open CategoryTheory Filter Function Metric Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Native.BlockG

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Slice.Block

/-- The actual coordinate regrouping from the block to the nested triangle target. -/
def triangleCoordinates :
    (Fin 3 → UnitSphere) ≃ₘ⟮sphereProductModel (Fin 3), triangleModel⟯ TrineProduct where
  toFun p := (p 0, p 1, p 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv p := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_apply.prodMk (contMDiff_apply.prodMk contMDiff_apply)
  contMDiff_invFun := contMDiff_pi_iff.2 fun i ↦ by
    fin_cases i
    · exact contMDiff_fst
    · exact contMDiff_fst.comp contMDiff_snd
    · exact contMDiff_snd.comp contMDiff_snd

private theorem triangleCoordinates_mfderiv (p : Fin 3 → UnitSphere)
    (v : TangentSpace (sphereProductModel (Fin 3)) p) :
    mfderiv (sphereProductModel (Fin 3)) triangleModel triangleCoordinates p v =
      (v 0, v 1, v 2) := by
  change mfderiv (sphereProductModel (Fin 3)) triangleModel
    (fun p : Fin 3 → UnitSphere ↦ (p 0, p 1, p 2)) p v = _
  rw [mfderiv_prodMk (mdifferentiable_apply.mdifferentiableAt)
    (mdifferentiable_apply.mdifferentiableAt.prodMk mdifferentiable_apply.mdifferentiableAt),
    mfderiv_prodMk mdifferentiable_apply.mdifferentiableAt
      mdifferentiable_apply.mdifferentiableAt]
  simp only [TauCeti.mfderiv_apply]
  rfl

private theorem nested_coordinates_mfderiv (p : TrineProduct)
    (v : TangentSpace triangleModel p) :
    mfderiv triangleModel 𝓘(ℝ, TrineComplexCoordinates) Floer.triangleCoordinates p v =
      (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) sphereDiffeomorph.symm p.1 v.1,
        mfderiv (𝓡 2) 𝓘(ℝ, ℂ) sphereDiffeomorph.symm p.2.1 v.2.1,
        mfderiv (𝓡 2) 𝓘(ℝ, ℂ) sphereDiffeomorph.symm p.2.2 v.2.2) := by
  change mfderiv triangleModel (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)))
    (Prod.map sphereDiffeomorph.symm (Prod.map sphereDiffeomorph.symm
      sphereDiffeomorph.symm)) p v = _
  rw [mfderiv_prodMap (sphereDiffeomorph.symm.mdifferentiable (by simp) _)
    ((sphereDiffeomorph.symm.mdifferentiable (by simp) _).prodMap
      (sphereDiffeomorph.symm.mdifferentiable (by simp) _)),
    mfderiv_prodMap (sphereDiffeomorph.symm.mdifferentiable (by simp) _)
      (sphereDiffeomorph.symm.mdifferentiable (by simp) _)]
  rfl

private theorem triangleProductStructure_apply (p : TrineProduct)
    (v : TangentSpace triangleModel p) :
    triangleProductStructure p v =
      (TiltedTorus.sphereStructure p.1 v.1,
        TiltedTorus.sphereStructure p.2.1 v.2.1,
        TiltedTorus.sphereStructure p.2.2 v.2.2) := by
  have hcoords : sphereDiffeomorph = TiltedTorus.sphereCoordinates := by
    ext q
    rfl
  have hs (q : UnitSphere) (w : TangentSpace (𝓡 2) q) :
      Complex.I * (show ℂ from mfderiv (𝓡 2) 𝓘(ℝ, ℂ) sphereDiffeomorph.symm q w) =
        (show ℂ from mfderiv (𝓡 2) 𝓘(ℝ, ℂ) sphereDiffeomorph.symm q
          (TiltedTorus.sphereStructure q w)) := by
    have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply sphereDiffeomorph.symm
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) q w
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply] at h
    have hJ : SmoothAlmostComplexStructure.pullback sphereDiffeomorph.symm
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) =
          TiltedTorus.sphereStructure := by
      rw [hcoords]
      rfl
    rw [hJ] at h
    simpa only [smul_eq_mul] using h.symm
  apply (Floer.triangleCoordinates.isInvertible_mfderiv (by simp)).injective
  have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply Floer.triangleCoordinates
    (SmoothAlmostComplexStructure.ofComplexManifold TrineComplexCoordinates
      RiemannTrineProduct) p v
  change mfderiv triangleModel 𝓘(ℝ, TrineComplexCoordinates) Floer.triangleCoordinates p
    (triangleProductStructure p v) = _ at h
  rw [h, nested_coordinates_mfderiv, nested_coordinates_mfderiv,
    SmoothAlmostComplexStructure.ofComplexManifold_apply]
  apply Prod.ext
  · simpa only [Prod.smul_mk, smul_eq_mul] using hs p.1 v.1
  · apply Prod.ext
    · simpa only [Prod.smul_mk, smul_eq_mul] using hs p.2.1 v.2.1
    · simpa only [Prod.smul_mk, smul_eq_mul] using hs p.2.2 v.2.2

/-- The common strip structure and the SLICE2 triangle structure agree under regrouping. -/
theorem pullback_triangleProductStructure :
    SmoothAlmostComplexStructure.pullback triangleCoordinates triangleProductStructure =
      potentialProductStructure (Fin 3) := by
  symm
  rw [SmoothAlmostComplexStructure.eq_pullback_iff]
  intro p v
  rw [triangleCoordinates_mfderiv, triangleCoordinates_mfderiv,
    triangleProductStructure_apply]
  exact Prod.ext (productStructure_apply p v 0)
    (Prod.ext (productStructure_apply p v 1) (productStructure_apply p v 2))

private theorem mapsTo_triangleCoordinates : MapsTo triangleCoordinates trine triangle := by
  intro p hp
  exact (trineMomentCoordinates_eq_zero_iff_mem_trine _).2 hp

private theorem mapsTo_triangleCoordinates_symm :
    MapsTo triangleCoordinates.symm triangle trine := by
  intro p hp
  have h := (trineMomentCoordinates_eq_zero_iff_mem_trine p).1 hp
  exact h

private def trianglePairMap : TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere))
    trine ⟶ TopPair.ofSubset (X := TopCat.of TrineProduct) triangle :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨triangleCoordinates, triangleCoordinates.continuous⟩)
    mapsTo_triangleCoordinates

private def blockPairMap : TopPair.ofSubset (X := TopCat.of TrineProduct) triangle ⟶
    TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) trine :=
  TopPair.ofSubsetMap (TopCat.ofHom
    ⟨triangleCoordinates.symm, triangleCoordinates.symm.continuous⟩)
      mapsTo_triangleCoordinates_symm

private theorem trianglePairMap_comp : trianglePairMap ≫ blockPairMap = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun p ↦ triangleCoordinates.symm_apply_apply p)

private theorem blockPairMap_comp : blockPairMap ≫ trianglePairMap = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun p ↦ triangleCoordinates.apply_symm_apply p)

private abbrev triangleClassMap :=
  TopPair.singularHomologyMap trianglePairMap (ModuleCat.of ℤ ℤ) 2

private abbrev blockClassMap :=
  TopPair.singularHomologyMap blockPairMap (ModuleCat.of ℤ ℤ) 2

private theorem block_triangleClass (B : DiscClass (M := Fin 3 → UnitSphere) trine) :
    blockClassMap (triangleClassMap B) = B := by
  change (triangleClassMap ≫ blockClassMap) B = B
  rw [← TopPair.singularHomologyMap_comp, trianglePairMap_comp,
    TopPair.singularHomologyMap_id]
  rfl

private theorem triangle_blockClass (B : DiscClass triangle) :
    triangleClassMap (blockClassMap B) = B := by
  change (blockClassMap ≫ triangleClassMap) B = B
  rw [← TopPair.singularHomologyMap_comp, blockPairMap_comp,
    TopPair.singularHomologyMap_id]
  rfl

/-- Regrouping preserves integral disc classes, with no change to source orientation. -/
def triangleClassEquiv : DiscClass (M := Fin 3 → UnitSphere) trine ≃ₗ[ℤ]
    DiscClass triangle where
  toFun := triangleClassMap
  invFun := blockClassMap
  left_inv := block_triangleClass
  right_inv := triangle_blockClass
  map_add' := triangleClassMap.hom.map_add
  map_smul' := triangleClassMap.hom.map_smul

/-- The trine Maslov pairing in the actual strip target coordinates. -/
def upperMaslov (B : DiscClass (M := Fin 3 → UnitSphere) trine) : ℤ :=
  trineRelativeMaslov (triangleClassEquiv B)

section Transport

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {L : Set M} {K : Set N}

private def mapDisc (φ : M ≃ₘ⟮I, I'⟯ N) (hφ : MapsTo φ L K) (u : Disc I L) :
    Disc I' K where
  toFun := φ ∘ u
  smooth := φ.contMDiff.comp_contMDiffOn u.smooth
  boundary := hφ.comp u.boundary

private theorem mapDisc_holomorphic (φ : M ≃ₘ⟮I, I'⟯ N) (hφ : MapsTo φ L K)
    {u : Disc I L} {J : SmoothAlmostComplexStructure I' N}
    (hu : u.IsHolomorphic (SmoothAlmostComplexStructure.pullback φ J)) :
    (mapDisc φ hφ u).IsHolomorphic J := by
  intro z hz
  have hdu : MDifferentiableAt 𝓘(ℝ, ℂ) I u z :=
    (u.smooth.contMDiffAt (mem_of_superset (isOpen_ball.mem_nhds hz)
      ball_subset_closedBall)).mdifferentiableAt (by simp)
  change mfderiv 𝓘(ℝ, ℂ) I' (φ ∘ u) z Complex.I =
    J (φ (u z)) (mfderiv 𝓘(ℝ, ℂ) I' (φ ∘ u) z (1 : ℂ))
  rw [mfderiv_comp z (φ.mdifferentiable (by simp) _) hdu]
  change mfderiv I I' φ (u z) (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I) =
    J (φ (u z)) (mfderiv I I' φ (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
  rw [hu z hz]
  exact SmoothAlmostComplexStructure.mfderiv_pullback_apply _ _ _ _

end Transport

private def triangleDisc (u : Disc (sphereProductModel (Fin 3)) trine) :
    Disc triangleModel triangle := mapDisc triangleCoordinates mapsTo_triangleCoordinates u

private def blockDisc (u : Disc triangleModel triangle) :
    Disc (sphereProductModel (Fin 3)) trine :=
  mapDisc triangleCoordinates.symm mapsTo_triangleCoordinates_symm u

private theorem triangleDisc_class (u : Disc (sphereProductModel (Fin 3)) trine) :
    (triangleDisc u).relClass = triangleClassEquiv u.relClass := by
  have h : (triangleDisc u).pairMap = u.pairMap ≫ trianglePairMap :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  rw [Disc.relClass, h, TopPair.singularHomologyMap_comp]
  rfl

private theorem blockDisc_class (u : Disc triangleModel triangle) :
    (blockDisc u).relClass = triangleClassEquiv.symm u.relClass := by
  have h : (blockDisc u).pairMap = u.pairMap ≫ blockPairMap :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  rw [Disc.relClass, h, TopPair.singularHomologyMap_comp]
  rfl

private theorem pullback_blockProductStructure :
    SmoothAlmostComplexStructure.pullback triangleCoordinates.symm
      (potentialProductStructure (Fin 3)) = triangleProductStructure := by
  rw [← pullback_triangleProductStructure, ← SmoothAlmostComplexStructure.pullback_trans,
    Diffeomorph.symm_trans_self, SmoothAlmostComplexStructure.pullback_refl]

private def triangleMarked {k : ℕ} {B : DiscClass (M := Fin 3 → UnitSphere) trine}
    (u : MarkedDisc (potentialProductStructure (Fin 3)) k B) :
    MarkedDisc triangleProductStructure k (triangleClassEquiv B) where
  map := ⟨triangleDisc u.map.val, mapDisc_holomorphic _ _
    (pullback_triangleProductStructure.symm ▸ u.map.property)⟩
  class_eq := by rw [triangleDisc_class, u.class_eq]
  mark := u.mark

private def blockMarked {k : ℕ} {B : DiscClass (M := Fin 3 → UnitSphere) trine}
    (u : MarkedDisc triangleProductStructure k (triangleClassEquiv B)) :
    MarkedDisc (potentialProductStructure (Fin 3)) k B where
  map := ⟨blockDisc u.map.val, mapDisc_holomorphic _ _
    (pullback_blockProductStructure.symm ▸ u.map.property)⟩
  class_eq := by rw [blockDisc_class, u.class_eq, LinearEquiv.symm_apply_apply]
  mark := u.mark

private def triangleModuli {k : ℕ} {B : DiscClass (M := Fin 3 → UnitSphere) trine} :
    DiscModuli (potentialProductStructure (Fin 3)) k B →
      DiscModuli triangleProductStructure k (triangleClassEquiv B) :=
  Quotient.map triangleMarked (by
    rintro u v ⟨f, h, hm⟩
    exact ⟨f, fun z hz ↦ congrArg triangleCoordinates (h hz), hm⟩)

private def blockModuli {k : ℕ} {B : DiscClass (M := Fin 3 → UnitSphere) trine} :
    DiscModuli triangleProductStructure k (triangleClassEquiv B) →
      DiscModuli (potentialProductStructure (Fin 3)) k B :=
  Quotient.map blockMarked (by
    rintro u v ⟨f, h, hm⟩
    exact ⟨f, fun z hz ↦ congrArg triangleCoordinates.symm (h hz), hm⟩)

private theorem block_triangleModuli {k : ℕ}
    {B : DiscClass (M := Fin 3 → UnitSphere) trine}
    (u : DiscModuli (potentialProductStructure (Fin 3)) k B) :
    blockModuli (triangleModuli u) = u := by
  induction u using Quotient.inductionOn with
  | h u =>
    exact Quotient.sound ⟨DiscAutomorphism.refl,
      fun z _ ↦ triangleCoordinates.symm_apply_apply (u.map.val z), fun _ ↦ rfl⟩

private theorem triangle_blockModuli {k : ℕ}
    {B : DiscClass (M := Fin 3 → UnitSphere) trine}
    (u : DiscModuli triangleProductStructure k (triangleClassEquiv B)) :
    triangleModuli (blockModuli u) = u := by
  induction u using Quotient.inductionOn with
  | h u =>
    exact Quotient.sound ⟨DiscAutomorphism.refl,
      fun z _ ↦ triangleCoordinates.apply_symm_apply (u.map.val z), fun _ ↦ rfl⟩

private theorem eval_triangleModuli {k : ℕ}
    {B : DiscClass (M := Fin 3 → UnitSphere) trine}
    (u : DiscModuli (potentialProductStructure (Fin 3)) k B) (i : Fin k) :
    (DiscModuli.eval i (triangleModuli u)).val =
      triangleCoordinates (DiscModuli.eval i u).val := by
  induction u using Quotient.inductionOn
  rfl

private theorem eval_blockModuli {k : ℕ}
    {B : DiscClass (M := Fin 3 → UnitSphere) trine}
    (u : DiscModuli triangleProductStructure k (triangleClassEquiv B)) (i : Fin k) :
    (DiscModuli.eval i (blockModuli u)).val =
      triangleCoordinates.symm (DiscModuli.eval i u).val := by
  induction u using Quotient.inductionOn
  rfl

private def upperClassFiberEquiv {t : ℝ} (p : Corner t)
    (B : DiscClass (M := Fin 3 → UnitSphere) trine) :
    DiscEvaluationFiber (potentialProductStructure (Fin 3)) B ⟨p.val, p.property.2⟩ ≃
      DiscEvaluationFiber triangleProductStructure (triangleClassEquiv B)
        (cornerTriangle p) where
  toFun u := ⟨triangleModuli u.val, Subtype.ext (by
    rw [eval_triangleModuli, u.property]
    rfl)⟩
  invFun u := ⟨blockModuli u.val, Subtype.ext (by
    rw [eval_blockModuli, u.property]
    exact triangleCoordinates.symm_apply_apply p.val)⟩
  left_inv u := Subtype.ext (block_triangleModuli u.val)
  right_inv u := Subtype.ext (triangle_blockModuli u.val)

/-- The upper fibre in the common strip target is exactly the fibre counted in SLICE2. -/
def upperFiberEquiv {t : ℝ} (p : Corner t) :
    MaslovTwoEvaluationFiber (potentialProductStructure (Fin 3)) upperMaslov
      ⟨p.val, p.property.2⟩ ≃ UpperCornerFiber p :=
  Equiv.sigmaCongr
    (triangleClassEquiv.toEquiv.subtypeEquiv (fun _ ↦ Iff.rfl))
    (fun B ↦ upperClassFiberEquiv p B.val)

/-- There are three upper nodal discs in the literal strip target and structure. -/
theorem card_upperFiber {t : ℝ} (p : Corner t) :
    Nat.card (MaslovTwoEvaluationFiber (potentialProductStructure (Fin 3)) upperMaslov
      ⟨p.val, p.property.2⟩) = 3 :=
  (Nat.card_congr (upperFiberEquiv p)).trans (card_cornerBubbleFibers p).2.1

private def maslovFiberCongrSupport {L L' : Set (Fin 3 → UnitSphere)} (h : L = L')
    (μ : DiscClass L → ℤ) (p : L) (q : L') (hq : q.val = p.val) :
    MaslovTwoEvaluationFiber (potentialProductStructure (Fin 3)) μ p ≃
      MaslovTwoEvaluationFiber (potentialProductStructure (Fin 3)) (h ▸ μ) q := by
  subst L'
  have heq : q = p := Subtype.ext hq
  subst q
  exact Equiv.refl _

/-- The rotated torus Maslov pairing on the literal lower strip boundary support. -/
def lowerMaslov (t : ℝ) : DiscClass (TiltedTorus.vertexTorus t) → ℤ :=
  (Torus.movedSupport_vertexRotations t) ▸
    TiltedTorus.rotatedMaslov (Torus.vertexRotations t) (cliffordTorus (Fin 3)) Torus.maslov

/-- The lower fibre of the frozen interface is exactly the rotated SLICE2 fibre. -/
def lowerFiberEquiv {t : ℝ} (p : Corner t) :
    MaslovTwoEvaluationFiber (potentialProductStructure (Fin 3)) (lowerMaslov t)
      ⟨p.val, p.property.1⟩ ≃ LowerCornerFiber p :=
  (maslovFiberCongrSupport (Torus.movedSupport_vertexRotations t) _
    (Torus.movedPoint (Torus.vertexRotations t) (cornerTorusBasePoint p))
      ⟨p.val, p.property.1⟩ (moved_cornerTorusBasePoint p).symm).symm

/-- There are six lower nodal discs in the literal strip target and structure. -/
theorem card_lowerFiber {t : ℝ} (p : Corner t) :
    Nat.card (MaslovTwoEvaluationFiber (potentialProductStructure (Fin 3)) (lowerMaslov t)
      ⟨p.val, p.property.1⟩) = 6 :=
  (Nat.card_congr (lowerFiberEquiv p)).trans (card_cornerBubbleFibers p).1

/-- Exact identification of the frozen constant-strip bubble carrier with SLICE2.
The constant main component and both boundary labels are retained. This concerns
nodal configurations, and does not assert a bijection with smoothing ends. -/
def constantStripBubbleFiberEquiv {t : ℝ} (p : Corner t) :
    NativeInterface.ConstantStripBubble stripData stripData_hamiltonian p
      (potentialProductStructure (Fin 3)) (lowerMaslov t) upperMaslov ≃
        CornerBubbleFiber p :=
  (Gluing.constantStripDiscFiberEquiv stripData stripData_hamiltonian p
    (potentialProductStructure (Fin 3)) (lowerMaslov t) upperMaslov).trans
      (Equiv.sumCongr (lowerFiberEquiv p) (upperFiberEquiv p))

/-- The literal frozen-interface bubble carrier has nine actual nodal configurations. -/
theorem card_constantStripBubble {t : ℝ} (p : Corner t) :
    Nat.card (NativeInterface.ConstantStripBubble stripData stripData_hamiltonian p
      (potentialProductStructure (Fin 3)) (lowerMaslov t) upperMaslov) = 9 :=
  (Nat.card_congr (constantStripBubbleFiberEquiv p)).trans (card_cornerBubbleFibers p).2.2

/-- Finiteness of the literal bubble carrier requires no analytic gluing assumption. -/
theorem finite_constantStripBubble {t : ℝ} (p : Corner t) :
    Finite (NativeInterface.ConstantStripBubble stripData stripData_hamiltonian p
      (potentialProductStructure (Fin 3)) (lowerMaslov t) upperMaslov) :=
  Nat.finite_of_card_ne_zero (by rw [card_constantStripBubble p]; norm_num)

/-- The integral labelled relative class group for the actual ordered block pair. -/
abbrev StripRelativeClass (t : ℝ) :=
  ↥(PolygonClass (TopCat.of (Fin 3 → UnitSphere))
    (Floer.stripLabels (TiltedTorus.vertexTorus t) trine))

/-- The class of a nodal bubble is its actual main strip class plus the disc class
on its retained boundary label. Equality with the class of a smoothed strip remains
an analytic gluing obligation. -/
def constantStripBubbleClass {t : ℝ} (p : Corner t)
    (b : NativeInterface.ConstantStripBubble stripData stripData_hamiltonian p
      (potentialProductStructure (Fin 3)) (lowerMaslov t) upperMaslov) :
    StripRelativeClass t :=
  b.1.val.polygonClass + match b.2 with
    | .inl u => PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere))
        (Floer.stripLabels (TiltedTorus.vertexTorus t) trine) false u.1.val
    | .inr u => PolygonClass.disc (X := TopCat.of (Fin 3 → UnitSphere))
        (Floer.stripLabels (TiltedTorus.vertexTorus t) trine) true u.1.val

end JainFirst.Native.BlockG
