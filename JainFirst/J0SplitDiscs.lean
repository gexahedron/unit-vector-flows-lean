module

public import JainFirst.Floer.Disc
public import JainFirst.Floer.SplitProductWeights
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
import all JainFirst.Floer.Disc
import all JainFirst.Floer.MinimalDiscSimplicity
import all JainFirst.Floer.SplitProductWeights

/-!
# Actual product discs, their projected classes, and their area integrals

Projection and pairing identify smooth discs on a product boundary with pairs of
factor discs. Both the holomorphic equation for the split structure and the actual
area integral split. The relative class projects to the class of the projected disc.
These statements do not identify the area integral with the relative period pairing.
-/

public noncomputable section

open Bundle CategoryTheory Complex Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {L : Set M} {K : Set N}

namespace Disc

/-- The first actual factor of a smooth disc with product boundary. -/
def fst (u : Disc (I.prod J) (L ×ˢ K)) : Disc I L where
  toFun z := (u z).1
  smooth := contMDiff_fst.comp_contMDiffOn u.smooth
  boundary _ hz := (u.boundary hz).1

/-- The second actual factor of a smooth disc with product boundary. -/
def snd (u : Disc (I.prod J) (L ×ˢ K)) : Disc J K where
  toFun z := (u z).2
  smooth := contMDiff_snd.comp_contMDiffOn u.smooth
  boundary _ hz := (u.boundary hz).2

/-- Pairing two actual smooth discs gives a smooth disc with product boundary. -/
def prod (u : Disc I L) (v : Disc J K) : Disc (I.prod J) (L ×ˢ K) where
  toFun z := (u z, v z)
  smooth := u.smooth.prodMk v.smooth
  boundary _ hz := ⟨u.boundary hz, v.boundary hz⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [FiniteDimensional ℝ F] [IsManifold J ∞ N] in
/-- Product projection on maps agrees with the first projection on relative homology. -/
theorem relClass_fst (u : Disc (I.prod J) (L ×ˢ K)) :
    u.fst.relClass = TopPair.singularHomologyMap (SplitProduct.pairFst L K)
      (ModuleCat.of ℤ ℤ) 2 u.relClass := by
  have h : u.fst.pairMap = u.pairMap ≫ SplitProduct.pairFst L K :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  rw [relClass, h, TopPair.singularHomologyMap_comp]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [FiniteDimensional ℝ F] [IsManifold J ∞ N] in
/-- Product projection on maps agrees with the second projection on relative homology. -/
theorem relClass_snd (u : Disc (I.prod J) (L ×ˢ K)) :
    u.snd.relClass = TopPair.singularHomologyMap (SplitProduct.pairSnd L K)
      (ModuleCat.of ℤ ℤ) 2 u.relClass := by
  have h : u.snd.pairMap = u.pairMap ≫ SplitProduct.pairSnd L K :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  rw [relClass, h, TopPair.singularHomologyMap_comp]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [FiniteDimensional ℝ F] [IsManifold J ∞ N] in
private theorem mfderivWithin_prod (u : Disc I L) (v : Disc J K)
    {z : ℂ} (hz : z ∈ closedDisc) (w : ℂ) :
    mfderivWithin 𝓘(ℝ, ℂ) (I.prod J) (u.prod v) closedDisc z w =
      (mfderivWithin 𝓘(ℝ, ℂ) I u closedDisc z w,
        mfderivWithin 𝓘(ℝ, ℂ) J v closedDisc z w) := by
  change mfderivWithin 𝓘(ℝ, ℂ) (I.prod J) (fun z ↦ (u z, v z)) closedDisc z w = _
  rw [mfderivWithin_prodMk ((u.smooth.mdifferentiableOn (by simp)) z hz)
    ((v.smooth.mdifferentiableOn (by simp)) z hz) (uniqueMDiffOn_closedDisc z hz)]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The actual pulled-back area density of a product disc is the sum of the two
factor densities, including at the source boundary. -/
theorem areaDensity_prod (u : Disc I L) (v : Disc J K)
    (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) {z : ℂ} (hz : z ∈ closedDisc) :
    boundaryAreaDensity (σ.prod τ) (u.prod v) closedDisc z =
      boundaryAreaDensity σ u closedDisc z + boundaryAreaDensity τ v closedDisc z := by
  rw [boundaryAreaDensity, mfderivWithin_prod u v hz, mfderivWithin_prod u v hz,
    SmoothTwoForm.eval₂_prod]
  simp only [Manifold.tangentSpaceProdEquiv_apply]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem continuousOn_splitFactorAreaDensity (form : SmoothTwoForm I M) (u : Disc I L) :
    ContinuousOn (boundaryAreaDensity form u closedDisc) closedDisc := by
  let D := mfderivWithin 𝓘(ℝ, ℂ) I u closedDisc
  have hdir (c : ℂ) : ContinuousOn (fun z ↦ TotalSpace.mk' E (u z) (D z c)) closedDisc := by
    let v (z : ℂ) := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm (z, c)
    have hv : Continuous v :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact (u.smooth.continuousOn_tangentMapWithin (by simp) uniqueMDiffOn_closedDisc).comp
      hv.continuousOn (fun _ hz ↦ hz : MapsTo v closedDisc _)
  have h := ContMDiffOn.continuousAlternatingMap_bundle_apply
    (v := fun j ↦ ![fun z ↦ D z (1 : ℂ), fun z ↦ D z Complex.I] j)
    ((form.isSmoothForm.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)).contMDiff.comp_contMDiffOn
      (u.smooth.of_le (by simp)))
    (fun j ↦ by fin_cases j <;> exact contMDiffOn_zero_iff.2 (hdir _))
  refine ((continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp_continuousOn
    (contMDiffOn_zero_iff.1 h)).congr fun z _ ↦ ?_
  rw [boundaryAreaDensity, SmoothBundleForm.eval₂_apply]
  exact congrArg (form.1 (u z)) (funext fun j ↦ by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem integrableOn_splitFactorAreaDensity (form : SmoothTwoForm I M) (u : Disc I L) :
    IntegrableOn (boundaryAreaDensity form u closedDisc) closedDisc :=
  (continuousOn_splitFactorAreaDensity form u).integrableOn_compact (isCompact_closedBall _ _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Symplectic area additivity concerns the actual disc integrals, with no period
or Maslov identification as an additional premise. -/
theorem area_prod (u : Disc I L) (v : Disc J K)
    (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) :
    (u.prod v).area (σ.prod τ) = u.area σ + v.area τ := by
  have hσ := integrableOn_splitFactorAreaDensity σ u
  have hτ := integrableOn_splitFactorAreaDensity τ v
  calc
    (u.prod v).area (σ.prod τ) = ∫ z in closedDisc,
        (boundaryAreaDensity σ u closedDisc z + boundaryAreaDensity τ v closedDisc z) := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro z hz
      exact areaDensity_prod u v σ τ hz
    _ = u.area σ + v.area τ := integral_add hσ hτ

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The area of any product-target disc is the sum of the actual projected areas. -/
theorem area_eq_fst_add_snd (u : Disc (I.prod J) (L ×ˢ K))
    (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) :
    u.area (σ.prod τ) = u.fst.area σ + u.snd.area τ := by
  have h : u.fst.prod u.snd = u := by cases u; rfl
  rw [← h]
  exact area_prod _ _ σ τ

end Disc

/-- The actual domain-independent split almost complex structure on a product. -/
def discProductStructure (A : SmoothAlmostComplexStructure I M)
    (B : SmoothAlmostComplexStructure J N) :
    SmoothAlmostComplexStructure (I.prod J) (M × N) :=
  ((A.toContMDiff ⊤).prod (B.toContMDiff ⊤)).toSmooth

/-- The split structure acts separately on the two tangent vectors. -/
theorem discProductStructure_apply (A : SmoothAlmostComplexStructure I M)
    (B : SmoothAlmostComplexStructure J N) (p : M × N)
    (v : TangentSpace (I.prod J) p) :
    discProductStructure A B p v = (A p.1 v.1, B p.2 v.2) := by
  change ((A.toContMDiff ⊤).prod (B.toContMDiff ⊤)).toSmooth p v = _
  rw [ContMDiffAlmostComplexStructure.toSmooth_apply,
    ContMDiffAlmostComplexStructure.prod_apply,
    SmoothAlmostComplexStructure.toContMDiff_apply,
    SmoothAlmostComplexStructure.toContMDiff_apply]
  simp only [Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_symm_apply]

/-- The product holomorphic-disc equation is exactly the pair of factor equations. -/
theorem Disc.isHolomorphic_prod_iff (u : Disc I L) (v : Disc J K)
    (A : SmoothAlmostComplexStructure I M) (B : SmoothAlmostComplexStructure J N) :
    (u.prod v).IsHolomorphic (discProductStructure A B) ↔
      u.IsHolomorphic A ∧ v.IsHolomorphic B := by
  have hD (z : ℂ) (hz : z ∈ openDisc) (w : ℂ) :
      mfderiv 𝓘(ℝ, ℂ) (I.prod J) (u.prod v) z w =
        (mfderiv 𝓘(ℝ, ℂ) I u z w, mfderiv 𝓘(ℝ, ℂ) J v z w) := by
    have hU := ((u.smooth.mono ball_subset_closedBall).mdifferentiableOn (by simp))
    have hV := ((v.smooth.mono ball_subset_closedBall).mdifferentiableOn (by simp))
    change mfderiv 𝓘(ℝ, ℂ) (I.prod J) (fun z ↦ (u z, v z)) z w = _
    rw [mfderiv_prodMk (hU.mdifferentiableAt (isOpen_ball.mem_nhds hz))
      (hV.mdifferentiableAt (isOpen_ball.mem_nhds hz))]
    rfl
  constructor
  · intro h
    constructor
    · intro z hz
      have he := h z hz
      rw [hD z hz Complex.I, hD z hz 1, discProductStructure_apply] at he
      exact congrArg Prod.fst he
    · intro z hz
      have he := h z hz
      rw [hD z hz Complex.I, hD z hz 1, discProductStructure_apply] at he
      exact congrArg Prod.snd he
  · rintro ⟨hu, hv⟩ z hz
    rw [hD z hz Complex.I, hD z hz 1, discProductStructure_apply]
    exact Prod.ext (hu z hz) (hv z hz)

/-- Actual holomorphic product discs are equivalent to pairs of actual factor discs. -/
def holomorphicDiscProductEquiv (A : SmoothAlmostComplexStructure I M)
    (B : SmoothAlmostComplexStructure J N) :
    HolomorphicDisc (I.prod J) (L ×ˢ K) (discProductStructure A B) ≃
      HolomorphicDisc I L A × HolomorphicDisc J K B where
  toFun u := by
    have h : u.val.fst.prod u.val.snd = u.val := by cases u.val; rfl
    have hu := (Disc.isHolomorphic_prod_iff u.val.fst u.val.snd A B).1 (h.symm ▸ u.property)
    exact (⟨u.val.fst, hu.1⟩, ⟨u.val.snd, hu.2⟩)
  invFun u := ⟨u.1.val.prod u.2.val,
    (Disc.isHolomorphic_prod_iff _ _ A B).2 ⟨u.1.property, u.2.property⟩⟩
  left_inv u := by
    apply Subtype.ext
    change u.val.fst.prod u.val.snd = u.val
    cases u.val
    rfl
  right_inv u := by
    apply Prod.ext <;> apply Subtype.ext
    · change (u.1.val.prod u.2.val).fst = u.1.val
      cases u.1.val
      rfl
    · change (u.1.val.prod u.2.val).snd = u.2.val
      cases u.2.val
      rfl

end JainFirst.Floer
