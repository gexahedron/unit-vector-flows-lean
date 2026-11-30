module

public import JainFirst.Floer.V4.Cards.PotentialVertex
public import JainFirst.J0SplitDiscs
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Floer.Triangle
import all JainFirst.GraphBranes
import all JainFirst.Floer.V4.DiscPotentials
import all JainFirst.Floer.V4.Cards.PotentialVertex
import all JainFirst.SphereProductMaslovSections
import all TauCeti.Topology.Category.TopPair

/-!
# Projection and insertion of actual vertex discs

The coordinate projections and the fixed-complement inclusions preserve the product
holomorphic equation. Their maps on relative classes are the maps already used by the
vertex Maslov function and by the background brane evaluation.
-/

public noncomputable section

open CategoryTheory Filter Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

private theorem triangle_coordinates_holomorphic
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure) :
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TrineComplexCoordinates)
      (triangleCoordinates ∘ u.val) openDisc := by
  obtain ⟨v, hv⟩ := eqOn_round u.val u.property
  have he : EqOn (triangleCoordinates ∘ u.val) v closedDisc := by
    intro z hz
    change triangleCoordinates (u.val z) = v z
    rw [← hv hz, triangleCoordinates_apply]
    exact riemannTrineToRound.symm_apply_apply (v z)
  exact v.holomorphic.congr (he.mono ball_subset_closedBall)

private theorem triangle_holomorphic_of_coordinates (u : Disc triangleModel triangle)
    (h : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TrineComplexCoordinates)
      (triangleCoordinates ∘ u) openDisc) : u.IsHolomorphic triangleProductStructure := by
  intro z hz
  have hd := (u.smooth.contMDiffAt (mem_of_superset (isOpen_ball.mem_nhds hz)
    ball_subset_closedBall)).mdifferentiableAt (by simp)
  have hh := isPseudoholomorphicAt_ofComplexManifold_iff.mpr
    ((h z hz).mdifferentiableAt (isOpen_ball.mem_nhds hz))
  have hl := (isPseudoholomorphicAt_iff_mfderiv.mp hh).2 (1 : ℂ)
  rw [mfderiv_comp z (triangleCoordinates.mdifferentiable (by simp) _) hd] at hl
  change
    mfderiv triangleModel 𝓘(ℝ, TrineComplexCoordinates) triangleCoordinates (u z)
      (mfderiv 𝓘(ℝ, ℂ) triangleModel u z
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z (1 : ℂ))) =
      SmoothAlmostComplexStructure.ofComplexManifold TrineComplexCoordinates
        RiemannTrineProduct (triangleCoordinates (u z))
        (mfderiv triangleModel 𝓘(ℝ, TrineComplexCoordinates) triangleCoordinates (u z)
          (mfderiv 𝓘(ℝ, ℂ) triangleModel u z (1 : ℂ))) at hl
  apply (triangleCoordinates.isInvertible_mfderiv (by simp)).injective
  have hl' :
      mfderiv triangleModel 𝓘(ℝ, TrineComplexCoordinates) triangleCoordinates (u z)
          (mfderiv 𝓘(ℝ, ℂ) triangleModel u z Complex.I) =
        SmoothAlmostComplexStructure.ofComplexManifold TrineComplexCoordinates
          RiemannTrineProduct (triangleCoordinates (u z))
          (mfderiv triangleModel 𝓘(ℝ, TrineComplexCoordinates) triangleCoordinates (u z)
            (mfderiv 𝓘(ℝ, ℂ) triangleModel u z (1 : ℂ))) := by
    simpa only [SmoothAlmostComplexStructure.ofComplexManifold_apply, smul_eq_mul,
      mul_one, ContinuousLinearMap.comp_apply] using hl
  exact hl'.trans (SmoothAlmostComplexStructure.mfderiv_pullback_apply
    triangleCoordinates
    (SmoothAlmostComplexStructure.ofComplexManifold TrineComplexCoordinates
      RiemannTrineProduct) (u z)
    (mfderiv 𝓘(ℝ, ℂ) triangleModel u z (1 : ℂ))).symm

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The actual smooth triangle disc obtained by reading the three incident darts. -/
def vertexDiscProjection (v : V) (u : Disc (sphereProductModel (Dart E))
    G.vertexConstraint) : Disc triangleModel triangle where
  toFun z := (u z (φ v 0).val, u z (φ v 1).val, u z (φ v 2).val)
  smooth := (contMDiff_apply.comp_contMDiffOn u.smooth).prodMk
    ((contMDiff_apply.comp_contMDiffOn u.smooth).prodMk
      (contMDiff_apply.comp_contMDiffOn u.smooth))
  boundary z hz := by
    change trineMomentCoordinates _ = 0
    apply (trineMomentCoordinates_eq_zero_iff_mem_trine _).2
    convert (G.mem_vertexConstraint_iff_trine φ _).1 (u.boundary hz) v using 1
    funext i
    fin_cases i <;> rfl

/-- Projection of an actual product-holomorphic vertex disc is product holomorphic. -/
def vertexHolomorphicProjection (v : V)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint
      (potentialProductStructure (Dart E))) :
    HolomorphicDisc triangleModel triangle triangleProductStructure := by
  refine ⟨vertexDiscProjection G φ v u.val, triangle_holomorphic_of_coordinates _ ?_⟩
  have h := potentialDisc_coordinates_holomorphic u
  have hc (d : Dart E) : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun z ↦ potentialSphereCoordinates (Dart E) (u.val z) d) openDisc := by
    intro z hz
    have hi : MDifferentiableAt 𝓘(ℂ, Dart E → ℂ) 𝓘(ℂ, ℂ)
        (fun p : Dart E → OnePoint ℂ ↦ p d)
        (potentialSphereCoordinates (Dart E) (u.val z)) := by
      rw [← pi_self_model ℂ ℂ (Dart E)]
      exact mdifferentiableAt_apply
    exact (hi.comp z ((h z hz).mdifferentiableAt
      (isOpen_ball.mem_nhds hz))).mdifferentiableWithinAt
  have he : triangleCoordinates ∘ vertexDiscProjection G φ v u.val =
      fun z ↦ (potentialSphereCoordinates (Dart E) (u.val z) (φ v 0).val,
        potentialSphereCoordinates (Dart E) (u.val z) (φ v 1).val,
        potentialSphereCoordinates (Dart E) (u.val z) (φ v 2).val) := rfl
  rw [he]
  simpa only [modelWithCornersSelf_prod] using
    (hc (φ v 0).val).prodMk ((hc (φ v 1).val).prodMk (hc (φ v 2).val))

omit [Fintype V] in
/-- The projected disc has the projected integral relative class. -/
theorem vertexDiscProjection_relClass (v : V)
    (u : Disc (sphereProductModel (Dart E)) G.vertexConstraint) :
    (vertexDiscProjection G φ v u).relClass =
      TopPair.singularHomologyMap (vertexProjection G φ v) Zₘ 2 u.relClass := by
  have hp : (vertexDiscProjection G φ v u).pairMap =
      u.pairMap ≫ vertexProjection G φ v := by
    apply TopPair.hom_ext_of_fst
    exact TopCat.ext fun _ ↦ rfl
  rw [Disc.relClass, hp, TopPair.singularHomologyMap_comp]
  rfl

/-- The global Maslov value is the sum of the indices of the actual projected discs. -/
theorem vertexMaslov_eq_sum_projections
    (u : Disc (sphereProductModel (Dart E)) G.vertexConstraint) :
    vertexMaslov G φ u.relClass =
      ∑ v, trineRelativeMaslov (vertexDiscProjection G φ v u).relClass := by
  simp only [vertexMaslov, vertexDiscProjection_relClass]

omit [Fintype V] in
private theorem factor_apply (v : V) (p : G.vertexConstraint)
    (x : TrineProduct) (i : Fin 3) :
    (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) x (φ v i).val = trineSphereProjection i x :=
  DFunLike.congr_fun (Graph.eval_insertCoordinates (G.vertexDart v (φ v))
    trineSphereProjection p.val i) x

omit [Fintype V] in
private theorem factor_apply_other (v : V) (p : G.vertexConstraint)
    (x : TrineProduct) (d : Dart E) (hd : G.vertex d ≠ v) :
    (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) x d = p.val d := by
  apply DFunLike.congr_fun (Graph.eval_insertCoordinates_of_notMem
    (G.vertexDart v (φ v)) trineSphereProjection p.val ?_) x
  rintro ⟨i, hi⟩
  exact hd ((congrArg G.vertex hi).symm.trans (φ v i).property)

/-- Insertion fixes every dart outside the chosen vertex and uses the actual factor map. -/
def vertexDiscInsertion (v : V) (p : G.vertexConstraint)
    (u : Disc triangleModel triangle) :
    Disc (sphereProductModel (Dart E)) G.vertexConstraint where
  toFun := (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) ∘ u
  smooth := by
    apply contMDiffOn_pi_iff.2
    intro d
    change ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞
      (fun z ↦ (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) (u z) d) closedDisc
    by_cases hd : G.vertex d = v
    · obtain ⟨i, hi⟩ := (φ v).surjective ⟨d, hd⟩
      have hdi : (φ v i).val = d := congrArg Subtype.val hi
      have he : (fun z ↦ (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) (u z) d) =
          fun z ↦ trineSphereProjection i (u z) := by
        funext z
        rw [← hdi, factor_apply]
      rw [he]
      simp only [trineSphereProjection_apply]
      fin_cases i
      · exact contMDiff_fst.comp_contMDiffOn u.smooth
      · exact (contMDiff_fst.comp contMDiff_snd).comp_contMDiffOn u.smooth
      · exact (contMDiff_snd.comp contMDiff_snd).comp_contMDiffOn u.smooth
    · simpa only [factor_apply_other G φ v p _ d hd] using
        (contMDiffOn_const : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun _ : ℂ ↦ p.val d) closedDisc)
  boundary z hz := by
    exact (TopPair.Hom.snd (G.vertexBraneFactor φ v p)
      ⟨u z, u.boundary hz⟩).property

omit [Fintype V] in
/-- Insertion pushes the actual relative disc class along the prescribed brane factor. -/
theorem vertexDiscInsertion_relClass (v : V) (p : G.vertexConstraint)
    (u : Disc triangleModel triangle) :
    (vertexDiscInsertion G φ v p u).relClass =
      TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) Zₘ 2 u.relClass := by
  have hp : (vertexDiscInsertion G φ v p u).pairMap =
      u.pairMap ≫ G.vertexBraneFactor φ v p := by
    apply TopPair.hom_ext_of_fst
    exact TopCat.ext fun _ ↦ rfl
  rw [Disc.relClass, hp, TopPair.singularHomologyMap_comp]
  rfl

/-- Insertion of an actual triangle disc preserves the fixed product holomorphic equation. -/
def vertexHolomorphicInsertion (v : V) (p : G.vertexConstraint)
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure) :
    HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint
      (potentialProductStructure (Dart E)) := by
  refine ⟨vertexDiscInsertion G φ v p u.val,
    potentialDisc_isHolomorphic_of_coordinates _ ?_⟩
  rw [← pi_self_model ℂ ℂ (Dart E)]
  apply mdifferentiableOn_pi_iff.2
  intro d
  change MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
    (fun z ↦ potentialSphereCoordinates (Dart E)
      (vertexDiscInsertion G φ v p u.val z) d) openDisc
  by_cases hd : G.vertex d = v
  · obtain ⟨i, hi⟩ := (φ v).surjective ⟨d, hd⟩
    have hdi : (φ v i).val = d := congrArg Subtype.val hi
    have hc := triangle_coordinates_holomorphic u
    have he : (fun z ↦ (potentialSphereCoordinates (Dart E)
        (vertexDiscInsertion G φ v p u.val z)) d) =
        fun z ↦ sphereDiffeomorph.symm (trineSphereProjection i (u.val z)) := by
      funext z
      change sphereDiffeomorph.symm
        ((TopPair.Hom.fst (G.vertexBraneFactor φ v p)) (u.val z) d) = _
      rw [← hdi, factor_apply]
    rw [he]
    change MDifferentiableOn 𝓘(ℂ, ℂ)
      (𝓘(ℂ, ℂ).prod (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ))) _ _ at hc
    intro z hz
    have hcz := hc z hz
    simp only [trineSphereProjection_apply]
    fin_cases i
    · exact hcz.fst
    · exact hcz.snd.fst
    · exact hcz.snd.snd
  · have he : (fun z ↦ (potentialSphereCoordinates (Dart E)
        (vertexDiscInsertion G φ v p u.val z)) d) =
        fun _ ↦ OnePoint.homeomorphSphere.symm (p.val d) := by
      funext z
      rw [potentialSphereCoordinates_apply]
      exact congrArg OnePoint.homeomorphSphere.symm (factor_apply_other G φ v p _ d hd)
    rw [he]
    exact mdifferentiableOn_const

/-- Agreement on the closed source identifies the actual integral disc classes. -/
theorem disc_relClass_eq_of_eqOn
    {F H M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {L : Set M}
    {u w : Disc I L} (h : EqOn u w closedDisc) : u.relClass = w.relClass := by
  have hp : u.pairMap = w.pairMap := by
    apply TopPair.hom_ext_of_fst
    exact TopCat.ext fun z ↦ h (TrineHolomorphicDisc.diskComplexParameter_mem z)
  rw [Disc.relClass, Disc.relClass, hp]

/-- A disc constant on its actual source represents zero in relative homology. -/
theorem disc_relClass_eq_zero_of_not_nonconstant
    {F H M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {L : Set M}
    (u : Disc I L) (h : ¬ u.Nonconstant) : u.relClass = 0 := by
  let b : discBoundary := ⟨1, by simp⟩
  let g : (diskBoundaryPair.{0} 2).fst ⟶ (TopPair.ofSubset (X := TopCat.of M) L).snd :=
    TopCat.ofHom (ContinuousMap.const _ (u.eval b))
  have hg : g ≫ (TopPair.ofSubset (X := TopCat.of M) L).map =
      TopPair.Hom.fst u.pairMap := by
    apply TopCat.ext
    intro z
    change u 1 = u (diskComplexParameter z)
    by_contra hn
    exact h ⟨⟨1, by simp⟩, ⟨_, TrineHolomorphicDisc.diskComplexParameter_mem z⟩, hn⟩
  rw [Disc.relClass, TopPair.singularHomologyMap_eq_zero_of_fac _ Zₘ g hg]
  rfl

omit [Fintype V] in
/-- The chosen factor is recovered exactly after insertion, including outside the source. -/
theorem vertexDiscProjection_insertion (v : V) (p : G.vertexConstraint)
    (u : Disc triangleModel triangle) :
    EqOn (vertexDiscProjection G φ v (vertexDiscInsertion G φ v p u)) u closedDisc := by
  intro z _
  change ((TopPair.Hom.fst (G.vertexBraneFactor φ v p)) (u z) (φ v 0).val,
    (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) (u z) (φ v 1).val,
    (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) (u z) (φ v 2).val) = u z
  simp only [factor_apply, trineSphereProjection_apply]
  rfl

omit [Fintype V] in
/-- Each other factor of an inserted disc is constant on the closed source. -/
theorem vertexDiscProjection_insertion_other (v w : V) (hw : w ≠ v)
    (p : G.vertexConstraint) (u : Disc triangleModel triangle) :
    ¬ (vertexDiscProjection G φ w (vertexDiscInsertion G φ v p u)).Nonconstant := by
  rintro ⟨z, z', h⟩
  apply h
  change ((TopPair.Hom.fst (G.vertexBraneFactor φ v p)) (u z) (φ w 0).val,
    (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) (u z) (φ w 1).val,
    (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) (u z) (φ w 2).val) =
      ((TopPair.Hom.fst (G.vertexBraneFactor φ v p)) (u z') (φ w 0).val,
        (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) (u z') (φ w 1).val,
        (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) (u z') (φ w 2).val)
  simp only [factor_apply_other G φ v p _ _
    (show G.vertex (φ w 0).val ≠ v by simpa only [(φ w 0).property] using hw),
    factor_apply_other G φ v p _ _
    (show G.vertex (φ w 1).val ≠ v by simpa only [(φ w 1).property] using hw),
    factor_apply_other G φ v p _ _
    (show G.vertex (φ w 2).val ≠ v by simpa only [(φ w 2).property] using hw)]

omit [Fintype V] in
/-- The local Maslov value of every projection of an inserted disc. -/
theorem vertexDiscInsertion_factor_maslov (v w : V) (p : G.vertexConstraint)
    (u : Disc triangleModel triangle) :
    trineRelativeMaslov (vertexDiscProjection G φ w
      (vertexDiscInsertion G φ v p u)).relClass =
        (by classical exact if w = v then trineRelativeMaslov u.relClass else 0) := by
  classical
  split_ifs with hw
  · subst w
    rw [disc_relClass_eq_of_eqOn (vertexDiscProjection_insertion G φ v p u)]
  · rw [disc_relClass_eq_zero_of_not_nonconstant _
      (vertexDiscProjection_insertion_other G φ v w hw p u), map_zero]

omit [Fintype V] in
/-- Inserting the factor value of the marked base point returns that same global point. -/
theorem vertexDiscInsertion_eval (v : V) (p : G.vertexConstraint)
    (u : Disc triangleModel triangle) (z : discBoundary)
    (hz : u.eval z = vertexEvaluationPoint G φ p v) :
    (vertexDiscInsertion G φ v p u).eval z = p := by
  apply Subtype.ext
  funext d
  change (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) (u z) d = p.val d
  by_cases hd : G.vertex d = v
  · obtain ⟨i, hi⟩ := (φ v).surjective ⟨d, hd⟩
    have hdi : (φ v i).val = d := congrArg Subtype.val hi
    rw [← hdi, factor_apply]
    have he := congrArg Subtype.val hz
    change u z = (p.val (φ v 0).val, p.val (φ v 1).val, p.val (φ v 2).val) at he
    rw [he, trineSphereProjection_apply]
    fin_cases i <;> rfl
  · exact factor_apply_other G φ v p _ d hd


omit [Fintype V] in
/-- The prescribed pair projection is a left inverse of the prescribed factor inclusion. -/
theorem vertexProjection_vertexBraneFactor (v : V) (p : G.vertexConstraint) :
    G.vertexBraneFactor φ v p ≫ vertexProjection G φ v = 𝟙 trinePair := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro x
  change ((TopPair.Hom.fst (G.vertexBraneFactor φ v p)) x (φ v 0).val,
    (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) x (φ v 1).val,
    (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) x (φ v 2).val) = x
  simp only [factor_apply, trineSphereProjection_apply]
  rfl

omit [Fintype V] in
/-- Projection of an inserted integral class recovers that class. -/
theorem vertexProjection_insertedClass (v : V) (p : G.vertexConstraint)
    (B : DiscClass triangle) :
    TopPair.singularHomologyMap (vertexProjection G φ v) Zₘ 2
      (TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) Zₘ 2 B) = B := by
  rw [← ModuleCat.comp_apply, ← TopPair.singularHomologyMap_comp,
    vertexProjection_vertexBraneFactor, TopPair.singularHomologyMap_id]
  rfl

omit [Fintype V] in
/-- In every other factor the inserted relative class is zero. -/
theorem vertexProjection_insertedClass_other (v w : V) (hw : w ≠ v)
    (p : G.vertexConstraint) (B : DiscClass triangle) :
    TopPair.singularHomologyMap (vertexProjection G φ w) Zₘ 2
      (TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) Zₘ 2 B) = 0 := by
  let f := G.vertexBraneFactor φ v p ≫ vertexProjection G φ w
  let g : trinePair.fst ⟶ trinePair.snd :=
    TopCat.ofHom (ContinuousMap.const _ (vertexEvaluationPoint G φ p w))
  have hg : g ≫ trinePair.map = TopPair.Hom.fst f := by
    apply TopCat.ext
    intro x
    change _ = ((TopPair.Hom.fst (G.vertexBraneFactor φ v p)) x (φ w 0).val,
      (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) x (φ w 1).val,
      (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) x (φ w 2).val)
    simp only [factor_apply_other G φ v p _ _
      (show G.vertex (φ w 0).val ≠ v by simpa only [(φ w 0).property] using hw),
      factor_apply_other G φ v p _ _
      (show G.vertex (φ w 1).val ≠ v by simpa only [(φ w 1).property] using hw),
      factor_apply_other G φ v p _ _
      (show G.vertex (φ w 2).val ≠ v by simpa only [(φ w 2).property] using hw)]
    rfl
  rw [← ModuleCat.comp_apply, ← TopPair.singularHomologyMap_comp,
    TopPair.singularHomologyMap_eq_zero_of_fac f Zₘ g hg]
  rfl

/-- The global Maslov pairing on every inserted class is the factor pairing. -/
theorem vertexMaslov_insertedClass (v : V) (p : G.vertexConstraint)
    (B : DiscClass triangle) :
    vertexMaslov G φ
      (TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) Zₘ 2 B) =
        trineRelativeMaslov B := by
  classical
  unfold vertexMaslov
  rw [Finset.sum_eq_single v]
  · rw [vertexProjection_insertedClass]
  · intro w _ hw
    rw [vertexProjection_insertedClass_other G φ v w hw p B, map_zero]
  · simp


omit [Fintype V] in
/-- A projected component is exactly its incident dart coordinate. -/
theorem vertexDiscProjection_component (v : V)
    (u : Disc (sphereProductModel (Dart E)) G.vertexConstraint) (z : ℂ) (i : Fin 3) :
    trineSphereProjection i (vertexDiscProjection G φ v u z) = u z (φ v i).val := by
  rw [trineSphereProjection_apply]
  fin_cases i <;> rfl

omit [Fintype V] in
/-- Boundary evaluation commutes with the actual vertex projection. -/
theorem vertexDiscProjection_eval (v : V)
    (u : Disc (sphereProductModel (Dart E)) G.vertexConstraint) (z : discBoundary) :
    (vertexDiscProjection G φ v u).eval z = vertexEvaluationPoint G φ (u.eval z) v := by
  apply Subtype.ext
  rfl

/-- Inserting a factor disc preserves its Maslov index in the actual global pairing. -/
theorem vertexDiscInsertion_maslov (v : V) (p : G.vertexConstraint)
    (u : Disc triangleModel triangle) :
    vertexMaslov G φ (vertexDiscInsertion G φ v p u).relClass =
      trineRelativeMaslov u.relClass := by
  rw [vertexDiscInsertion_relClass, vertexMaslov_insertedClass]

end JainFirst.Floer.V4
