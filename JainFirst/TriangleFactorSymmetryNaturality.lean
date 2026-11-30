module

public import JainFirst.Floer.DiscPotential
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback

/-!
# Naturality of disc evaluation fibres under diffeomorphisms

A diffeomorphism `φ` of the ambient manifold preserving the boundary condition `L` carries
`φ^* J`-holomorphic discs to `J`-holomorphic discs by composition. The complex orientation of
the source is untouched, so the relative class is pushed forward along the induced map of
pairs, without sign. Boundary marks are unchanged and evaluation is composed with `φ`.

Consequently the one-marked evaluation fibre of `(φ^* J, B)` over `p` is in bijection with
the evaluation fibre of `(J, φ_* B)` over `φ p`. In particular the two fibres have the same
cardinality, hence the same mod-two count. No regularity or finiteness is needed for this
bijection.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M}

/-- The map of pairs induced by a diffeomorphism preserving the boundary condition. -/
def diffeoPairMap (φ : M ≃ₘ⟮I, I⟯ M) (hφ : MapsTo φ L L) :
    TopPair.ofSubset (X := TopCat.of M) L ⟶ TopPair.ofSubset (X := TopCat.of M) L :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨φ, φ.continuous⟩) hφ

/-- Pushforward of relative disc classes along a diffeomorphism preserving `L`. -/
def diffeoClassMap (φ : M ≃ₘ⟮I, I⟯ M) (hφ : MapsTo φ L L) :
    DiscClass L →ₗ[ℤ] DiscClass L :=
  (TopPair.singularHomologyMap (diffeoPairMap φ hφ) (ModuleCat.of ℤ ℤ) 2).hom

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The pushforward along the inverse undoes the pushforward. -/
theorem diffeoClassMap_symm_apply (φ : M ≃ₘ⟮I, I⟯ M) (hφ : MapsTo φ L L)
    (hφ' : MapsTo φ.symm L L) (B : DiscClass L) :
    diffeoClassMap φ.symm hφ' (diffeoClassMap φ hφ B) = B := by
  have h : diffeoPairMap φ hφ ≫ diffeoPairMap φ.symm hφ' = 𝟙 _ :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_id, TopCat.comp_app, diffeoPairMap,
        diffeoPairMap, TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply]
      exact φ.symm_apply_apply x)
  change (TopPair.singularHomologyMap (diffeoPairMap φ hφ) (ModuleCat.of ℤ ℤ) 2 ≫
    TopPair.singularHomologyMap (diffeoPairMap φ.symm hφ') (ModuleCat.of ℤ ℤ) 2).hom B = B
  rw [← TopPair.singularHomologyMap_comp, h, TopPair.singularHomologyMap_id]
  rfl

namespace Disc

/-- Composition of a disc with a diffeomorphism preserving the boundary condition. -/
def mapDiffeo (φ : M ≃ₘ⟮I, I⟯ M) (hφ : MapsTo φ L L) (u : Disc I L) : Disc I L where
  toFun := φ ∘ u
  smooth := φ.contMDiff.comp_contMDiffOn u.smooth
  boundary := hφ.comp u.boundary

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp]
theorem mapDiffeo_apply (φ : M ≃ₘ⟮I, I⟯ M) (hφ : MapsTo φ L L) (u : Disc I L) (z : ℂ) :
    u.mapDiffeo φ hφ z = φ (u z) := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The map of pairs of the composite disc is the composite map of pairs. -/
theorem pairMap_mapDiffeo (φ : M ≃ₘ⟮I, I⟯ M) (hφ : MapsTo φ L L) (u : Disc I L) :
    (u.mapDiffeo φ hφ).pairMap = u.pairMap ≫ diffeoPairMap φ hφ :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ by
    rw [TopPair.Hom.fst_comp, TopCat.comp_app]
    simp [diffeoPairMap]
    rfl)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The relative class of the composite disc is the pushforward of the relative class. The
complex orientation of the source is unchanged, so no sign appears. -/
theorem relClass_mapDiffeo (φ : M ≃ₘ⟮I, I⟯ M) (hφ : MapsTo φ L L) (u : Disc I L) :
    (u.mapDiffeo φ hφ).relClass = diffeoClassMap φ hφ u.relClass := by
  rw [relClass, pairMap_mapDiffeo, TopPair.singularHomologyMap_comp]
  rfl

/-- A `φ^* J`-holomorphic disc composed with `φ` is `J`-holomorphic. -/
theorem IsHolomorphic.mapDiffeo {φ : M ≃ₘ⟮I, I⟯ M} (hφ : MapsTo φ L L) {u : Disc I L}
    {J : SmoothAlmostComplexStructure I M}
    (hu : u.IsHolomorphic (SmoothAlmostComplexStructure.pullback φ J)) :
    (u.mapDiffeo φ hφ).IsHolomorphic J := by
  intro z hz
  have hdu : MDifferentiableAt 𝓘(ℝ, ℂ) I u z :=
    (u.smooth.contMDiffAt (mem_of_superset (isOpen_ball.mem_nhds hz)
      ball_subset_closedBall)).mdifferentiableAt (by simp)
  have hdφ : MDifferentiableAt I I φ (u z) := φ.mdifferentiable (by simp) _
  change mfderiv 𝓘(ℝ, ℂ) I (φ ∘ u) z Complex.I =
    J (φ (u z)) (mfderiv 𝓘(ℝ, ℂ) I (φ ∘ u) z (1 : ℂ))
  rw [mfderiv_comp z hdφ hdu]
  change (mfderiv I I φ (u z)) (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I) =
    J (φ (u z)) ((mfderiv I I φ (u z)) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
  rw [hu z hz]
  exact SmoothAlmostComplexStructure.mfderiv_pullback_apply _ _ _ _

end Disc

/-- Pulling back along a diffeomorphism and then along its inverse gives back the structure. -/
theorem pullback_symm_pullback (φ : M ≃ₘ⟮I, I⟯ M) (J : SmoothAlmostComplexStructure I M) :
    SmoothAlmostComplexStructure.pullback φ.symm (SmoothAlmostComplexStructure.pullback φ J) =
      J := by
  rw [← SmoothAlmostComplexStructure.pullback_trans, Diffeomorph.symm_trans_self,
    SmoothAlmostComplexStructure.pullback_refl]

variable (φ : M ≃ₘ⟮I, I⟯ M) (hφ : MapsTo φ L L)

/-- Transport of marked discs. -/
def MarkedDisc.mapDiffeo {k : ℕ} {K J : SmoothAlmostComplexStructure I M}
    (hK : K = SmoothAlmostComplexStructure.pullback φ J) {B B' : DiscClass L}
    (hB : diffeoClassMap φ hφ B = B') (u : MarkedDisc (L := L) K k B) :
    MarkedDisc (L := L) J k B' where
  map := ⟨u.map.val.mapDiffeo φ hφ, Disc.IsHolomorphic.mapDiffeo hφ (hK ▸ u.map.property)⟩
  class_eq := by rw [Disc.relClass_mapDiffeo, u.class_eq, hB]
  mark := u.mark

/-- Transport of marked moduli. -/
def moduliMapDiffeo {k : ℕ} {K J : SmoothAlmostComplexStructure I M}
    (hK : K = SmoothAlmostComplexStructure.pullback φ J) {B B' : DiscClass L}
    (hB : diffeoClassMap φ hφ B = B') :
    DiscModuli (L := L) K k B → DiscModuli (L := L) J k B' :=
  Quotient.map (MarkedDisc.mapDiffeo φ hφ hK hB) (by
    rintro u v ⟨f, h, hm⟩
    exact ⟨f, fun z hz ↦ congrArg φ (h hz), hm⟩)

/-- Evaluation commutes with transport. -/
theorem eval_moduliMapDiffeo {k : ℕ} {K J : SmoothAlmostComplexStructure I M}
    (hK : K = SmoothAlmostComplexStructure.pullback φ J) {B B' : DiscClass L}
    (hB : diffeoClassMap φ hφ B = B') (i : Fin k) (x : DiscModuli (L := L) K k B) :
    (DiscModuli.eval i (moduliMapDiffeo φ hφ hK hB x)).val = φ (DiscModuli.eval i x).val := by
  induction x using Quotient.inductionOn
  rfl

/-- Transport along `φ` followed by transport along `φ⁻¹` is the identity of marked moduli. -/
theorem moduliMapDiffeo_symm_moduliMapDiffeo (hφ' : MapsTo φ.symm L L) {k : ℕ}
    {K J : SmoothAlmostComplexStructure I M}
    (hK : K = SmoothAlmostComplexStructure.pullback φ J)
    (hJ : J = SmoothAlmostComplexStructure.pullback φ.symm K) {B B' : DiscClass L}
    (hB : diffeoClassMap φ hφ B = B') (hB' : diffeoClassMap φ.symm hφ' B' = B)
    (x : DiscModuli (L := L) K k B) :
    moduliMapDiffeo φ.symm hφ' hJ hB' (moduliMapDiffeo φ hφ hK hB x) = x := by
  induction x using Quotient.inductionOn with
  | h u =>
    refine Quotient.sound ⟨DiscAutomorphism.refl, fun z _ ↦ ?_, fun _ ↦ rfl⟩
    exact φ.symm_apply_apply (u.map.val z)

/-- The one-marked evaluation fibre of `(φ^* J, B)` over `p` is in bijection with the
evaluation fibre of `(J, φ_* B)` over `φ p`. -/
def discEvaluationFiberEquiv (hφ' : MapsTo φ.symm L L) (J : SmoothAlmostComplexStructure I M)
    {B B' : DiscClass L} (hB : diffeoClassMap φ hφ B = B') (p q : L) (hq : q.val = φ p.val) :
    DiscEvaluationFiber (SmoothAlmostComplexStructure.pullback φ J) B p ≃
      DiscEvaluationFiber J B' q where
  toFun x := ⟨moduliMapDiffeo φ hφ rfl hB x.val, Subtype.ext (by
    rw [eval_moduliMapDiffeo, x.property, hq])⟩
  invFun y := Subtype.mk (moduliMapDiffeo φ.symm hφ' (pullback_symm_pullback φ J).symm
      (by rw [← hB, diffeoClassMap_symm_apply]) y.val) (Subtype.ext (by
    rw [eval_moduliMapDiffeo, y.property, hq, Diffeomorph.symm_apply_apply]))
  left_inv x := Subtype.ext (moduliMapDiffeo_symm_moduliMapDiffeo φ hφ hφ' rfl
    (pullback_symm_pullback φ J).symm hB _ x.val)
  right_inv y := by
    obtain ⟨x, hx⟩ := y
    apply Subtype.ext
    change moduliMapDiffeo φ hφ rfl hB (moduliMapDiffeo φ.symm hφ' _ _ x) = x
    induction x using Quotient.inductionOn with
    | h u =>
      exact Quotient.sound (s := MarkedDisc.reparametrization J 1 B')
        ⟨DiscAutomorphism.refl, fun z _ ↦ φ.apply_symm_apply (u.map.val z), fun _ ↦ rfl⟩

/-- Naturality of evaluation counts: the mod-two count of `(φ^* J, B)` over `p` equals the
count of `(J, φ_* B)` over `φ p`. The equality holds for cardinalities, without finiteness or
regularity hypotheses. -/
theorem card_discEvaluationFiber_pullback (hφ' : MapsTo φ.symm L L)
    (J : SmoothAlmostComplexStructure I M) {B B' : DiscClass L}
    (hB : diffeoClassMap φ hφ B = B') (p q : L) (hq : q.val = φ p.val) :
    Nat.card (DiscEvaluationFiber (SmoothAlmostComplexStructure.pullback φ J) B p) =
      Nat.card (DiscEvaluationFiber J B' q) :=
  Nat.card_congr (discEvaluationFiberEquiv φ hφ hφ' J hB p q hq)

end JainFirst.Floer
