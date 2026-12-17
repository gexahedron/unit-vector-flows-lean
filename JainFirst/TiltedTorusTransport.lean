module

public import JainFirst.TriangleFactorSymmetryNaturality
public import JainFirst.BackgroundBrane

/-!
# Transport to a different boundary support

The naturality lemmas for triangle symmetries keep the boundary support fixed. Here the
support may change: a diffeomorphism identifies `L` with `L'`. Relative classes, actual
marked moduli, evaluation fibres and the weighted potential are transported together.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.TiltedTorus

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L L' : Set M}

/-- A diffeomorphism as a map between pairs with possibly different boundary supports. -/
def pairMap (φ : M ≃ₘ⟮I, I⟯ M) (hφ : MapsTo φ L L') :
    TopPair.ofSubset (X := TopCat.of M) L ⟶ TopPair.ofSubset (X := TopCat.of M) L' :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨φ, φ.continuous⟩) hφ

/-- The induced map on actual integral relative disc classes. -/
def classMap (φ : M ≃ₘ⟮I, I⟯ M) (hφ : MapsTo φ L L') :
    DiscClass L →ₗ[ℤ] DiscClass L' :=
  (TopPair.singularHomologyMap (pairMap φ hφ) (ModuleCat.of ℤ ℤ) 2).hom

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem pairMap_comp_symm (φ : M ≃ₘ⟮I, I⟯ M)
    (hφ : MapsTo φ L L') (hφ' : MapsTo φ.symm L' L) :
    pairMap φ hφ ≫ pairMap φ.symm hφ' = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_id, TopCat.comp_app, pairMap, pairMap,
      TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply]
    exact φ.symm_apply_apply x)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The inverse ambient diffeomorphism undoes the relative class transport. -/
theorem classMap_symm (φ : M ≃ₘ⟮I, I⟯ M)
    (hφ : MapsTo φ L L') (hφ' : MapsTo φ.symm L' L) (B : DiscClass L) :
    classMap φ.symm hφ' (classMap φ hφ B) = B := by
  change (TopPair.singularHomologyMap (pairMap φ hφ) (ModuleCat.of ℤ ℤ) 2 ≫
    TopPair.singularHomologyMap (pairMap φ.symm hφ') (ModuleCat.of ℤ ℤ) 2).hom B = B
  rw [← TopPair.singularHomologyMap_comp, pairMap_comp_symm,
    TopPair.singularHomologyMap_id]
  rfl

/-- Relative class transport is an integral linear equivalence. -/
def classEquiv (φ : M ≃ₘ⟮I, I⟯ M)
    (hφ : MapsTo φ L L') (hφ' : MapsTo φ.symm L' L) : DiscClass L ≃ₗ[ℤ] DiscClass L' where
  toLinearMap := classMap φ hφ
  invFun := classMap φ.symm hφ'
  left_inv := classMap_symm φ hφ hφ'
  right_inv B := by
    have h : pairMap φ.symm hφ' ≫ pairMap φ hφ = 𝟙 _ :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
        rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_id, TopCat.comp_app, pairMap, pairMap,
          TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply]
        exact φ.apply_symm_apply x)
    change (TopPair.singularHomologyMap (pairMap φ.symm hφ') (ModuleCat.of ℤ ℤ) 2 ≫
      TopPair.singularHomologyMap (pairMap φ hφ) (ModuleCat.of ℤ ℤ) 2).hom B = B
    rw [← TopPair.singularHomologyMap_comp, h, TopPair.singularHomologyMap_id]
    rfl

/-- Composition with an ambient diffeomorphism changes the boundary support. -/
def mapDisc (φ : M ≃ₘ⟮I, I⟯ M) (hφ : MapsTo φ L L') (u : Disc I L) : Disc I L' where
  toFun := φ ∘ u
  smooth := φ.contMDiff.comp_contMDiffOn u.smooth
  boundary := hφ.comp u.boundary

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The pair map of a transported disc is the composite pair map. -/
theorem pairMap_mapDisc (φ : M ≃ₘ⟮I, I⟯ M) (hφ : MapsTo φ L L') (u : Disc I L) :
    (mapDisc φ hφ u).pairMap = u.pairMap ≫ pairMap φ hφ :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ by
    rw [TopPair.Hom.fst_comp, TopCat.comp_app]
    simp [pairMap]
    rfl)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The relative class of a transported disc has no additional orientation sign. -/
theorem relClass_mapDisc (φ : M ≃ₘ⟮I, I⟯ M) (hφ : MapsTo φ L L') (u : Disc I L) :
    (mapDisc φ hφ u).relClass = classMap φ hφ u.relClass := by
  rw [Disc.relClass, pairMap_mapDisc, TopPair.singularHomologyMap_comp]
  rfl

/-- Transport preserves the holomorphic equation with the pulled-back target structure. -/
theorem holomorphic_mapDisc (φ : M ≃ₘ⟮I, I⟯ M) (hφ : MapsTo φ L L')
    {u : Disc I L} {J : SmoothAlmostComplexStructure I M}
    (hu : u.IsHolomorphic (SmoothAlmostComplexStructure.pullback φ J)) :
    (mapDisc φ hφ u).IsHolomorphic J := by
  intro z hz
  have hdu : MDifferentiableAt 𝓘(ℝ, ℂ) I u z :=
    (u.smooth.contMDiffAt (mem_of_superset (Metric.isOpen_ball.mem_nhds hz)
      Metric.ball_subset_closedBall)).mdifferentiableAt (by simp)
  have hdφ : MDifferentiableAt I I φ (u z) := φ.mdifferentiable (by simp) _
  change mfderiv 𝓘(ℝ, ℂ) I (φ ∘ u) z Complex.I =
    J (φ (u z)) (mfderiv 𝓘(ℝ, ℂ) I (φ ∘ u) z (1 : ℂ))
  rw [mfderiv_comp z hdφ hdu]
  change (mfderiv I I φ (u z)) (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I) = _
  rw [hu z hz]
  exact SmoothAlmostComplexStructure.mfderiv_pullback_apply _ _ _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- With the same boundary support this is the existing symmetry transport. -/
theorem mapDisc_eq_mapDiffeo (φ : M ≃ₘ⟮I, I⟯ M) (hφ : MapsTo φ L L) (u : Disc I L) :
    mapDisc φ hφ u = u.mapDiffeo φ hφ := rfl

/-- Transport of marked solutions to a different boundary support. -/
def mapMarked (φ : M ≃ₘ⟮I, I⟯ M) (hφ : MapsTo φ L L')
    {J K : SmoothAlmostComplexStructure I M}
    (hK : K = SmoothAlmostComplexStructure.pullback φ J)
    {k : ℕ} {B : DiscClass L} {B' : DiscClass L'} (hB : classMap φ hφ B = B')
    (u : MarkedDisc (L := L) K k B) : MarkedDisc (L := L') J k B' where
  map := ⟨mapDisc φ hφ u.map.val, holomorphic_mapDisc φ hφ (hK ▸ u.map.property)⟩
  class_eq := by rw [relClass_mapDisc, u.class_eq, hB]
  mark := u.mark

/-- Transport descends to the actual quotient by holomorphic reparametrization. -/
def mapModuli (φ : M ≃ₘ⟮I, I⟯ M) (hφ : MapsTo φ L L')
    {J K : SmoothAlmostComplexStructure I M}
    (hK : K = SmoothAlmostComplexStructure.pullback φ J)
    {k : ℕ} {B : DiscClass L} {B' : DiscClass L'} (hB : classMap φ hφ B = B') :
    DiscModuli (L := L) K k B → DiscModuli (L := L') J k B' :=
  Quotient.map (mapMarked φ hφ hK hB) (by
    rintro u v ⟨f, h, hm⟩
    exact ⟨f, fun z hz ↦ congrArg φ (h hz), hm⟩)

/-- Boundary evaluation commutes with changing the boundary support. -/
theorem eval_mapModuli (φ : M ≃ₘ⟮I, I⟯ M) (hφ : MapsTo φ L L')
    {J K : SmoothAlmostComplexStructure I M}
    (hK : K = SmoothAlmostComplexStructure.pullback φ J)
    {k : ℕ} {B : DiscClass L} {B' : DiscClass L'} (hB : classMap φ hφ B = B')
    (i : Fin k) (u : DiscModuli (L := L) K k B) :
    (DiscModuli.eval i (mapModuli φ hφ hK hB u)).val = φ (DiscModuli.eval i u).val := by
  induction u using Quotient.inductionOn
  rfl

private theorem mapModuli_inverse (φ : M ≃ₘ⟮I, I⟯ M)
    (hφ : MapsTo φ L L') (hφ' : MapsTo φ.symm L' L)
    {J K : SmoothAlmostComplexStructure I M}
    (hK : K = SmoothAlmostComplexStructure.pullback φ J)
    (hJ : J = SmoothAlmostComplexStructure.pullback φ.symm K)
    {k : ℕ} {B : DiscClass L} {B' : DiscClass L'}
    (hB : classMap φ hφ B = B') (hB' : classMap φ.symm hφ' B' = B)
    (u : DiscModuli (L := L) K k B) :
    mapModuli φ.symm hφ' hJ hB' (mapModuli φ hφ hK hB u) = u := by
  induction u using Quotient.inductionOn with
  | h u =>
    exact Quotient.sound ⟨DiscAutomorphism.refl,
      fun z _ ↦ φ.symm_apply_apply (u.map.val z), fun _ ↦ rfl⟩

/-- The evaluation fibres on the original and moved supports are in bijection. -/
def evaluationFiberEquiv (φ : M ≃ₘ⟮I, I⟯ M)
    (hφ : MapsTo φ L L') (hφ' : MapsTo φ.symm L' L)
    (J : SmoothAlmostComplexStructure I M) {B : DiscClass L} {B' : DiscClass L'}
    (hB : classMap φ hφ B = B') (p : L) (q : L') (hq : q.val = φ p.val) :
    DiscEvaluationFiber (SmoothAlmostComplexStructure.pullback φ J) B p ≃
      DiscEvaluationFiber J B' q where
  toFun u := ⟨mapModuli φ hφ rfl hB u.val, Subtype.ext (by
    rw [eval_mapModuli, u.property, hq])⟩
  invFun u := ⟨mapModuli φ.symm hφ' (pullback_symm_pullback φ J).symm
      (by rw [← hB, classMap_symm]) u.val, Subtype.ext (by
        rw [eval_mapModuli, u.property, hq, Diffeomorph.symm_apply_apply])⟩
  left_inv u := Subtype.ext (by
    apply mapModuli_inverse φ hφ hφ' rfl (pullback_symm_pullback φ J).symm)
  right_inv u := by
    obtain ⟨x, hx⟩ := u
    apply Subtype.ext
    change mapModuli φ hφ rfl hB (mapModuli φ.symm hφ' _ _ x) = x
    induction x using Quotient.inductionOn with
    | h u =>
      exact Quotient.sound (s := MarkedDisc.reparametrization J 1 B')
        ⟨DiscAutomorphism.refl, fun z _ ↦ φ.apply_symm_apply (u.map.val z), fun _ ↦ rfl⟩

/-- Moving a support preserves the cardinality, hence the mod-two evaluation count. -/
theorem card_evaluationFiber (φ : M ≃ₘ⟮I, I⟯ M)
    (hφ : MapsTo φ L L') (hφ' : MapsTo φ.symm L' L)
    (J : SmoothAlmostComplexStructure I M) {B : DiscClass L} {B' : DiscClass L'}
    (hB : classMap φ hφ B = B') (p : L) (q : L') (hq : q.val = φ p.val) :
    Nat.card (DiscEvaluationFiber (SmoothAlmostComplexStructure.pullback φ J) B p) =
      Nat.card (DiscEvaluationFiber J B' q) :=
  Nat.card_congr (evaluationFiberEquiv φ hφ hφ' J hB p q hq)

/-- A lift on the original support transports contravariantly along the inverse map. -/
def transportLift (φ : M ≃ₘ⟮I, I⟯ M) (hφ' : MapsTo φ.symm L' L)
    {A : ModuleCat.{0} ℤ} {χ : CohomologyTwo A (TopCat.of M)}
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L) A χ) :
    BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L') A
      (TopCat.singularCohomologyMap (TopPair.Hom.fst (pairMap φ.symm hφ')) 2 χ) :=
  β.pullback (pairMap φ.symm hφ')

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The transported lift gives the same weight to the transported relative class. -/
theorem evaluate_transportLift (φ : M ≃ₘ⟮I, I⟯ M)
    (hφ : MapsTo φ L L') (hφ' : MapsTo φ.symm L' L)
    {A : ModuleCat.{0} ℤ} {χ : CohomologyTwo A (TopCat.of M)}
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L) A χ) (B : DiscClass L) :
    (transportLift φ hφ' β).evaluate (classMap φ hφ B) = β.evaluate B := by
  exact (β.evaluate_pullback (pairMap φ.symm hφ') (classMap φ hφ B)).trans
    (congrArg β.evaluate (classMap_symm φ hφ hφ' B))

/-- The full Maslov-two evaluation fibres correspond when the index functions correspond.
The compatibility premise refers to every actual relative class. -/
def maslovTwoFiberEquiv (φ : M ≃ₘ⟮I, I⟯ M)
    (hφ : MapsTo φ L L') (hφ' : MapsTo φ.symm L' L)
    (J : SmoothAlmostComplexStructure I M) (μ : DiscClass L → ℤ)
    (μ' : DiscClass L' → ℤ) (hμ : ∀ B, μ' (classMap φ hφ B) = μ B)
    (p : L) (q : L') (hq : q.val = φ p.val) :
    MaslovTwoEvaluationFiber (SmoothAlmostComplexStructure.pullback φ J) μ p ≃
      MaslovTwoEvaluationFiber J μ' q := by
  let e : {B : DiscClass L // μ B = 2} ≃ {B : DiscClass L' // μ' B = 2} :=
    (classEquiv φ hφ hφ').toEquiv.subtypeEquiv (fun B ↦ by
      change μ B = 2 ↔ μ' (classMap φ hφ B) = 2
      rw [hμ])
  exact Equiv.sigmaCongr e fun B ↦ evaluationFiberEquiv φ hφ hφ' J rfl p q hq

/-- The weighted potential is unchanged when the support, relative index and lift are
transported together. Finiteness is exactly the finiteness required by `discPotential`. -/
theorem discPotential_transport (φ : M ≃ₘ⟮I, I⟯ M)
    (hφ : MapsTo φ L L') (hφ' : MapsTo φ.symm L' L)
    (J : SmoothAlmostComplexStructure I M) {k : Type} [Field k]
    {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of M)}
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L)
      (ModuleCat.of ℤ (Additive kˣ)) χ)
    (μ : DiscClass L → ℤ) (μ' : DiscClass L' → ℤ)
    (hμ : ∀ B, μ' (classMap φ hφ B) = μ B)
    (p : L) (q : L') (hq : q.val = φ p.val)
    [Finite (MaslovTwoEvaluationFiber (SmoothAlmostComplexStructure.pullback φ J) μ p)]
    [Finite (MaslovTwoEvaluationFiber J μ' q)] :
    discPotential (SmoothAlmostComplexStructure.pullback φ J) β μ p =
      discPotential J (transportLift φ hφ' β) μ' q := by
  let e := maslovTwoFiberEquiv φ hφ hφ' J μ μ' hμ p q hq
  let := Fintype.ofFinite (MaslovTwoEvaluationFiber
    (SmoothAlmostComplexStructure.pullback φ J) μ p)
  let := Fintype.ofFinite (MaslovTwoEvaluationFiber J μ' q)
  apply Fintype.sum_equiv e
  intro u
  congr 2
  exact (evaluate_transportLift φ hφ hφ' β u.1.val).symm

end JainFirst.Floer.TiltedTorus
