module

public import JainFirst.Floer.TriangleDiscCounts
public import JainFirst.TriangleFactorSymmetryNaturality
public import JainFirst.TriangleFactorSymmetryClasses
import all JainFirst.Floer.TriangleDiscCounts

/-!
# Factor symmetry of the triangle Lagrangian and equal evaluation degrees

The cyclic factor permutation `σ (x, y, z) = (z, x, y)` of the three round spheres is a
diffeomorphism preserving the triangle Lagrangian and the product area form. Hence it pulls
compatible almost complex structures back to compatible ones. Its induced map of pairs is
`trinePairRotate`, so it sends the diagonal class `Bᵢ` to `Bᵢ₊₁`.

Composition with `σ` identifies the evaluation fibre of `(σ^* J, Bᵢ)` over `σ⁻¹ p` with the
evaluation fibre of `(J, Bᵢ₊₁)` over `p`. If the mod-two evaluation count over a regular point
does not depend on the regular data, and regular data are stable under `σ`, then the three
diagonal counts coincide. This discharges `TriangleEvaluationDegreesEqual`, and the scalar disc
potential vanishes.

Only mod-two counts are used. They need no orientation of the moduli. The permutation is
holomorphic for the product structure in any case, so it also preserves the complex
orientations used in the relative classes.
-/

@[expose] public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

/-- The cyclic factor permutation `(x, y, z) ↦ (z, x, y)` of the three round spheres. -/
def triangleRotate : TrineProduct ≃ₘ⟮triangleModel, triangleModel⟯ TrineProduct where
  toFun p := (p.2.2, p.1, p.2.1)
  invFun p := (p.2.1, p.2.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_snd.snd.prodMk (contMDiff_fst.prodMk contMDiff_snd.fst)
  contMDiff_invFun := contMDiff_snd.fst.prodMk (contMDiff_snd.snd.prodMk contMDiff_fst)

@[simp]
theorem triangleRotate_apply (p : TrineProduct) : triangleRotate p = (p.2.2, p.1, p.2.1) := rfl

@[simp]
theorem triangleRotate_symm_apply (p : TrineProduct) :
    triangleRotate.symm p = (p.2.1, p.2.2, p.1) := rfl

private theorem mem_triangle_iff (p : TrineProduct) :
    p ∈ triangle ↔ (p.1 : Vec3) + ((p.2.1 : Vec3) + (p.2.2 : Vec3)) = 0 :=
  (trineMomentCoordinates_eq_zero_iff p).trans (trineMoment_eq_zero_iff p)

/-- The cyclic permutation preserves the triangle Lagrangian. -/
theorem mapsTo_triangleRotate : MapsTo triangleRotate triangle triangle := by
  intro p hp
  rw [mem_triangle_iff] at hp ⊢
  simp only [triangleRotate_apply]
  rw [← hp]
  abel

/-- The inverse cyclic permutation preserves the triangle Lagrangian. -/
theorem mapsTo_triangleRotate_symm : MapsTo triangleRotate.symm triangle triangle := by
  intro p hp
  rw [mem_triangle_iff] at hp ⊢
  simp only [triangleRotate_symm_apply]
  rw [← hp]
  abel

/-- The cyclic permutation maps the triangle onto itself. -/
theorem triangleRotate_mem_triangle_iff (p : TrineProduct) :
    triangleRotate p ∈ triangle ↔ p ∈ triangle :=
  ⟨fun h ↦ by simpa using mapsTo_triangleRotate_symm h, fun h ↦ mapsTo_triangleRotate h⟩

/-- The map of pairs induced by the diffeomorphism is the existing `trinePairRotate`. -/
theorem diffeoPairMap_triangleRotate :
    diffeoPairMap triangleRotate mapsTo_triangleRotate = trinePairRotate :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ by
    rw [diffeoPairMap, TopPair.ofSubsetMap_fst_apply]
    rfl)

/-- The class pushforward of the diffeomorphism is the cyclic class permutation. -/
theorem diffeoClassMap_triangleRotate (B : DiscClass triangle) :
    diffeoClassMap triangleRotate mapsTo_triangleRotate B = trineRotateClass B := by
  rw [diffeoClassMap, diffeoPairMap_triangleRotate]
  rfl

/-- The cyclic permutation sends the disc class `Bᵢ` to `Bᵢ₊₁`. -/
theorem diffeoClassMap_triangleRotate_diagonalBasis (i : Fin 3) :
    diffeoClassMap triangleRotate mapsTo_triangleRotate (trineDiagonalBasis i) =
      trineDiagonalBasis (i + 1) := by
  exact (diffeoClassMap_triangleRotate _).trans (trineRotateClass_diagonalBasis i)

/-- The cyclic permutation preserves the Maslov index of every disc class. -/
theorem trineRelativeMaslov_diffeoClassMap_triangleRotate (B : DiscClass triangle) :
    trineRelativeMaslov (diffeoClassMap triangleRotate mapsTo_triangleRotate B) =
      trineRelativeMaslov B := by
  rw [diffeoClassMap_triangleRotate]
  exact trineRelativeMaslov_trineRotateClass B

/-! ### The product area form -/

private theorem mfderiv_triangleRotate_apply (p : TrineProduct)
    (v : TangentSpace triangleModel p) :
    mfderiv triangleModel triangleModel triangleRotate p v = (v.2.2, v.1, v.2.1) := by
  let J := (𝓡 2).prod (𝓡 2)
  have hs : MDifferentiableAt triangleModel J Prod.snd p := mdifferentiableAt_snd
  have h₁ : MDifferentiableAt triangleModel (𝓡 2) Prod.fst p := mdifferentiableAt_fst
  have h₂ : MDifferentiableAt triangleModel (𝓡 2) (Prod.fst ∘ Prod.snd) p :=
    mdifferentiableAt_fst.comp p hs
  have h₃ : MDifferentiableAt triangleModel (𝓡 2) (Prod.snd ∘ Prod.snd) p :=
    mdifferentiableAt_snd.comp p hs
  change mfderiv triangleModel triangleModel
    (fun q ↦ ((Prod.snd ∘ Prod.snd) q, Prod.fst q, (Prod.fst ∘ Prod.snd) q)) p v = _
  rw [mfderiv_prodMk h₃ (h₁.prodMk h₂), mfderiv_prodMk h₁ h₂,
    mfderiv_comp p mdifferentiableAt_fst hs, mfderiv_comp p mdifferentiableAt_snd hs]
  simp only [mfderiv_fst, mfderiv_snd]
  rfl

private theorem eval₂_trineProductForm (p : TrineProduct) (v w : TangentSpace triangleModel p) :
    SmoothBundleForm.eval₂ trineProductForm p v w =
      SmoothBundleForm.eval₂ sphereAreaForm p.1 v.1 w.1 +
        (SmoothBundleForm.eval₂ sphereAreaForm p.2.1 v.2.1 w.2.1 +
          SmoothBundleForm.eval₂ sphereAreaForm p.2.2 v.2.2 w.2.2) := by
  simp only [trineProductForm, SmoothTwoForm.eval₂_prod, Manifold.tangentSpaceProdEquiv_apply]

/-- The cyclic permutation is a symplectomorphism of the product area form. -/
theorem mpullback_triangleRotate_trineProductForm :
    SmoothForm.mpullback triangleRotate triangleRotate.contMDiff trineProductForm =
      trineProductForm := by
  apply SmoothBundleForm.ext_eval₂
  intro p v w
  rw [SmoothForm.eval₂_mpullback, mfderiv_triangleRotate_apply, mfderiv_triangleRotate_apply]
  refine (eval₂_trineProductForm (triangleRotate p) (v.2.2, v.1, v.2.1) (w.2.2, w.1, w.2.1)).trans
    ((?_ : _ = _).trans (eval₂_trineProductForm p v w).symm)
  dsimp only [triangleRotate_apply]
  ac_rfl

/-- Pulling back along the cyclic permutation preserves compatibility with the area form. -/
theorem Compatible.pullback_triangleRotate
    {J : SmoothAlmostComplexStructure triangleModel TrineProduct}
    (hJ : trineProductForm.Compatible J) :
    trineProductForm.Compatible (SmoothAlmostComplexStructure.pullback triangleRotate J) := by
  have h := hJ.pullback triangleRotate
  rwa [mpullback_triangleRotate_trineProductForm] at h

/-! ### Naturality of the triangle evaluation counts -/

/-- The point `σ⁻¹ p` of the triangle. -/
def triangleRotateInvPoint (p : triangle) : triangle :=
  ⟨triangleRotate.symm p.val, mapsTo_triangleRotate_symm p.property⟩

/-- Composition with the cyclic permutation identifies the evaluation fibre of `(σ^* J, Bᵢ)`
over `σ⁻¹ p` with the evaluation fibre of `(J, Bᵢ₊₁)` over `p`. -/
theorem card_triangleEvaluationFiber_rotate
    (J : SmoothAlmostComplexStructure triangleModel TrineProduct) (p : triangle) (i : Fin 3) :
    Nat.card (DiscEvaluationFiber (L := triangle)
        (SmoothAlmostComplexStructure.pullback triangleRotate J) (trineDiagonalBasis i)
        (triangleRotateInvPoint p)) =
      Nat.card (DiscEvaluationFiber (L := triangle) J (trineDiagonalBasis (i + 1)) p) :=
  card_discEvaluationFiber_pullback triangleRotate mapsTo_triangleRotate
    mapsTo_triangleRotate_symm J (diffeoClassMap_triangleRotate_diagonalBasis i) _ p
    (triangleRotate.apply_symm_apply p.val).symm

/-! ### Equal evaluation degrees from symmetry -/

/-- The remaining analytic input. The mod-two count of discs in a diagonal class through a
point is the same for any two admissible pairs `(J, p)`. For regular data this is the
cobordism invariance of the mod-two degree of the one-marked evaluation map. -/
def TriangleEvaluationDegreeInvariance
    (Adm : SmoothAlmostComplexStructure triangleModel TrineProduct → triangle → Prop) : Prop :=
  ∀ (i : Fin 3) (J J' : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (p p' : triangle), Adm J p → Adm J' p' →
      (Nat.card (DiscEvaluationFiber (L := triangle) J (trineDiagonalBasis i) p) : ZMod 2) =
        Nat.card (DiscEvaluationFiber (L := triangle) J' (trineDiagonalBasis i) p')

/-- Admissible data are stable under the cyclic factor permutation. For regular compatible
structures, compatibility is `Compatible.pullback_triangleRotate`; regularity is natural. -/
def TriangleAdmissibleRotationStable
    (Adm : SmoothAlmostComplexStructure triangleModel TrineProduct → triangle → Prop) : Prop :=
  ∀ J p, Adm J p →
    Adm (SmoothAlmostComplexStructure.pullback triangleRotate J) (triangleRotateInvPoint p)

/-- Abstract orbit lemma. If `n` is natural for a group action on data and labels, constant on
admissible data, admissibility is invariant, and the action on labels is transitive, then `n`
does not depend on the label. In the triangle, labels are the diagonal classes and data are
pairs `(J, p)`. -/
theorem eq_of_natural_of_invariant {G ι D R : Type*} [Group G] [MulAction G ι] [MulAction G D]
    (Adm : D → Prop) (hAdm : ∀ (g : G) d, Adm d → Adm (g • d)) (n : D → ι → R)
    (hnat : ∀ (g : G) d i, n (g • d) (g • i) = n d i)
    (hinv : ∀ d d' i, Adm d → Adm d' → n d i = n d' i)
    (htrans : ∀ i j : ι, ∃ g : G, g • i = j) (d : D) (hd : Adm d) (i j : ι) :
    n d i = n d j := by
  obtain ⟨g, rfl⟩ := htrans j i
  have h := hnat g (g⁻¹ • d) j
  rw [smul_inv_smul] at h
  rw [h]
  exact hinv _ _ j (hAdm _ _ hd) hd

variable (J : SmoothAlmostComplexStructure triangleModel TrineProduct) (p : triangle)

private theorem triangleEvaluationCount_eq_card [Finite (MaslovTwoEvaluationFiber (L := triangle)
    J (fun B ↦ trineRelativeMaslov B) p)] (i : Fin 3) :
    triangleEvaluationCount J p i =
      (Nat.card (DiscEvaluationFiber (L := triangle) J (trineDiagonalBasis i) p) : ZMod 2) :=
  rfl

/-- Symmetry discharges `TriangleEvaluationDegreesEqual`: the three diagonal counts coincide
for admissible data, given invariance of the count and rotation stability of admissibility. -/
theorem triangleEvaluationDegreesEqual_of_symmetry
    [Finite (MaslovTwoEvaluationFiber (L := triangle) J (fun B ↦ trineRelativeMaslov B) p)]
    {Adm : SmoothAlmostComplexStructure triangleModel TrineProduct → triangle → Prop}
    (hinv : TriangleEvaluationDegreeInvariance Adm) (hstable : TriangleAdmissibleRotationStable Adm)
    (hJp : Adm J p) : TriangleEvaluationDegreesEqual J p := by
  have hstep (i : Fin 3) : triangleEvaluationCount J p (i + 1) = triangleEvaluationCount J p i := by
    rw [triangleEvaluationCount_eq_card, triangleEvaluationCount_eq_card,
      ← card_triangleEvaluationFiber_rotate]
    exact hinv i _ _ _ _ (hstable J p hJp) hJp
  intro i
  fin_cases i
  · rfl
  · exact hstep 0
  · exact (hstep 1).trans (hstep 0)

/-- The scalar disc potential of the triangle vanishes, with the equal-degree premise replaced
by invariance of the mod-two evaluation count and rotation stability of admissible data. -/
theorem triangle_discPotential_eq_zero_of_symmetry {k : Type} [Field k] [CharP k 2]
    [IsAlgClosed k] {q : Fin 3 → kˣ}
    [Finite (MaslovTwoEvaluationFiber (L := triangle) J (fun B ↦ trineRelativeMaslov B) p)]
    (lift : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q))
    (hq : ∑ i, ((q i : k)⁻¹) = 0)
    (hsupport : ∀ u : HolomorphicDisc triangleModel triangle J,
      trineRelativeMaslov u.val.relClass = 2 →
        ∃ i : Fin 3, u.val.relClass = trineDiagonalBasis i)
    {Adm : SmoothAlmostComplexStructure triangleModel TrineProduct → triangle → Prop}
    (hinv : TriangleEvaluationDegreeInvariance Adm) (hstable : TriangleAdmissibleRotationStable Adm)
    (hJp : Adm J p) :
    discPotential (L := triangle) J lift (fun B ↦ trineRelativeMaslov B) p = 0 :=
  triangle_discPotential_eq_zero J p lift hq hsupport
    (triangleEvaluationDegreesEqual_of_symmetry J p hinv hstable hJp)

end JainFirst.Floer
