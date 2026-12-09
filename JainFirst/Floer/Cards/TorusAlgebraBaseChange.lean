module

public import JainFirst.Floer.CliffordTorus
public import JainFirst.Floer.LocalizedCounts
import all JainFirst.CurvedAInfinity
import all JainFirst.FloerCountData
import all JainFirst.Floer.LocalizedCounts

/-!
# Coefficient extension of the torus self-complex

The geometric torus self-complex of §3.2 is the free complex on the chord generators with
differential given by the weighted `m₁` counts. When the weights over a coefficient algebra
`B` are the images of the weights over `A`, termwise extension of scalars of the `A`-complex
is isomorphic to the `B`-complex. Over the Laurent ring and its critical completion this is
the comparison `CompletedTorusBaseChange` for the self-complex built from the same counts.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct ContDiff Manifold

namespace JainFirst.Floer

section Supported

variable {A B γ : Type} [CommRing A] [CommRing B] [Algebra A B] (s : Set γ)

open Classical in
/-- Extension of scalars of the free module supported on a set of generators. -/
def supportedBaseChange :
    B ⊗[A] Finsupp.supported A A s ≃ₗ[B] Finsupp.supported B B s :=
  (Finsupp.supportedEquivFinsupp (M := A) (R := A) s).baseChange A B _ _ ≪≫ₗ
    TensorProduct.finsuppScalarRight A B B s ≪≫ₗ
    (Finsupp.supportedEquivFinsupp (M := B) (R := B) s).symm

/-- The extension of scalars of a supported vector is its coefficientwise image. -/
theorem supportedBaseChange_tmul (b : B) (m : Finsupp.supported A A s) :
    (supportedBaseChange s (b ⊗ₜ[A] m) : γ →₀ B) =
      b • Finsupp.mapRange (algebraMap A B) (map_zero _) (m : γ →₀ A) := by
  classical
  ext g
  by_cases hg : g ∈ s
  · simp [supportedBaseChange, Finsupp.supportedEquivFinsupp_symm_apply_coe,
      Finsupp.extendDomain_apply, hg, Algebra.smul_def, mul_comm]
  · have hm : (m : γ →₀ A) g = 0 := by
      by_contra h
      exact hg (m.2 (Finsupp.mem_support_iff.mpr h))
    simp [supportedBaseChange, Finsupp.supportedEquivFinsupp_symm_apply_coe,
      Finsupp.extendDomain_apply, hg, hm]

end Supported

namespace FloerCountData

variable {O : Type} {G : O → O → Type} [∀ X Y, Fintype (G X Y)]
  {A B : Type} [CommRing A] [CommRing B]

/-- The operations commute with coefficientwise application of a ring homomorphism. -/
theorem mapRange_operations (c : FloerCountData A O G) (f : A →+* B)
    (degree : ∀ X Y, G X Y → ZMod 2) {n : ℕ} (X : Fin (n + 1) → O)
    (a : ∀ i : Fin n, G (X i.castSucc) (X i.succ) →₀ A) :
    Finsupp.mapRange f (map_zero f) (c.operations degree n X a) =
      (c.map f).operations degree n X (fun i ↦ Finsupp.mapRange f (map_zero f) (a i)) := by
  rw [JainFirst.FloerCountData.operations_apply, JainFirst.FloerCountData.operations_apply]
  ext z
  simp [Finset.sum_apply', map_sum, map_prod,
    JainFirst.FloerCountData.map]

end FloerCountData

namespace FloerGeometry

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  [∀ X Y, Fintype (D.Generators X Y)]
  [∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))), Finite (D.Rigid X x z)]
  {A B : Type} [CommRing A] [CharP A 2] [CommRing B] [CharP B 2] [Algebra A B]
  {χA : CohomologyTwo (ModuleCat.of ℤ (Additive Aˣ)) (TopCat.of M)}
  {χB : CohomologyTwo (ModuleCat.of ℤ (Additive Bˣ)) (TopCat.of M)}

/-- The coefficient specialization used by `ringWeightedCategory`. -/
def ringCountWeight {R : Type} [CommRing R] [CharP R 2]
    {χ : CohomologyTwo (ModuleCat.of ℤ (Additive Rˣ)) (TopCat.of M)}
    (lift : ∀ j, BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) (L j))
      (ModuleCat.of ℤ (Additive Rˣ)) χ) :
    AddMonoidAlgebra (ZMod 2) (PolygonClass (TopCat.of M) L) →+* R :=
  let weight : PolygonClass (TopCat.of M) L →+ Additive Rˣ :=
    (PolygonClass.evaluate (X := TopCat.of M) L lift).toAddMonoidHom
  AddMonoidAlgebra.liftNCRingHom (ZMod.castHom (dvd_refl 2) R)
    ((Units.coeHom R).comp weight.toMultiplicativeLeft) (fun _ _ ↦ Commute.all _ _)

/-- Compatible relative evaluations give compatible coefficient specializations. -/
theorem ringCountWeight_comp
    (liftA : ∀ j, BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) (L j))
      (ModuleCat.of ℤ (Additive Aˣ)) χA)
    (liftB : ∀ j, BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) (L j))
      (ModuleCat.of ℤ (Additive Bˣ)) χB)
    (hcompat : ∀ P : PolygonClass (TopCat.of M) L,
      algebraMap A B ((Additive.toMul
          ((PolygonClass.evaluate (X := TopCat.of M) L liftA P : Additive Aˣ)) : Aˣ) : A) =
        ((Additive.toMul
          ((PolygonClass.evaluate (X := TopCat.of M) L liftB P : Additive Bˣ)) : Bˣ) : B)) :
    ringCountWeight liftB = (algebraMap A B).comp (ringCountWeight liftA) := by
  refine AddMonoidAlgebra.ringHom_ext (fun a ↦ ?_) (fun P ↦ ?_)
  · rw [RingHom.comp_apply]
    simp only [ringCountWeight, AddMonoidAlgebra.liftNCRingHom_single, map_mul]
    rw [← RingHom.comp_apply (algebraMap A B) (ZMod.castHom (dvd_refl 2) A), RingHom.ext_zmod
      ((algebraMap A B).comp (ZMod.castHom (dvd_refl 2) A)) (ZMod.castHom (dvd_refl 2) B)]
    simp
  · rw [RingHom.comp_apply]
    simp only [ringCountWeight, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
    exact (hcompat P).symm

variable (liftA : ∀ j, BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) (L j))
      (ModuleCat.of ℤ (Additive Aˣ)) χA)
    (liftB : ∀ j, BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) (L j))
      (ModuleCat.of ℤ (Additive Bˣ)) χB)
    (hdegree : D.CountParity) (hboundary : D.CountBoundary)

/-- The weighted `m₁` counts commute with coefficientwise extension of the weights. -/
theorem mapRange_ringWeighted_differential
    (hcompat : ringCountWeight liftB = (algebraMap A B).comp (ringCountWeight liftA))
    (X Y : O) (a : D.Generators X Y →₀ A) :
    Finsupp.mapRange (algebraMap A B) (map_zero _)
        ((D.ringWeightedCategory liftA hdegree hboundary).m.differential X Y a) =
      (D.ringWeightedCategory liftB hdegree hboundary).m.differential X Y
        (Finsupp.mapRange (algebraMap A B) (map_zero _) a) := by
  change Finsupp.mapRange _ _ ((D.counts.map (ringCountWeight liftA)).operations D.degree 1
      ![X, Y] (Fin.snoc (α := fun i : Fin 1 ↦
        D.Generators (![X, Y] i.castSucc) (![X, Y] i.succ) →₀ A) (fun i ↦ i.elim0) a)) =
    (D.counts.map (ringCountWeight liftB)).operations D.degree 1 ![X, Y]
      (Fin.snoc (α := fun i : Fin 1 ↦
        D.Generators (![X, Y] i.castSucc) (![X, Y] i.succ) →₀ B) (fun i ↦ i.elim0)
        (Finsupp.mapRange (algebraMap A B) (map_zero _) a))
  rw [FloerCountData.mapRange_operations, hcompat]
  exact congrArg _ (funext fun i ↦ by fin_cases i; rfl)

/-- Termwise extension of scalars of the torus self-complex over `A` is the torus
self-complex over `B` built from the same geometric counts with the extended weights.
The curvature and unit data on the two sides are arbitrary. -/
def cliffordSelfComplexBaseChangeIso
    (hcompat : ringCountWeight liftB = (algebraMap A B).comp (ringCountWeight liftA))
    (torus : O)
    (potA : A) (unitA : (FloerCountData.cochainQuiver (R := A) D.degree).hom torus torus)
    (hTA : D.CliffordCurvature liftA hdegree hboundary torus potA unitA)
    (hLA : D.CliffordLeftUnit liftA hdegree hboundary torus torus unitA)
    (hRA : D.CliffordRightUnit liftA hdegree hboundary torus unitA)
    (potB : B) (unitB : (FloerCountData.cochainQuiver (R := B) D.degree).hom torus torus)
    (hTB : D.CliffordCurvature liftB hdegree hboundary torus potB unitB)
    (hLB : D.CliffordLeftUnit liftB hdegree hboundary torus torus unitB)
    (hRB : D.CliffordRightUnit liftB hdegree hboundary torus unitB) :
    (JainFirst.periodicBaseChange A B).obj
        (D.cliffordSelfComplex liftA hdegree hboundary torus potA unitA hTA hLA hRA) ≅
      D.cliffordSelfComplex liftB hdegree hboundary torus potB unitB hTB hLB hRB :=
  let CA := D.cliffordSelfComplex liftA hdegree hboundary torus potA unitA hTA hLA hRA
  let CB := D.cliffordSelfComplex liftB hdegree hboundary torus potB unitB hTB hLB hRB
  let eM (p : ZMod 2) : ModuleCat.of B (B ⊗[A] CA.X p) ≅ CB.X p :=
    (supportedBaseChange (A := A) (B := B)
      {g : D.Generators torus torus | D.degree torus torus g = p}).toModuleIso
  HomologicalComplex.Hom.isoOfComponents
    (fun p ↦ ModuleCat.extendScalarsAlgebraMapIso (CA.X p) ≪≫ eM p)
    (by
      rintro i _ rfl
      have hF : (ModuleCat.extendScalars (algebraMap A B)).map (CA.d i (i + 1)) =
          (ModuleCat.extendScalarsAlgebraMapIso (CA.X i)).hom ≫
            ModuleCat.ofHom ((CA.d i (i + 1)).hom.baseChange B) ≫
              (ModuleCat.extendScalarsAlgebraMapIso (CA.X (i + 1))).inv := by
        rw [ModuleCat.extendScalarsAlgebraMapIso_inv_naturality, Iso.hom_inv_id_assoc]
      change _ = (ModuleCat.extendScalars (algebraMap A B)).map (CA.d i (i + 1)) ≫ _
      rw [hF, Iso.trans_hom, Iso.trans_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, cancel_epi]
      refine ModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_)
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul b m =>
        have h₁ := supportedBaseChange_tmul (A := A) (B := B)
          {g : D.Generators torus torus | D.degree torus torus g = i} b m
        have h₂ := supportedBaseChange_tmul (A := A) (B := B)
          {g : D.Generators torus torus | D.degree torus torus g = i + 1} b
          ((CA.d i (i + 1)).hom m)
        have hA : CA.d i (i + 1) = ModuleCat.ofHom
            (((D.ringWeightedCategory liftA hdegree hboundary).m.differential torus torus).restrict
              (p := ((FloerCountData.cochainQuiver (R := A) D.degree).grading torus torus).piece i)
              (q := ((FloerCountData.cochainQuiver (R := A) D.degree).grading torus torus).piece
                (i + 1))
              fun _ hx ↦ (D.ringWeightedCategory liftA hdegree hboundary).differential_mem_grade
                torus torus hx) :=
          by simp only [CA, cliffordSelfComplex, CochainComplex.of_d]
        have hB : (D.cliffordSelfComplex liftB hdegree hboundary torus potB unitB hTB hLB hRB).d
            i (i + 1) = ModuleCat.ofHom
            (((D.ringWeightedCategory liftB hdegree hboundary).m.differential torus torus).restrict
              (p := ((FloerCountData.cochainQuiver (R := B) D.degree).grading torus torus).piece i)
              (q := ((FloerCountData.cochainQuiver (R := B) D.degree).grading torus torus).piece
                (i + 1))
              fun _ hx ↦ (D.ringWeightedCategory liftB hdegree hboundary).differential_mem_grade
                torus torus hx) :=
          by simp only [cliffordSelfComplex, CochainComplex.of_d]
        rw [hA] at h₂
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hA, hB, ModuleCat.hom_ofHom,
          LinearMap.baseChange_tmul]
        apply Subtype.ext
        refine ((congrArg ((D.ringWeightedCategory liftB hdegree hboundary).m.differential
          torus torus) h₁).trans ?_).trans h₂.symm
        refine (LinearMap.map_smul
          ((D.ringWeightedCategory liftB hdegree hboundary).m.differential torus torus)
          b _).trans ?_
        rw [← mapRange_ringWeighted_differential D liftA liftB hdegree hboundary hcompat]
        rfl)

end FloerGeometry

section Laurent

open JainFirst.EquatorJacobian

variable {k ι : Type} [Field k] [CharP k 2]

/-- The Laurent coefficient ring has characteristic two. -/
instance laurent_charP_two : CharP (Laurent ι k) 2 :=
  have : Nontrivial (Laurent ι k) :=
    (evaluation (K := k) (ι := ι) fun _ ↦ 1).toRingHom.domain_nontrivial
  charP_of_injective_algebraMap (algebraMap k (Laurent ι k)).injective 2

/-- The critical completion of the Laurent ring has characteristic two. -/
instance completion_charP_two [Finite ι] (roots : ι → kˣ) : CharP (Completion roots) 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by
    rw [← map_ofNat (algebraMap (Laurent ι k) (Completion roots)) 2, CharTwo.two_eq_zero,
      map_zero])

namespace FloerGeometry

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  [∀ X Y, Fintype (D.Generators X Y)]
  [∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))), Finite (D.Rigid X x z)]
  [Finite ι] (roots : ι → kˣ)
  {χS : CohomologyTwo (ModuleCat.of ℤ (Additive (Laurent ι k)ˣ)) (TopCat.of M)}
  {χR : CohomologyTwo (ModuleCat.of ℤ (Additive (Completion roots)ˣ)) (TopCat.of M)}

/-- `CompletedTorusBaseChange` for the torus self-complexes of §3.2 built from one set of
geometric counts. The completed complex uses relative evaluations whose values are the images
of the Laurent ones; the curvature and unit data on both sides are arbitrary. -/
theorem completedTorusBaseChange_cliffordSelfComplex
    (liftS : ∀ j, BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) (L j))
      (ModuleCat.of ℤ (Additive (Laurent ι k)ˣ)) χS)
    (liftR : ∀ j, BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) (L j))
      (ModuleCat.of ℤ (Additive (Completion roots)ˣ)) χR)
    (hcompat : ∀ P : PolygonClass (TopCat.of M) L,
      algebraMap (Laurent ι k) (Completion roots) ((Additive.toMul
          ((PolygonClass.evaluate (X := TopCat.of M) L liftS P :
            Additive (Laurent ι k)ˣ)) : (Laurent ι k)ˣ) : Laurent ι k) =
        ((Additive.toMul ((PolygonClass.evaluate (X := TopCat.of M) L liftR P :
          Additive (Completion roots)ˣ)) : (Completion roots)ˣ) : Completion roots))
    (hdegree : D.CountParity) (hboundary : D.CountBoundary) (torus : O)
    (potS : Laurent ι k)
    (unitS : (FloerCountData.cochainQuiver (R := Laurent ι k) D.degree).hom torus torus)
    (hTS : D.CliffordCurvature liftS hdegree hboundary torus potS unitS)
    (hLS : D.CliffordLeftUnit liftS hdegree hboundary torus torus unitS)
    (hRS : D.CliffordRightUnit liftS hdegree hboundary torus unitS)
    (potR : Completion roots)
    (unitR : (FloerCountData.cochainQuiver (R := Completion roots) D.degree).hom torus torus)
    (hTR : D.CliffordCurvature liftR hdegree hboundary torus potR unitR)
    (hLR : D.CliffordLeftUnit liftR hdegree hboundary torus torus unitR)
    (hRR : D.CliffordRightUnit liftR hdegree hboundary torus unitR) :
    CompletedTorusBaseChange roots
      (D.cliffordSelfComplex liftS hdegree hboundary torus potS unitS hTS hLS hRS)
      (D.cliffordSelfComplex liftR hdegree hboundary torus potR unitR hTR hLR hRR) :=
  ⟨D.cliffordSelfComplexBaseChangeIso liftS liftR hdegree hboundary
    (ringCountWeight_comp liftS liftR hcompat) torus potS unitS hTS hLS hRS
    potR unitR hTR hLR hRR⟩

end FloerGeometry

end Laurent

end JainFirst.Floer
