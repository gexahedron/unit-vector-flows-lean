module

public import JainFirst.PaperFaithful.Pearl2.CliffordProductMarked
public import JainFirst.PaperFaithful.Pearl2.CliffordIncidence
public import JainFirst.Floer.V4.Cards.PotentialTorusModuli
public import JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.PaperFaithful.Pearl2.CliffordProductMarked
import all JainFirst.Floer.V4.Cards.PotentialTorusModuli
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.EquatorRelativeArea
import all JainFirst.EquatorTorusDisc
import all JainFirst.EquatorDisc
import all JainFirst.Floer.Disc
import all TauCeti.Topology.Category.TopPair

/-!
# Full actual smooth round hemisphere moduli in every finite product

The coordinate proofs from the integrated `PotentialTorusSupport/Moduli` are
specialized there to graph dart products. Here their actual maps are transported
for an arbitrary finite index type, including the local three-sphere block.
The native carrier is the existing smooth `HolomorphicDisc`, with its full
integral relative class and both marked evaluations. No selected representative
subfamily is substituted for that carrier.

The circle coordinates are the inverse of the already proved actual
`torusBraneParam` embedding. No new native atlas or analytic carrier is introduced.
The resulting full quotient and incidence equivalences are geometric statements;
identifying native pearl configuration fibres with these quotients stays separate.
-/

public noncomputable section

open CategoryTheory Function Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.RoundLocal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {D : Type} [Fintype D] {n : ℕ} (f : Fin n ≃ D)

/-- CE04/AD08, construction-existence. The inverse of the existing actual smooth
circle-product embedding, onto its proved exact Clifford support. -/
def roundTorusCoordinates : cliffordTorus D ≃ₜ (D → Circle) :=
  ((isEmbedding_torusBraneParam (D := D)).toHomeomorph.trans
    (Homeomorph.setCongr (range_torusBraneParam (D := D)))).symm

/-- AD08, adaptation. The coordinate inverse is the actual integrated brane map. -/
theorem roundTorusCoordinates_symm_val (p : D → Circle) :
    (roundTorusCoordinates.symm p).val = torusBraneParam p := by
  change ((isEmbedding_torusBraneParam (D := D)).toHomeomorph p).val = _
  exact Topology.IsEmbedding.toHomeomorph_apply_coe _ _

/-- AD08, adaptation. Coordinates retain the exact ambient circle parametrization. -/
theorem roundTorusCoordinates_val (p : cliffordTorus D) (i : D) :
    p.val i = OnePoint.homeomorphSphere (((roundTorusCoordinates p i : Circle) : ℂ) :
      OnePoint ℂ) := by
  have h := roundTorusCoordinates_symm_val (roundTorusCoordinates p)
  rw [roundTorusCoordinates.symm_apply_apply] at h
  exact congrFun h i

/-- CE04/AD08, construction-existence. The actual support point of the integrated
native circle parameters; membership uses the existing exact range theorem. -/
def torusParamPoint (p : D → Circle) : cliffordTorus D :=
  ⟨torusBraneParam p, (range_torusBraneParam (D := D)).le ⟨p, rfl⟩⟩

/-- AD08, adaptation. The canonical coordinates recover the very same native parameters. -/
@[simp] theorem roundTorusCoordinates_param (p : D → Circle) :
    roundTorusCoordinates (torusParamPoint p) = p := by
  have h : roundTorusCoordinates.symm p = torusParamPoint p :=
    Subtype.ext (roundTorusCoordinates_symm_val p)
  rw [← h, roundTorusCoordinates.apply_symm_apply]

/-- AD08, adaptation. Actual round-to-complex coordinates on the whole relative pair. -/
def roundComplexPair :
    TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) (cliffordTorus D) ⟶
      equatorTorusPair n :=
  TopPair.ofSubsetMap (TopCat.ofHom
    ⟨fun p i ↦ OnePoint.homeomorphSphere.symm (p (f i)), by fun_prop⟩) fun p hp ↦
      mem_equatorTorus_iff.2 fun i ↦
        (CliffordClosedOpen.sphereEquator_iff_round_coordinate_zero _).mpr
          (by simpa using hp (f i))

/-- AD08, adaptation. The inverse map on the whole integral relative pair. -/
def roundPair : equatorTorusPair n ⟶
    TopPair.ofSubset (X := TopCat.of (D → UnitSphere)) (cliffordTorus D) :=
  TopPair.ofSubsetMap (TopCat.ofHom
    ⟨fun p i ↦ OnePoint.homeomorphSphere (p (f.symm i)), by fun_prop⟩) fun p hp i ↦
      (CliffordClosedOpen.sphereEquator_iff_round_coordinate_zero _).mp
        (mem_equatorTorus_iff.1 hp (f.symm i))

set_option linter.unusedSectionVars false in
private theorem complexRound : roundComplexPair f ≫ roundPair f = 𝟙 _ := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_id, TopCat.comp_app]
  change (fun i ↦ OnePoint.homeomorphSphere
    (OnePoint.homeomorphSphere.symm (p (f (f.symm i))))) = p
  funext i
  simp

set_option linter.unusedSectionVars false in
private theorem roundComplex : roundPair f ≫ roundComplexPair f = 𝟙 _ := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_id, TopCat.comp_app]
  change (fun i ↦ OnePoint.homeomorphSphere.symm
    (OnePoint.homeomorphSphere (p (f.symm (f i))))) = p
  funext i
  simp

/-- AD08, adaptation. Integral relative classes are retained in both directions,
not merely their Maslov images or character values. -/
theorem roundRelativeClass_roundtrip (B : DiscClass (cliffordTorus D)) :
    TopPair.singularHomologyMap (roundPair f) (ModuleCat.of ℤ ℤ) 2
      (TopPair.singularHomologyMap (roundComplexPair f) (ModuleCat.of ℤ ℤ) 2 B) = B := by
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp, complexRound,
    TopPair.singularHomologyMap_id, ConcreteCategory.id_apply]

/-- CE04/AD08, construction-existence. The full actual round integral hemisphere class. -/
def roundHemisphereClass (v : Fin n × Bool) : DiscClass (cliffordTorus D) :=
  TopPair.singularHomologyMap (roundPair f) (ModuleCat.of ℤ ℤ) 2 (hemisphereClass v)

/-- AD08, adaptation. The prescribed full round class has its exact complex coordinate. -/
theorem roundHemisphereClass_complex (v : Fin n × Bool) :
    TopPair.singularHomologyMap (roundComplexPair f) (ModuleCat.of ℤ ℤ) 2
      (roundHemisphereClass f v) = hemisphereClass v := by
  rw [roundHemisphereClass, ← ConcreteCategory.comp_apply,
    ← TopPair.singularHomologyMap_comp, roundComplex,
    TopPair.singularHomologyMap_id, ConcreteCategory.id_apply]

/-- AD08, adaptation. Every actual round J0 disc yields the actual classified complex disc. -/
def roundComplexDisc
    (u : HolomorphicDisc (sphereProductModel D) (cliffordTorus D)
      (potentialProductStructure D)) : EquatorTorusDisc n :=
  fun i ↦ potentialEquatorDisc u (f i)

private theorem roundComplexDisc_map_apply
    (u : HolomorphicDisc (sphereProductModel D) (cliffordTorus D)
      (potentialProductStructure D)) (z : ℂ) (i : Fin n) :
    (roundComplexDisc f u).map z i = OnePoint.homeomorphSphere.symm (u.val z (f i)) := by
  simp only [EquatorTorusDisc.map, roundComplexDisc, potentialEquatorDisc]
  exact potentialSphereCoordinates_apply (u.val z) (f i)

/-- AD08, adaptation. Complex coordinates retain the full actual relative class. -/
theorem roundComplexDisc_relClass
    (u : HolomorphicDisc (sphereProductModel D) (cliffordTorus D)
      (potentialProductStructure D)) :
    (roundComplexDisc f u).relClass =
      TopPair.singularHomologyMap (roundComplexPair f) (ModuleCat.of ℤ ℤ) 2 u.val.relClass := by
  have hp : (roundComplexDisc f u).pairMap = u.val.pairMap ≫ roundComplexPair f := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro z
    simp only [TopPair.Hom.fst_comp, TopCat.comp_app]
    change (fun i ↦ potentialSphereCoordinates D (u.val (diskComplexParameter z)) (f i)) = _
    funext i
    exact potentialSphereCoordinates_apply (u.val (diskComplexParameter z)) (f i)
  rw [EquatorTorusDisc.relClass, hp, TopPair.singularHomologyMap_comp]
  rfl

private theorem roundComplexDisc_boundaryValue
    (u : HolomorphicDisc (sphereProductModel D) (cliffordTorus D)
      (potentialProductStructure D)) (w : Circle) :
    (roundComplexDisc f u).boundaryValue w = fun i ↦
      roundTorusCoordinates (u.val.eval w) (f i) := by
  funext i
  apply Circle.ext
  apply OnePoint.coe_injective
  have h := congrFun ((roundComplexDisc f u).inclusion_boundaryValue w) i
  have h' := h.trans (roundComplexDisc_map_apply f u (w : ℂ) i)
  have hp := congrArg OnePoint.homeomorphSphere.symm
    (roundTorusCoordinates_val (u.val.eval w) (f i))
  simp only [Homeomorph.symm_apply_apply] at hp
  simpa only [equatorTorusInclusion, ContinuousMap.coe_mk] using h'.trans hp

private theorem reindexedStandard_smooth (v : Fin n × Bool) (p : Fin n → Circle) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, D → ℂ) ∞
      (fun z i ↦ EquatorTorusDisc.standardThrough v p (f.symm i) z) := by
  rw [← pi_self_model ℂ ℂ D]
  apply contMDiff_pi_iff.2
  intro i
  by_cases h : f.symm i = v.1
  · simp only [EquatorTorusDisc.standardThrough, ite_eq_left h, EquatorDisc.standard_apply]
    exact (hemisphereChart_symm_smooth v.2).comp (contMDiff_const.mul contMDiff_id)
  · simp only [EquatorTorusDisc.standardThrough, ite_eq_right h, EquatorDisc.const]
    exact contMDiff_const

/-- CE04/AD08, construction-existence. An actual smooth round representative of every
standard complex hemisphere, used to prove surjectivity of the full quotient map. -/
def roundStandardDisc (v : Fin n × Bool) (p : Fin n → Circle) :
    HolomorphicDisc (sphereProductModel D) (cliffordTorus D) (potentialProductStructure D) := by
  let U : ℂ → D → OnePoint ℂ :=
    fun z i ↦ EquatorTorusDisc.standardThrough v p (f.symm i) z
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, D → ℂ) ∞ U := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (reindexedStandard_smooth f v p).restrictScalars ℝ
  let u : Disc (sphereProductModel D) (cliffordTorus D) :=
    { toFun := (potentialSphereCoordinates D).symm ∘ U
      smooth := ((potentialSphereCoordinates D).symm.contMDiff.comp hs).contMDiffOn
      boundary := fun z hz i ↦ by
        exact (congrArg (fun x : UnitSphere ↦ (x : Vec3) 2)
          (potentialSphereCoordinates_symm_apply (U z) i)).trans
            ((CliffordClosedOpen.sphereEquator_iff_round_coordinate_zero _).mp
              ((EquatorTorusDisc.standardThrough v p (f.symm i)).boundary z hz)) }
  refine ⟨u, potentialDisc_isHolomorphic_of_coordinates u ?_⟩
  have hc : potentialSphereCoordinates D ∘ u = U := by
    funext z
    exact (potentialSphereCoordinates D).apply_symm_apply (U z)
  rw [hc]
  exact (reindexedStandard_smooth f v p).mdifferentiable (by simp) |>.mdifferentiableOn

/-- AD08, adaptation. The actual smooth representative has the prescribed integral class. -/
theorem roundStandardDisc_relClass (v : Fin n × Bool) (p : Fin n → Circle) :
    (roundStandardDisc f v p).val.relClass = roundHemisphereClass f v := by
  have hp : (roundStandardDisc f v p).val.pairMap =
      (EquatorTorusDisc.standardThrough v p).pairMap ≫ roundPair f := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro z
    rw [TopPair.Hom.fst_comp, TopCat.comp_app]
    change (fun i ↦ (potentialSphereCoordinates D).symm
      (fun j ↦ EquatorTorusDisc.standardThrough v p (f.symm j) (diskComplexParameter z)) i) = _
    funext i
    exact potentialSphereCoordinates_symm_apply
      (fun j ↦ EquatorTorusDisc.standardThrough v p (f.symm j) (diskComplexParameter z)) i
  rw [Disc.relClass, hp, TopPair.singularHomologyMap_comp]
  change TopPair.singularHomologyMap (roundPair f) (ModuleCat.of ℤ ℤ) 2
    (EquatorTorusDisc.standardThrough v p).relClass = _
  rw [EquatorTorusDisc.relClass_standardThrough]
  rfl

/-- CE04, construction-existence; AD08, adaptation. All actual smooth round
two-marked discs in the prescribed integral hemisphere class. -/
abbrev RoundTwiceMarkedDiscs (v : Fin n × Bool) :=
  MarkedDisc (L := cliffordTorus D) (potentialProductStructure D) 2
    (roundHemisphereClass f v)

/-- AD08, adaptation. Complex coordinates retain the actual integral class and
both actual boundary marks of an arbitrary smooth round disc. -/
def roundTwiceMarkedComplex (v : Fin n × Bool) (x : RoundTwiceMarkedDiscs f v) :
    ProductTwiceMarkedDiscs v := by
  refine ⟨(roundComplexDisc f x.map, (x.mark 0, x.mark 1)), ?_, ?_⟩
  · rw [roundComplexDisc_relClass, x.class_eq,
      roundHemisphereClass_complex]
  · intro hm
    exact (by decide : (0 : Fin 2) ≠ 1) (x.mark.injective hm)

private theorem nativeAutomorphism_complex (a : DiscAutomorphism) :
    IsEquatorDiskAutomorphism a.toFun :=
  ⟨a.invFun, ⟨a.continuous, a.holomorphic, a.interior, a.boundary⟩,
    ⟨a.continuous_inv, a.holomorphic_inv, a.interior_inv, a.boundary_inv⟩,
    a.inverse.1, a.inverse.2⟩

/-- AD08, adaptation. The actual round and complex reparametrization relations agree
for both marks and the whole maps. No choice of representative family is imposed. -/
theorem roundTwiceMarked_reparametrized_iff (v : Fin n × Bool)
    (x y : RoundTwiceMarkedDiscs f v) :
    x.Reparametrized y ↔ ProductTwiceMarkedReparametrization
      (roundTwiceMarkedComplex f v x) (roundTwiceMarkedComplex f v y) := by
  constructor
  · rintro ⟨a, hmap, hm⟩
    refine ⟨a.toFun, nativeAutomorphism_complex a, hm 0, hm 1, ?_⟩
    intro z hz
    funext i
    change (roundComplexDisc f x.map).map z i =
      (roundComplexDisc f y.map).map (a.toFun z) i
    rw [roundComplexDisc_map_apply, roundComplexDisc_map_apply]
    exact congrArg OnePoint.homeomorphSphere.symm (congrFun (hmap hz) (f i))
  · rintro ⟨a, ha, hm0, hm1, hmap⟩
    refine ⟨equatorAutomorphism a ha, ?_, ?_⟩
    · intro z hz
      change x.map.val z = y.map.val (a z)
      funext i
      apply OnePoint.homeomorphSphere.symm.injective
      have h := congrFun (hmap hz) (f.symm i)
      change (roundComplexDisc f x.map).map z (f.symm i) =
        (roundComplexDisc f y.map).map (a z) (f.symm i) at h
      have hc := (roundComplexDisc_map_apply f x.map z (f.symm i)).symm.trans
        (h.trans (roundComplexDisc_map_apply f y.map (a z) (f.symm i)))
      simpa only [f.apply_symm_apply] using hc
    · intro j
      fin_cases j
      · exact hm0
      · exact hm1

/-- CE04, construction-existence; AD08, adaptation. The full actual round
two-marked quotient, using the existing holomorphic-disc carrier and setoid. -/
abbrev RoundTwiceMarkedModuli (v : Fin n × Bool) :=
  DiscModuli (L := cliffordTorus D) (potentialProductStructure D) 2
    (roundHemisphereClass f v)

/-- AD08, adaptation. Complex coordinates on the full actual round quotient. -/
def roundTwiceMarkedToComplex (v : Fin n × Bool) :
    RoundTwiceMarkedModuli f v → ProductTwiceMarkedModuli v :=
  Quotient.lift (fun x ↦ ProductTwiceMarkedModuli.mk (roundTwiceMarkedComplex f v x))
    (fun x y h ↦ (ProductTwiceMarkedModuli.mk_eq_mk_iff _ _).mpr
      ((roundTwiceMarked_reparametrized_iff f v x y).mp h))

private theorem roundTwiceMarkedToComplex_injective (v : Fin n × Bool) :
    Injective (roundTwiceMarkedToComplex f v) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b hab
  apply Quotient.sound
  apply (roundTwiceMarked_reparametrized_iff f v a b).mpr
  apply (ProductTwiceMarkedModuli.mk_eq_mk_iff _ _).mp
  exact hab

private def roundStandardTwiceMarked (v : Fin n × Bool) (p : HemisphereEvaluationPairs v) :
    RoundTwiceMarkedDiscs f v := by
  let c := productStandardTwiceMarked v p
  refine
    { map := roundStandardDisc f v p.val.1
      class_eq := roundStandardDisc_relClass f v p.val.1
      mark := ⟨![c.val.2.1, c.val.2.2], ?_⟩ }
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (c.property.2 hij).elim
  · exact (c.property.2 hij.symm).elim
  · rfl

private theorem complexRoundStandard_map (v : Fin n × Bool) (p : Fin n → Circle) (z : ℂ) :
    (roundComplexDisc f (roundStandardDisc f v p)).map z =
      (EquatorTorusDisc.standardThrough v p).map z := by
  funext i
  rw [roundComplexDisc_map_apply]
  change OnePoint.homeomorphSphere.symm
      ((potentialSphereCoordinates D).symm
        (fun j ↦ EquatorTorusDisc.standardThrough v p (f.symm j) z) (f i)) = _
  rw [potentialSphereCoordinates_symm_apply, Homeomorph.symm_apply_apply]
  simp only [EquatorTorusDisc.map, f.symm_apply_apply]

private theorem complexRoundStandard_boundary (v : Fin n × Bool) (p : Fin n → Circle)
    (w : Circle) :
    (roundComplexDisc f (roundStandardDisc f v p)).boundaryValue w =
      (EquatorTorusDisc.standardThrough v p).boundaryValue w := by
  apply (equatorTorusHomeomorph n).injective
  apply Subtype.ext
  change equatorTorusInclusion n _ = equatorTorusInclusion n _
  rw [EquatorTorusDisc.inclusion_boundaryValue, EquatorTorusDisc.inclusion_boundaryValue]
  exact complexRoundStandard_map f v p w

private theorem roundStandardTwiceMarked_evaluation (v : Fin n × Bool)
    (p : HemisphereEvaluationPairs v) :
    productTwiceMarkedEvaluation
      (roundTwiceMarkedComplex f v (roundStandardTwiceMarked f v p)) = p := by
  have h := evaluation_productStandardTwiceMarked v p
  apply Subtype.ext
  change
    ((roundComplexDisc f (roundStandardDisc f v p.val.1)).boundaryValue
        (productStandardTwiceMarked v p).val.2.1,
      (roundComplexDisc f (roundStandardDisc f v p.val.1)).boundaryValue
        (productStandardTwiceMarked v p).val.2.2) = p.val
  rw [complexRoundStandard_boundary, complexRoundStandard_boundary]
  exact congrArg Subtype.val h

private theorem roundTwiceMarkedToComplex_surjective (v : Fin n × Bool) :
    Surjective (roundTwiceMarkedToComplex f v) := by
  intro u
  let p := productTwiceMarkedEvaluationEquiv v u
  refine ⟨Quotient.mk _ (roundStandardTwiceMarked f v p), ?_⟩
  apply (productTwiceMarkedEvaluationEquiv v).injective
  change productTwiceMarkedEvaluationEquiv v
      (ProductTwiceMarkedModuli.mk
        (roundTwiceMarkedComplex f v (roundStandardTwiceMarked f v p))) = _
  rw [productTwiceMarkedEvaluationEquiv_mk, roundStandardTwiceMarked_evaluation]

/-- AD08, adaptation. Full exhaustive equivalence between the actual smooth round
two-marked moduli and all complex-coordinate hemisphere-disc orbits. Both sides retain
the prescribed full integral relative hemisphere class. -/
def roundTwiceMarkedComplexEquiv (v : Fin n × Bool) :
    RoundTwiceMarkedModuli f v ≃ ProductTwiceMarkedModuli v :=
  Equiv.ofBijective (roundTwiceMarkedToComplex f v)
    ⟨roundTwiceMarkedToComplex_injective f v,
      roundTwiceMarkedToComplex_surjective f v⟩

/-- AD08, adaptation. The exhaustive round/complex equivalence preserves both actual
boundary evaluations, with the fixed actual torus coordinates and factor reindexing. -/
theorem roundTwiceMarkedComplexEquiv_evaluation (v : Fin n × Bool)
    (u : RoundTwiceMarkedModuli f v) :
    (productTwiceMarkedEvaluationEquiv v (roundTwiceMarkedComplexEquiv f v u)).val =
      ((fun i ↦ roundTorusCoordinates
          (DiscModuli.eval (J := potentialProductStructure D) 0 u) (f i)),
        fun i ↦ roundTorusCoordinates
          (DiscModuli.eval (J := potentialProductStructure D) 1 u) (f i)) := by
  refine Quotient.inductionOn u ?_
  intro x
  change (productTwiceMarkedEvaluation (roundTwiceMarkedComplex f v x)).val = _
  change
    ((roundComplexDisc f x.map).boundaryValue (x.mark 0),
      (roundComplexDisc f x.map).boundaryValue (x.mark 1)) = _
  rw [roundComplexDisc_boundaryValue f,
    roundComplexDisc_boundaryValue f]
  rfl

/-- CE04, construction-existence; AD08, adaptation. Actual smooth round two-marked
hemisphere orbits whose actual evaluations meet the specified product Morse cells. -/
abbrev RoundHemisphereIncidence (maximum minimum : Circle) (v : Fin n × Bool)
    (S T : Finset (Fin n)) :=
  {u : RoundTwiceMarkedModuli f v //
    CliffordInputCell maximum S
      (fun i ↦ roundTorusCoordinates
        (DiscModuli.eval (J := potentialProductStructure D) 0 u) (f i)) ∧
    CliffordOutputCell minimum T
      (fun i ↦ roundTorusCoordinates
        (DiscModuli.eval (J := potentialProductStructure D) 1 u) (f i))}

private theorem roundIncidence_predicate_iff (maximum minimum : Circle)
    (v : Fin n × Bool) (S T : Finset (Fin n)) (u : RoundTwiceMarkedModuli f v) :
    (CliffordInputCell maximum S
        (fun i ↦ roundTorusCoordinates
          (DiscModuli.eval (J := potentialProductStructure D) 0 u) (f i)) ∧
      CliffordOutputCell minimum T
        (fun i ↦ roundTorusCoordinates
          (DiscModuli.eval (J := potentialProductStructure D) 1 u) (f i))) ↔
      (CliffordInputCell maximum S (productTwiceMarkedEvaluationEquiv v
          (roundTwiceMarkedComplexEquiv f v u)).val.1 ∧
        CliffordOutputCell minimum T (productTwiceMarkedEvaluationEquiv v
          (roundTwiceMarkedComplexEquiv f v u)).val.2) := by
  have h := roundTwiceMarkedComplexEquiv_evaluation f v u
  rw [congrArg Prod.fst h, congrArg Prod.snd h]

/-- AD08, adaptation. The full actual round Morse-cell incidence fibre is exactly
the computed complex-coordinate fibre, preserving the actual map and both evaluations. -/
def roundHemisphereIncidenceEquiv (maximum minimum : Circle) (v : Fin n × Bool)
    (S T : Finset (Fin n)) :
    RoundHemisphereIncidence f maximum minimum v S T ≃
      CliffordHemisphereIncidence maximum minimum v S T where
  toFun u := ⟨roundTwiceMarkedComplexEquiv f v u.val,
    (roundIncidence_predicate_iff f maximum minimum v S T u.val).mp u.property⟩
  invFun u := ⟨(roundTwiceMarkedComplexEquiv f v).symm u.val,
    (roundIncidence_predicate_iff f maximum minimum v S T _).mpr
      (by simpa only [(roundTwiceMarkedComplexEquiv f v).apply_symm_apply]
        using u.property)⟩
  left_inv u := Subtype.ext ((roundTwiceMarkedComplexEquiv f v).symm_apply_apply u.val)
  right_inv u := Subtype.ext ((roundTwiceMarkedComplexEquiv f v).apply_symm_apply u.val)

/-- AD08, adaptation. The actual smooth round Maslov-two hemisphere incidence
count is one precisely for removal of the active Morse coordinate, and zero elsewhere. -/
theorem roundHemisphereIncidence_card (maximum minimum : Circle) (hne : maximum ≠ minimum)
    (v : Fin n × Bool) (S T : Finset (Fin n)) (hdim : T.card + 1 = S.card) :
    Nat.card (RoundHemisphereIncidence f maximum minimum v S T) =
      if v.1 ∈ S ∧ T = S.erase v.1 then 1 else 0 := by
  rw [Nat.card_congr (roundHemisphereIncidenceEquiv f maximum minimum v S T)]
  exact cliffordHemisphereIncidence_card maximum minimum hne v S T hdim

/-- AD08, adaptation. Finiteness of the full actual round rigid incidence fibre
follows from its exhaustive geometric computation, without a native analytic premise. -/
theorem roundHemisphereIncidence_finite (maximum minimum : Circle) (hne : maximum ≠ minimum)
    (v : Fin n × Bool) (S T : Finset (Fin n)) (hdim : T.card + 1 = S.card) :
    Finite (RoundHemisphereIncidence f maximum minimum v S T) := by
  let := cliffordHemisphereIncidence_finite maximum minimum hne v S T hdim
  exact Finite.of_injective (roundHemisphereIncidenceEquiv f maximum minimum v S T)
    (roundHemisphereIncidenceEquiv f maximum minimum v S T).injective

end JainFirst.PaperFaithful.Pearl2.RoundLocal
