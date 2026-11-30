module

public import JainFirst.Native.SliceBlockGeometry
public import JainFirst.EquatorTorusModuli
public import JainFirst.TiltedTorusNaturality
public import JainFirst.TiltedTorusExplicit
public import JainFirst.Floer.V4.Cards.PotentialCounts
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Floer.V4.Cards.PotentialTorusModuli
import all JainFirst.CliffordSmithBridge
import all JainFirst.Floer.Disc
import all JainFirst.EquatorTorusDisc

/-!
# The six actual torus bubble discs on one vertex block

The graph torus count modules use the even index type `Dart E`. Here the same
proved hemisphere classification is applied to exactly three sphere factors.
The index is the sum of the factor Maslov pairings, transported by the actual
round-sphere coordinates. The marked evaluation quotient has six elements, and
the potential is the sum of their relative brane weights. Independent rotations
transport these statements to a tilted torus without changing `J₀`.
-/

public noncomputable section

open CategoryTheory Function Metric Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open scoped BigOperators ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Native.Slice.Block.Torus

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "T" => cliffordTorus (Fin 3)
local notation "J₀" => potentialProductStructure (Fin 3)

private def complexPair :
    TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) T ⟶ equatorTorusPair 3 :=
  TopPair.ofSubsetMap (B := T) (B' := equatorTorus 3) (TopCat.ofHom
    ⟨fun (p : Fin 3 → UnitSphere) i ↦ OnePoint.homeomorphSphere.symm (p i),
      by fun_prop⟩) fun p hp ↦
      mem_equatorTorus_iff.2 fun i ↦
        (CliffordClosedOpen.sphereEquator_iff_round_coordinate_zero _).mpr
          (by simpa using hp i)

private def roundPair : equatorTorusPair 3 ⟶
    TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) T :=
  TopPair.ofSubsetMap (TopCat.ofHom
    ⟨fun p i ↦ OnePoint.homeomorphSphere (p i), by fun_prop⟩) fun p hp i ↦
      (CliffordClosedOpen.sphereEquator_iff_round_coordinate_zero _).mp
        (mem_equatorTorus_iff.1 hp i)

private theorem complex_round : complexPair ≫ roundPair = 𝟙 _ := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  change (fun i ↦ OnePoint.homeomorphSphere (OnePoint.homeomorphSphere.symm (p i))) = p
  funext i
  exact OnePoint.homeomorphSphere.apply_symm_apply (p i)

private theorem round_complex : roundPair ≫ complexPair = 𝟙 _ := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  change (fun i ↦ OnePoint.homeomorphSphere.symm (OnePoint.homeomorphSphere (p i))) = p
  funext i
  exact OnePoint.homeomorphSphere.symm_apply_apply (p i)

private abbrev complexClass := TopPair.singularHomologyMap complexPair Zₘ 2
private abbrev roundClass := TopPair.singularHomologyMap roundPair Zₘ 2

private theorem complex_roundClass (B : EquatorTorusH₂ 3) :
    complexClass (roundClass B) = B := by
  change (roundClass ≫ complexClass) B = B
  rw [← TopPair.singularHomologyMap_comp, round_complex, TopPair.singularHomologyMap_id]
  rfl

private theorem round_complexClass (B : DiscClass T) : roundClass (complexClass B) = B := by
  change (complexClass ≫ roundClass) B = B
  rw [← TopPair.singularHomologyMap_comp, complex_round, TopPair.singularHomologyMap_id]
  rfl

/-- The geometric factor Maslov pairing in the actual round torus coordinates. -/
def maslov (B : DiscClass T) : ℤ := equatorTorusRelativeMaslov 3 (complexClass B)

/-- The six actual round hemisphere classes, with their complex orientation. -/
def hemisphere (v : Fin 3 × Bool) : DiscClass T := roundClass (hemisphereClass v)

private def complexDisc (u : HolomorphicDisc (sphereProductModel (Fin 3)) T J₀) :
    EquatorTorusDisc 3 := fun i ↦ potentialEquatorDisc u i

private theorem complexDisc_class
    (u : HolomorphicDisc (sphereProductModel (Fin 3)) T J₀) :
    (complexDisc u).relClass = complexClass u.val.relClass := by
  have hp : (complexDisc u).pairMap = u.val.pairMap ≫ complexPair := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro z
    funext i
    exact potentialSphereCoordinates_apply (u.val (diskComplexParameter z)) i
  rw [EquatorTorusDisc.relClass, hp, TopPair.singularHomologyMap_comp]
  rfl

private theorem hemisphere_injective : Injective hemisphere := by
  intro v w h
  have he := congrArg complexClass h
  simp only [hemisphere, complex_roundClass] at he
  exact (equatorTorusHemisphereBasis 3).injective (by simpa using he)

private theorem maslov_hemisphere (v : Fin 3 × Bool) : maslov (hemisphere v) = 2 := by
  rw [maslov, hemisphere, complex_roundClass]
  have h := (EquatorTorusDisc.standardThrough v (fun _ ↦ 1)).maslov_eq_two_iff.mpr
    ⟨v, EquatorTorusDisc.relClass_standardThrough v _⟩
  simpa only [EquatorTorusDisc.relClass_standardThrough] using h

private theorem support (u : HolomorphicDisc (sphereProductModel (Fin 3)) T J₀)
    (hμ : maslov u.val.relClass = 2) : ∃ v, u.val.relClass = hemisphere v := by
  have hm : equatorTorusRelativeMaslov 3 (complexDisc u).relClass = 2 := by
    rw [complexDisc_class]
    exact hμ
  obtain ⟨v, hv⟩ := (complexDisc u).maslov_eq_two_iff.mp hm
  refine ⟨v, ?_⟩
  have h := congrArg roundClass hv
  rw [complexDisc_class, round_complexClass] at h
  exact h

private def complexPoint (p : T) : equatorTorus 3 :=
  ⟨fun i ↦ OnePoint.homeomorphSphere.symm (p.val i),
    mem_equatorTorus_iff.2 fun i ↦
      (CliffordClosedOpen.sphereEquator_iff_round_coordinate_zero _).mpr
        (by simpa using p.property i)⟩

private def pointCoordinates (p : T) : Fin 3 → Circle :=
  (equatorTorusHomeomorph 3).symm (complexPoint p)

private theorem pointCoordinates_apply (p : T) (i : Fin 3) :
    OnePoint.homeomorphSphere (((pointCoordinates p i : Circle) : ℂ) : OnePoint ℂ) =
      p.val i := by
  have h := congrArg (fun q : equatorTorus 3 ↦ q.val i)
    ((equatorTorusHomeomorph 3).apply_symm_apply (complexPoint p))
  rw [coe_equatorTorusHomeomorph_apply] at h
  exact (congrArg OnePoint.homeomorphSphere h).trans
    (OnePoint.homeomorphSphere.apply_symm_apply (p.val i))

private theorem standard_smooth (v : Fin 3 × Bool) (p : Fin 3 → Circle) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 3 → ℂ) ∞
      (EquatorTorusDisc.standardThrough v p).map := by
  rw [← pi_self_model ℂ ℂ (Fin 3)]
  apply contMDiff_pi_iff.2
  intro i
  by_cases hi : i = v.1
  · simp only [EquatorTorusDisc.map, EquatorTorusDisc.standardThrough, ite_eq_left hi,
      EquatorDisc.standard_apply]
    exact (hemisphereChart_symm_smooth v.2).comp (contMDiff_const.mul contMDiff_id)
  · simp only [EquatorTorusDisc.map, EquatorTorusDisc.standardThrough, ite_eq_right hi,
      EquatorDisc.const]
    exact contMDiff_const

private def standardDisc (v : Fin 3 × Bool) (p : Fin 3 → Circle) :
    HolomorphicDisc (sphereProductModel (Fin 3)) T J₀ := by
  let U := (EquatorTorusDisc.standardThrough v p).map
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ U := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (standard_smooth v p).restrictScalars ℝ
  let u : Disc (sphereProductModel (Fin 3)) T :=
    { toFun := (potentialSphereCoordinates (Fin 3)).symm ∘ U
      smooth := ((potentialSphereCoordinates (Fin 3)).symm.contMDiff.comp hs).contMDiffOn
      boundary z hz i := by
        exact (congrArg (fun x : UnitSphere ↦ (x : Vec3) 2)
          (potentialSphereCoordinates_symm_apply (U z) i)).trans
            ((CliffordClosedOpen.sphereEquator_iff_round_coordinate_zero _).mp
              ((EquatorTorusDisc.standardThrough v p i).boundary z hz)) }
  refine ⟨u, potentialDisc_isHolomorphic_of_coordinates u ?_⟩
  have hc : potentialSphereCoordinates (Fin 3) ∘ u = U := by
    funext z
    exact (potentialSphereCoordinates (Fin 3)).apply_symm_apply (U z)
  rw [hc]
  exact (standard_smooth v p).mdifferentiable (by simp) |>.mdifferentiableOn

private theorem standardDisc_class (v : Fin 3 × Bool) (p : Fin 3 → Circle) :
    (standardDisc v p).val.relClass = hemisphere v := by
  have hp : (standardDisc v p).val.pairMap =
      (EquatorTorusDisc.standardThrough v p).pairMap ≫ roundPair := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro z
    funext i
    exact potentialSphereCoordinates_symm_apply
      ((EquatorTorusDisc.standardThrough v p).map (diskComplexParameter z)) i
  rw [Disc.relClass, hp, TopPair.singularHomologyMap_comp]
  change roundClass (EquatorTorusDisc.standardThrough v p).relClass = _
  rw [EquatorTorusDisc.relClass_standardThrough]
  rfl

private theorem standardDisc_eval (v : Fin 3 × Bool) (p : T) :
    (standardDisc v (pointCoordinates p)).val 1 = p.val := by
  funext i
  change (potentialSphereCoordinates (Fin 3)).symm
    ((EquatorTorusDisc.standardThrough v (pointCoordinates p)).map 1) i = _
  rw [potentialSphereCoordinates_symm_apply]
  have h := congrFun
    ((EquatorTorusDisc.standardThrough v (pointCoordinates p)).inclusion_boundaryValue 1) i
  rw [EquatorTorusDisc.boundaryValue_standardThrough] at h
  exact (congrArg OnePoint.homeomorphSphere h.symm).trans (pointCoordinates_apply p i)

private theorem complexDisc_boundary (u : HolomorphicDisc (sphereProductModel (Fin 3)) T J₀)
    (w : Circle) : (complexDisc u).boundaryValue w = pointCoordinates (u.val.eval w) := by
  apply (equatorTorusHomeomorph 3).injective
  unfold pointCoordinates
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  exact (coe_equatorTorusHomeomorph_apply 3 _).trans
    (((complexDisc u).inclusion_boundaryValue w).trans
      (funext fun i ↦ potentialSphereCoordinates_apply (u.val w) i))

private theorem marked_reparametrized (v : Fin 3 × Bool)
    (x y : MarkedDisc (L := T) J₀ 1 (hemisphere v))
    (hxy : x.map.val.eval (x.mark 0) = y.map.val.eval (y.mark 0)) :
    x.Reparametrized y := by
  let xc : EquatorTorusDisc.MarkedHemisphereDiscs v :=
    ⟨(complexDisc x.map, x.mark 0), by
      rw [complexDisc_class, x.class_eq, hemisphere, complex_roundClass]⟩
  let yc : EquatorTorusDisc.MarkedHemisphereDiscs v :=
    ⟨(complexDisc y.map, y.mark 0), by
      rw [complexDisc_class, y.class_eq, hemisphere, complex_roundClass]⟩
  have hc : xc.val.1.boundaryValue xc.val.2 = yc.val.1.boundaryValue yc.val.2 := by
    change (complexDisc x.map).boundaryValue (x.mark 0) =
      (complexDisc y.map).boundaryValue (y.mark 0)
    rw [complexDisc_boundary, complexDisc_boundary, hxy]
  obtain ⟨a, ha, hm, hmap⟩ :=
    (EquatorTorusDisc.markedReparametrization_iff_boundaryValue_eq xc yc).2 hc
  refine ⟨equatorAutomorphism a ha, ?_, ?_⟩
  · intro z hz
    funext i
    apply OnePoint.homeomorphSphere.symm.injective
    have h := congrFun (hmap hz) i
    exact ((potentialSphereCoordinates_apply (x.map.val z) i).symm.trans h).trans
      (potentialSphereCoordinates_apply (y.map.val (a z)) i)
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact hm

private theorem subsingleton_classFiber (v : Fin 3 × Bool) (p : T) :
    Subsingleton (DiscEvaluationFiber J₀ (hemisphere v) p) := by
  constructor
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  apply Subtype.ext
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  obtain ⟨y, rfl⟩ := Quotient.exists_rep y
  exact Quotient.sound (marked_reparametrized v x y (hx.trans hy.symm))

private theorem nonempty_classFiber (v : Fin 3 × Bool) (p : T) :
    Nonempty (DiscEvaluationFiber J₀ (hemisphere v) p) := by
  let u : MarkedDisc (L := T) J₀ 1 (hemisphere v) :=
    { map := standardDisc v (pointCoordinates p)
      class_eq := standardDisc_class v _
      mark := ⟨fun _ ↦ ⟨1, by simp⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩ }
  exact ⟨⟨Quotient.mk _ u, Subtype.ext (standardDisc_eval v p)⟩⟩

/-- The actual one-marked Maslov-two fibre is indexed by the six hemispheres. -/
def evaluationEquiv (p : T) :
    (Fin 3 × Bool) ≃ MaslovTwoEvaluationFiber J₀ maslov p := by
  let (v : Fin 3 × Bool) := subsingleton_classFiber v p
  let pick (v : Fin 3 × Bool) := (nonempty_classFiber v p).some
  let first : (Fin 3 × Bool) ≃ Σ v, DiscEvaluationFiber J₀ (hemisphere v) p :=
    Equiv.ofBijective (fun v ↦ ⟨v, pick v⟩) ⟨fun _ _ h ↦ congrArg Sigma.fst h, by
      rintro ⟨v, u⟩
      exact ⟨v, congrArg (Sigma.mk v) (Subsingleton.elim _ _)⟩⟩
  exact first.trans (classEvaluationPartition J₀ maslov p hemisphere
    hemisphere_injective maslov_hemisphere support)

/-- The correspondence retains the actual relative hemisphere class. -/
theorem evaluationEquiv_class (p : T) (v : Fin 3 × Bool) :
    (evaluationEquiv p v).1.val = hemisphere v := by
  unfold evaluationEquiv
  rfl

/-- All actual Maslov-two torus fibres in this vertex block are finite. -/
instance finite_evaluationFiber (p : T) :
    Finite (MaslovTwoEvaluationFiber J₀ maslov p) :=
  Finite.of_equiv _ (evaluationEquiv p)

/-- There are exactly six Maslov-two torus discs through every boundary point. -/
theorem card_evaluationFiber (p : T) :
    Nat.card (MaslovTwoEvaluationFiber J₀ maslov p) = 6 := by
  rw [← Nat.card_congr (evaluationEquiv p)]
  simp

/-- Each hemisphere class contributes exactly one actual marked disc through a point. -/
theorem card_classFiber (v : Fin 3 × Bool) (p : T) :
    Nat.card (DiscEvaluationFiber J₀ (hemisphere v) p) = 1 := by
  let := subsingleton_classFiber v p
  let := nonempty_classFiber v p
  exact Nat.card_unique

/-- The torus potential is the sum of the six actual relative brane weights. -/
theorem potential_eq_sum {k : Type} [Field k]
    {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of (Fin 3 → UnitSphere))}
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) T)
      (ModuleCat.of ℤ (Additive kˣ)) χ) (p : T) :
    discPotential J₀ β maslov p =
      ∑ v : Fin 3 × Bool, (Additive.toMul (β.evaluate (hemisphere v)) : kˣ).val :=
  discPotential_eq_sum_of_classEquiv J₀ maslov p (evaluationEquiv p) hemisphere
    (evaluationEquiv_class p) β

local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The image of a torus point under the specified product rotation. -/
@[expose] def movedPoint (g : Fin 3 → SO₃) (p : T) : TiltedTorus.movedSupport g T :=
  ⟨TiltedTorus.productRotation g p.val, TiltedTorus.mapsTo_rotation g T p.property⟩

/-- All six marked discs transport to the tilted support at the same fixed `J₀`. -/
def rotatedEvaluationEquiv (g : Fin 3 → SO₃) (p : T) :
    (Fin 3 × Bool) ≃ MaslovTwoEvaluationFiber J₀ (TiltedTorus.rotatedMaslov g T maslov)
      (movedPoint g p) :=
  (evaluationEquiv p).trans (TiltedTorus.rotatedMaslovTwoFiberEquiv g T maslov p)

/-- The tilted correspondence retains the transported relative hemisphere class. -/
theorem rotatedEvaluationEquiv_class (g : Fin 3 → SO₃) (p : T) (v : Fin 3 × Bool) :
    (rotatedEvaluationEquiv g p v).1.val =
      Floer.TiltedTorus.classMap (TiltedTorus.productRotation g)
        (TiltedTorus.mapsTo_rotation g T) (hemisphere v) := by
  change Floer.TiltedTorus.classMap (TiltedTorus.productRotation g)
    (TiltedTorus.mapsTo_rotation g T) (evaluationEquiv p v).1.val = _
  rw [evaluationEquiv_class]

/-- The actual tilted fibre is finite, with no regularity or finiteness premise. -/
instance finite_rotatedEvaluationFiber (g : Fin 3 → SO₃) (p : T) :
    Finite (MaslovTwoEvaluationFiber J₀ (TiltedTorus.rotatedMaslov g T maslov)
      (movedPoint g p)) :=
  Finite.of_equiv _ (rotatedEvaluationEquiv g p)

/-- Every point of the actual tilted three-torus has six Maslov-two bubble discs. -/
theorem card_rotatedEvaluationFiber (g : Fin 3 → SO₃) (p : T) :
    Nat.card (MaslovTwoEvaluationFiber J₀ (TiltedTorus.rotatedMaslov g T maslov)
      (movedPoint g p)) = 6 := by
  rw [← Nat.card_congr (rotatedEvaluationEquiv g p)]
  simp

/-- Rotation transports the actual six-disc potential and every relative brane weight. -/
theorem rotatedPotential_eq_sum (g : Fin 3 → SO₃) {k : Type} [Field k]
    {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of (Fin 3 → UnitSphere))}
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) T)
      (ModuleCat.of ℤ (Additive kˣ)) χ) (p : T) :
    discPotential J₀ (TiltedTorus.rotatedLift g T β) (TiltedTorus.rotatedMaslov g T maslov)
      (movedPoint g p) =
        ∑ v : Fin 3 × Bool, (Additive.toMul (β.evaluate (hemisphere v)) : kˣ).val := by
  let := TiltedTorus.finite_rotatedMaslovFiber g T maslov p
  change discPotential J₀ (TiltedTorus.rotatedLift g T β)
    (TiltedTorus.rotatedMaslov g T maslov)
    (⟨TiltedTorus.productRotation g p.val,
      TiltedTorus.mapsTo_rotation g T p.property⟩ : TiltedTorus.movedSupport g T) = _
  rw [← TiltedTorus.rotated_discPotential g T β maslov p]
  exact potential_eq_sum β p

/-- The three slope rotations defining the tilted torus of one vertex. -/
@[expose] def vertexRotations (t : ℝ) : Fin 3 → SO₃ :=
  fun i ↦ TiltedTorus.slopeRotation (![0, t, -t] i)

/-- The moved support in the six-disc count is exactly the original vertex torus. -/
theorem movedSupport_vertexRotations (t : ℝ) :
    TiltedTorus.movedSupport (vertexRotations t) T = TiltedTorus.vertexTorus t := by
  unfold TiltedTorus.movedSupport vertexRotations
  rw [TiltedTorus.image_cliffordTorus]
  ext p
  simp [TiltedTorus.vertexTorus, Fin.forall_fin_succ]

end JainFirst.Native.Slice.Block.Torus
