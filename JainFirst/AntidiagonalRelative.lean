module

public import JainFirst.TrineIntersections
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Contractible
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Tactic.FinCases

/-!
# Integral relative homology of the antidiagonal

The antipodal graph is a deformation retract of the complement of the diagonal.
The five lemma therefore identifies the relative homology of the two pairs.
In degree two the quotient of the two sphere coordinates kills the image
`(a, -a)` of the graph. Either positively oriented factor sphere represents
the relative generator, and the diagonal degree sends that generator to one.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti Topology

namespace JainFirst

local notation "intCoeffs" => ModuleCat.of ℤ ℤ

/-- The topological pair of the sphere product and the embedded antipodal graph. -/
abbrev antidiagonalPair : TopPair.{0} :=
  TopPair.of (TopCat.ofHom ((ContinuousMap.id UnitSphere).prodMk roundSphereAntipode))
    (isEmbedding_graph continuous_neg)

/-- Inclusion of the antipodal graph into the complement of the diagonal. -/
def antidiagonalPairToOffDiagonal : antidiagonalPair ⟶ offDiagonalPair :=
  TopPair.ofHom (𝟙 _) (TopCat.ofHom antipodalSection) (by
    ext x
    rfl)

/-- Enlarging the antidiagonal to the complement of the diagonal preserves all integral
relative homology groups. -/
theorem isIso_singularHomologyMap_antidiagonalPairToOffDiagonal (n : ℕ) :
    IsIso (TopPair.singularHomologyMap antidiagonalPairToOffDiagonal intCoeffs n) := by
  have hf (k : ℕ) : IsIso (SSet.homologyMap
      (TopCat.toSSet.map (TopPair.Hom.fst antidiagonalPairToOffDiagonal)) intCoeffs k) := by
    change IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj intCoeffs).map
      (𝟙 (TopCat.of (UnitSphere × UnitSphere))))
    infer_instance
  have hs (k : ℕ) : IsIso (SSet.homologyMap
      (TopCat.toSSet.map (TopPair.Hom.snd antidiagonalPairToOffDiagonal)) intCoeffs k) :=
    offDiagonalHomotopyEquiv.symm.isIso_homologyMap intCoeffs k
  exact TopPair.isIso_singularHomologyMap_of_isIso intCoeffs antidiagonalPairToOffDiagonal n
    (hf n) (hs n) (fun k _ => hf k) (fun k _ => hs k)

/-- The homology isomorphism induced by inclusion of the antidiagonal pair. -/
def antidiagonalRelativeHomologyIso (n : ℕ) :
    antidiagonalPair.singularHomology intCoeffs n ≅ offDiagonalPair.singularHomology intCoeffs n :=
  @asIso _ _ _ _ _ (isIso_singularHomologyMap_antidiagonalPairToOffDiagonal n)

private abbrev H₂ := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj intCoeffs
private abbrev SphereProduct := UnitSphere × UnitSphere
private abbrev first : C(SphereProduct, UnitSphere) := ContinuousMap.fst
private abbrev second : C(SphereProduct, UnitSphere) := ContinuousMap.snd

private theorem sphereH2_constant {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : Y) (a : IntegralSecondHomology X) :
    ContinuousMap.singularHomologyMap ℤ 2 (ContinuousMap.const X p) a = 0 := by
  let f := ContinuousMap.const X (PUnit.unit : PUnit.{1})
  let g := ContinuousMap.const PUnit.{1} p
  have hg : g.comp f = ContinuousMap.const X p := rfl
  have h : Subsingleton (IntegralSecondHomology PUnit.{1}) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (isZero_singularHomologyFunctor_of_contractibleSpace intCoeffs (TopCat.of PUnit.{1}) (by decide))
  rw [← hg, ContinuousMap.singularHomologyMap_comp]
  exact (congrArg (ContinuousMap.singularHomologyMap ℤ 2 g)
    (Subsingleton.elim _ 0)).trans (map_zero _)

private theorem sphereProductH2_ext (p : UnitSphere) {x y : IntegralSecondHomology SphereProduct}
    (h₁ : ContinuousMap.singularHomologyMap ℤ 2 first x =
      ContinuousMap.singularHomologyMap ℤ 2 first y)
    (h₂ : ContinuousMap.singularHomologyMap ℤ 2 second x =
      ContinuousMap.singularHomologyMap ℤ 2 second y) : x = y := by
  let i : C(SphereProduct, TrineProduct) :=
    (ContinuousMap.const SphereProduct p).prodMk (ContinuousMap.id SphereProduct)
  have hproj : (ContinuousMap.snd : C(TrineProduct, SphereProduct)).comp i =
      ContinuousMap.id SphereProduct := rfl
  have h : ContinuousMap.singularHomologyMap ℤ 2 i x =
      ContinuousMap.singularHomologyMap ℤ 2 i y := by
    apply (trineSecondHomologyCoordinates (p, p, p)).injective
    funext j
    rw [trineSecondHomologyCoordinates_apply, trineSecondHomologyCoordinates_apply,
      ← ContinuousMap.singularHomologyMap_comp, ← ContinuousMap.singularHomologyMap_comp]
    fin_cases j
    · have he : (trineSphereProjection 0).comp i = ContinuousMap.const SphereProduct p := by
        apply ContinuousMap.ext
        intro w
        rw [ContinuousMap.comp_apply, trineSphereProjection_apply]
        rfl
      erw [he, sphereH2_constant, sphereH2_constant]
    · have he : (trineSphereProjection 1).comp i = first := by
        apply ContinuousMap.ext
        intro w
        rw [ContinuousMap.comp_apply, trineSphereProjection_apply]
        rfl
      erw [he, h₁]
    · have he : (trineSphereProjection 2).comp i = second := by
        apply ContinuousMap.ext
        intro w
        rw [ContinuousMap.comp_apply, trineSphereProjection_apply]
        rfl
      erw [he, h₂]
  have h' := congrArg (ContinuousMap.singularHomologyMap ℤ 2
    (ContinuousMap.snd : C(TrineProduct, SphereProduct))) h
  rw [← ContinuousMap.singularHomologyMap_comp, ← ContinuousMap.singularHomologyMap_comp,
    hproj, ContinuousMap.singularHomologyMap_id, ContinuousMap.singularHomologyMap_id] at h'
  exact h'

private theorem diagonalAmbientDegree_apply (a : IntegralSecondHomology SphereProduct) :
    diagonalAmbientDegree a =
      orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 first a) +
        orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 second a) := by
  rw [diagonalAmbientDegree_def, Preadditive.add_comp,
    orientedSphereH2_apply, orientedSphereH2_apply]
  rfl

private theorem singularHomologyMap_roundSphereAntipode_apply
    (x : IntegralSecondHomology UnitSphere) :
    ContinuousMap.singularHomologyMap ℤ 2 roundSphereAntipode x = -x := by
  change H₂.map (TopCat.ofHom roundSphereAntipode) x = -x
  rw [homologyTwo_antipode]
  rfl

private def sphereProductFactor (p : UnitSphere) (j : Bool) : C(UnitSphere, SphereProduct) :=
  if j then (ContinuousMap.const UnitSphere p).prodMk (ContinuousMap.id UnitSphere)
  else (ContinuousMap.id UnitSphere).prodMk (ContinuousMap.const UnitSphere p)

private theorem diagonalRelativeDegree_onFactor (p : UnitSphere) (j : Bool)
    (x : IntegralSecondHomology UnitSphere) :
    diagonalRelativeDegree (offDiagonalPair.singularHomologyπ intCoeffs 2
        (ContinuousMap.singularHomologyMap ℤ 2 (sphereProductFactor p j) x)) = orientedSphereH2 x := by
  let a := ContinuousMap.singularHomologyMap ℤ 2 (sphereProductFactor p j) x
  have h := congrArg (fun f : H₂.obj (TopCat.of SphereProduct) ⟶ intCoeffs => f a)
    singularHomologyπ_comp_diagonalRelativeDegree
  change diagonalRelativeDegree (offDiagonalPair.singularHomologyπ intCoeffs 2 a) =
    diagonalAmbientDegree a at h
  rw [h, diagonalAmbientDegree_apply]
  dsimp only [a]
  rw [← ContinuousMap.singularHomologyMap_comp, ← ContinuousMap.singularHomologyMap_comp]
  cases j
  · change orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 (ContinuousMap.id UnitSphere) x) +
      orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 (ContinuousMap.const UnitSphere p) x) = _
    rw [ContinuousMap.singularHomologyMap_id, sphereH2_constant, map_zero, add_zero]
  · change orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 (ContinuousMap.const UnitSphere p) x) +
      orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 (ContinuousMap.id UnitSphere) x) = _
    rw [ContinuousMap.singularHomologyMap_id, sphereH2_constant, map_zero, zero_add]

private theorem epi_diagonalRelativeDegree : Epi diagonalRelativeDegree := by
  apply (ModuleCat.epi_iff_surjective _).2
  intro z
  let p := (roundTrineDisc 0).1
  let x : IntegralSecondHomology UnitSphere := sphereTwoHomologyIso.inv z
  refine ⟨offDiagonalPair.singularHomologyπ intCoeffs 2
    (ContinuousMap.singularHomologyMap ℤ 2 (sphereProductFactor p false) x), ?_⟩
  rw [diagonalRelativeDegree_onFactor, orientedSphereH2_apply]
  exact ModuleCat.hom_inv_apply sphereTwoHomologyIso z

private theorem mono_diagonalRelativeDegree : Mono diagonalRelativeDegree := by
  rw [ModuleCat.mono_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  let π := offDiagonalPair.singularHomologyπ intCoeffs 2
  let : Epi π := epi_offDiagonalHomologyπ
  have hπ : Function.Surjective (fun a : IntegralSecondHomology SphereProduct => π a) :=
    (ModuleCat.epi_iff_surjective π).mp inferInstance
  obtain ⟨a, ha⟩ := hπ x
  change π a = x at ha
  have h := congrArg (fun f : H₂.obj (TopCat.of SphereProduct) ⟶ intCoeffs => f a)
    singularHomologyπ_comp_diagonalRelativeDegree
  change diagonalRelativeDegree (π a) = diagonalAmbientDegree a at h
  rw [ha, show diagonalRelativeDegree x = 0 from hx, diagonalAmbientDegree_apply] at h
  let y := ContinuousMap.singularHomologyMap ℤ 2 first a
  have hs : ContinuousMap.singularHomologyMap ℤ 2 second a = -y := by
    apply orientedSphereH2.injective
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_right h.symm
  let j := (ContinuousMap.id UnitSphere).prodMk roundSphereAntipode
  have hj : ContinuousMap.singularHomologyMap ℤ 2 j y = a := by
    apply sphereProductH2_ext (roundTrineDisc 0).1
    · rw [← ContinuousMap.singularHomologyMap_comp]
      exact ContinuousMap.singularHomologyMap_id y
    · rw [← ContinuousMap.singularHomologyMap_comp]
      exact (singularHomologyMap_roundSphereAntipode_apply y).trans hs.symm
  let b := ContinuousMap.singularHomologyMap ℤ 2 antipodalSection y
  have hja : SSet.homologyMap (TopCat.toSSet.map offDiagonalPair.map) intCoeffs 2 b = a := by
    change ContinuousMap.singularHomologyMap ℤ 2 (ContinuousMap.subtypeVal offDiagonal)
      (ContinuousMap.singularHomologyMap ℤ 2 antipodalSection y) = a
    exact (ContinuousMap.singularHomologyMap_comp _ _ y).symm.trans hj
  have hz := congrArg (fun f : H₂.obj (TopCat.of offDiagonal) ⟶
    offDiagonalPair.singularHomology intCoeffs 2 => f b)
    (offDiagonalPair.homologyMap_comp_singularHomologyπ intCoeffs 2)
  change π (SSet.homologyMap (TopCat.toSSet.map offDiagonalPair.map) intCoeffs 2 b) =
    (0 : ↥(offDiagonalPair.singularHomology intCoeffs 2)) at hz
  rwa [hja, ha] at hz

/-- Integral second homology relative to the complement of the diagonal is the oriented degree. -/
theorem isIso_diagonalRelativeDegree : IsIso diagonalRelativeDegree := by
  let : Epi diagonalRelativeDegree := epi_diagonalRelativeDegree
  let : Mono diagonalRelativeDegree := mono_diagonalRelativeDegree
  exact isIso_of_mono_of_epi diagonalRelativeDegree

/-- The antidiagonal relative integral second homology is generated by a factor sphere. -/
def antidiagonalSecondHomologyIso :
    antidiagonalPair.singularHomology intCoeffs 2 ≅ intCoeffs :=
  antidiagonalRelativeHomologyIso 2 ≪≫ @asIso _ _ _ _ _ isIso_diagonalRelativeDegree

/-- The positive sphere generator included in a factor and mapped into the relative pair.
The flag `j` selects the first factor when false and the second when true. -/
def antidiagonalSphereFactorClass (p : UnitSphere) (j : Bool) :
    ↥(antidiagonalPair.singularHomology intCoeffs 2) :=
  antidiagonalPair.singularHomologyπ intCoeffs 2
    (ContinuousMap.singularHomologyMap ℤ 2 (sphereProductFactor p j) (sphereTwoHomologyIso.inv 1))

/-- The oriented generator in either factor sphere has relative degree one. -/
theorem antidiagonalSecondHomologyIso_sphereFactor (p : UnitSphere) (j : Bool) :
    antidiagonalSecondHomologyIso.hom (antidiagonalSphereFactorClass p j) = 1 := by
  let x : IntegralSecondHomology UnitSphere := sphereTwoHomologyIso.inv 1
  let a := ContinuousMap.singularHomologyMap ℤ 2 (sphereProductFactor p j) x
  have h := TopPair.singularHomologyπ_naturality antidiagonalPairToOffDiagonal intCoeffs 2
  change SSet.homologyMap (TopCat.toSSet.map (𝟙 (TopCat.of SphereProduct))) intCoeffs 2 ≫
      offDiagonalPair.singularHomologyπ intCoeffs 2 =
    antidiagonalPair.singularHomologyπ intCoeffs 2 ≫
      TopPair.singularHomologyMap antidiagonalPairToOffDiagonal intCoeffs 2 at h
  erw [TopCat.toSSet.map_id, SSet.homologyMap_id, Category.id_comp] at h
  have hv := congrArg (fun f : H₂.obj (TopCat.of SphereProduct) ⟶
    offDiagonalPair.singularHomology intCoeffs 2 => f a) h
  unfold antidiagonalSecondHomologyIso antidiagonalRelativeHomologyIso antidiagonalSphereFactorClass
  change diagonalRelativeDegree (TopPair.singularHomologyMap antidiagonalPairToOffDiagonal intCoeffs 2
    (antidiagonalPair.singularHomologyπ intCoeffs 2 a)) = 1
  change offDiagonalPair.singularHomologyπ intCoeffs 2 a =
    TopPair.singularHomologyMap antidiagonalPairToOffDiagonal intCoeffs 2
      (antidiagonalPair.singularHomologyπ intCoeffs 2 a) at hv
  rw [← hv, diagonalRelativeDegree_onFactor, orientedSphereH2_apply]
  exact ModuleCat.hom_inv_apply sphereTwoHomologyIso 1

/-- Enlarging the antipodal graph keeps the ambient sphere product fixed. -/
theorem antidiagonalPairToOffDiagonal_fst :
    TopPair.Hom.fst antidiagonalPairToOffDiagonal = 𝟙 _ := by
  unfold antidiagonalPairToOffDiagonal
  rfl

/-- The normalized antidiagonal degree is computed in the complement of the diagonal. -/
theorem antidiagonalSecondHomologyIso_hom : antidiagonalSecondHomologyIso.hom =
    TopPair.singularHomologyMap antidiagonalPairToOffDiagonal (ModuleCat.of ℤ ℤ) 2 ≫
      diagonalRelativeDegree := by
  unfold antidiagonalSecondHomologyIso antidiagonalRelativeHomologyIso
  exact Iso.trans_hom _ _

end JainFirst
