module

public import JainFirst.TrineBoundaryHomology
public import JainFirst.TrineDiscArea
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Relative
import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# The three cyclically rotated trine discs

Rotation of the factors is an isomorphism of the pair. By naturality of the
boundary map it carries the nonzero boundary of the first disc to a nonzero
class, which must be the generator of integral first homology of the trine.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Metric TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold unitInterval

namespace JainFirst

local notation "intCoeffs" => ModuleCat.of ℤ ℤ

private def trinePairRotateIso : trinePair ≅ trinePair where
  hom := trinePairRotate
  inv := trinePairRotate ≫ trinePairRotate
  hom_inv_id := by
    apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl
  inv_hom_id := by
    apply MorphismProperty.Arrow.Hom.ext <;> apply TopCat.ext <;> intro x <;> rfl

private theorem isIso_trinePairRotatePower (n : ℕ) :
    IsIso ((End.of trinePairRotate) ^ n).asHom := by
  let : IsIso trinePairRotate := trinePairRotateIso.isIso_hom
  induction n with
  | zero =>
      simpa only [pow_zero, End.one_asHom] using (inferInstance : IsIso (𝟙 trinePair))
  | succ n ih =>
      rw [pow_succ, End.mul_asHom]
      infer_instance

private abbrev H₁ := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj intCoeffs

/-- Every one of the three explicit disc classes has nonzero integral boundary. -/
theorem trineDiscClasses_boundary_ne_zero (i : Fin 3) :
    trineDiscClasses i ≫ trinePair.singularHomologyδ intCoeffs 2 1 ≠ 0 := by
  let r := ((End.of trinePairRotate) ^ i.val).asHom
  let : IsIso r := isIso_trinePairRotatePower i.val
  let : IsIso (TopPair.Hom.snd r) := Functor.map_isIso TopPair.proj₂ r
  have : Mono (H₁.map (TopPair.Hom.snd r)) := inferInstance
  intro h
  change (trineDiscClass ≫ TopPair.singularHomologyMap r intCoeffs 2) ≫
    trinePair.singularHomologyδ intCoeffs 2 1 = 0 at h
  rw [Category.assoc, ← TopPair.singularHomologyδ_naturality intCoeffs r 2 1 (by decide)] at h
  change trineDiscClass ≫ trinePair.singularHomologyδ intCoeffs 2 1 ≫
    H₁.map (TopPair.Hom.snd r) = 0 at h
  apply trineDiscClass_boundary_ne_zero
  apply (cancel_mono (H₁.map (TopPair.Hom.snd r))).mp
  exact (Category.assoc _ _ _).trans (h.trans zero_comp.symm)

/-- Each rotated disc has boundary the generator of `H₁(L; ℤ) ≃ ℤ/2`. -/
theorem trineDiscClasses_boundary_generator (i : Fin 3) :
    singularHomologyOneIntOfRealProjectiveThree trineHomeomorphRealProjectiveThree
      ((trineDiscClasses i ≫ trinePair.singularHomologyδ intCoeffs 2 1).hom (1 : ℤ)) = 1 := by
  let f := trineDiscClasses i ≫ trinePair.singularHomologyδ intCoeffs 2 1
  let e := singularHomologyOneIntOfRealProjectiveThree trineHomeomorphRealProjectiveThree
  change e (f.hom (1 : ℤ)) = 1
  apply (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1)
  intro h
  have hz : f.hom (1 : ℤ) = 0 := e.injective (h.trans e.map_zero.symm)
  apply trineDiscClasses_boundary_ne_zero i
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simpa only [ModuleCat.hom_zero, LinearMap.zero_apply] using hz

/-- The three maps of pairs representing the rotated trine discs. -/
def trineDiscPairMaps (i : Fin 3) : diskBoundaryPair.{0} 2 ⟶ trinePair :=
  trineDiscPairMap ≫ ((End.of trinePairRotate) ^ i.val).asHom

/-- Each rotated relative class is the image of the oriented two-disc generator. -/
theorem trineDiscClasses_eq_diskGenerator (i : Fin 3) :
    trineDiscClasses i = (singularHomologyDiskBoundaryPairIso intCoeffs 2).inv ≫
      TopPair.singularHomologyMap (trineDiscPairMaps i) intCoeffs 2 := by
  rw [trineDiscClasses, trineDiscClass, trineDiscPairMaps, TopPair.singularHomologyMap_comp,
    Category.assoc]

/-- Every rotated disc class is the Hurewicz image of a based relative homotopy class.
The basepoint can be any point of the path-connected trine. -/
theorem exists_hurewicz_eq_trineDiscClasses (i : Fin 3) (b : TrineLevel) :
    ∃ a : RelHomotopyGroup (Fin 1) ⟨trinePair, b⟩,
      RelHomotopyGroup.hurewicz intCoeffs 1 a = trineDiscClasses i := by
  let L : Set TrineProduct := {p | trineMomentCoordinates p = 0}
  have hL : IsPathConnected L := isPathConnected_iff_pathConnectedSpace.2
    (inferInstance : PathConnectedSpace TrineLevel)
  let e := diskBoundaryPairIsoCube.{0} 2
  let g : cubeBoundaryPair.{0} 2 ⟶ trinePair := e.inv ≫ trineDiscPairMaps i
  let c : SingularCube (TopCat.of TrineProduct) 2 :=
    (TopPair.Hom.fst g).hom.comp ⟨ULift.up, continuous_uliftUp⟩
  have hc : Set.MapsTo c (Cube.boundary (Fin 2)) (Set.range trinePair.map) := by
    intro z hz
    let w : (cubeBoundaryPair.{0} 2).snd := ⟨ULift.up z, hz⟩
    exact ⟨TopPair.Hom.snd g w, TopPair.Hom.w_apply g w⟩
  have hg : cubeBoundaryPairHom c hc = g := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro z
    exact cubeBoundaryPairHom_fst_apply (P := trinePair) c hc z
  let gen := (singularHomologyDiskBoundaryPairIso intCoeffs 2).inv (1 : ℤ)
  let x := TopPair.singularHomologyMap e.hom intCoeffs 2 gen
  obtain ⟨a, ha⟩ := RelHomotopyGroup.exists_hurewicz_apply_one_eq_singularHomologyMap
    (B := L) (n := 0) b hL c hc x
  change (RelHomotopyGroup.hurewicz intCoeffs 1 a).hom (1 : ℤ) =
    TopPair.singularHomologyMap (cubeBoundaryPairHom c hc) intCoeffs 2 x at ha
  have ha' := ha.trans
    (congrArg (fun k : cubeBoundaryPair.{0} 2 ⟶ trinePair =>
      TopPair.singularHomologyMap k intCoeffs 2 x) hg)
  refine ⟨a, ModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩
  change (RelHomotopyGroup.hurewicz intCoeffs 1 a).hom (1 : ℤ) = _
  rw [ha', trineDiscClasses_eq_diskGenerator]
  change TopPair.singularHomologyMap g intCoeffs 2
      (TopPair.singularHomologyMap e.hom intCoeffs 2 gen) =
    TopPair.singularHomologyMap (trineDiscPairMaps i) intCoeffs 2 gen
  rw [← ModuleCat.comp_apply, ← TopPair.singularHomologyMap_comp]
  simp only [g, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

private def rotateTriple {T : Type*} (p : T × T × T) : T × T × T :=
  (p.2.2, p.1, p.2.1)

/-- The disc with constant factor in position `i`, in Riemann-sphere coordinates. -/
def rotatedTrineDisc (i : Fin 3) (z : ℂ) : RiemannTrineProduct :=
  (rotateTriple^[i.val]) (trineDisc z)

/-- The ambient part of the relative pair map is the corresponding rotated holomorphic disc,
read in round-sphere coordinates. -/
theorem trineDiscPairMaps_fst_apply (i : Fin 3) (z : TopCat.disk.{0} 2) :
    let p := rotatedTrineDisc i (Complex.orthonormalBasisOneI.repr.symm z.down.val)
    TopPair.Hom.fst (trineDiscPairMaps i) z =
      (OnePoint.homeomorphSphere p.1, OnePoint.homeomorphSphere p.2.1,
        OnePoint.homeomorphSphere p.2.2) := by
  fin_cases i <;> rfl

local notation "Iℂ" => 𝓘(ℂ, ℂ)
local notation "Iℂ₃" => ModelWithCorners.prod Iℂ (ModelWithCorners.prod Iℂ Iℂ)

private theorem mdifferentiable_rotateTriple :
    MDifferentiable Iℂ₃ Iℂ₃ (rotateTriple : RiemannTrineProduct → RiemannTrineProduct) :=
  mdifferentiable_snd.snd.prodMk (mdifferentiable_fst.prodMk mdifferentiable_snd.fst)

/-- All three rotated model discs are holomorphic. -/
theorem mdifferentiable_rotatedTrineDisc (i : Fin 3) :
    MDifferentiable Iℂ Iℂ₃ (rotatedTrineDisc i) := by
  have h (n : ℕ) : MDifferentiable Iℂ Iℂ₃
      (fun z ↦ (rotateTriple^[n]) (trineDisc z)) := by
    induction n with
    | zero => exact mdifferentiable_trineDisc
    | succ n ih =>
        have heq : (fun z : ℂ ↦ (rotateTriple^[n + 1]) (trineDisc z)) =
            rotateTriple ∘ fun z : ℂ ↦ (rotateTriple^[n]) (trineDisc z) := by
          funext z
          exact Function.iterate_succ_apply' rotateTriple n (trineDisc z)
        rw [heq]
        exact mdifferentiable_rotateTriple.comp ih
  exact h i.val

local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "Iℝ₃" => ModelWithCorners.prod Iℝ (ModelWithCorners.prod Iℝ Iℝ)

private theorem mdifferentiable_rotateTriple_real :
    MDifferentiable Iℝ₃ Iℝ₃ (rotateTriple : RiemannTrineProduct → RiemannTrineProduct) :=
  mdifferentiable_snd.snd.prodMk (mdifferentiable_fst.prodMk mdifferentiable_snd.fst)

private theorem mfderiv_rotateTriple_apply (p : RiemannTrineProduct)
    (v : TangentSpace Iℝ₃ p) :
    mfderiv Iℝ₃ Iℝ₃ rotateTriple p v = rotateTriple v := by
  let J := ModelWithCorners.prod Iℝ Iℝ
  have hs : MDifferentiableAt Iℝ₃ J Prod.snd p := mdifferentiableAt_snd
  have h₁ : MDifferentiableAt Iℝ₃ Iℝ Prod.fst p := mdifferentiableAt_fst
  have h₂ : MDifferentiableAt Iℝ₃ Iℝ (Prod.fst ∘ Prod.snd) p :=
    mdifferentiableAt_fst.comp p hs
  have h₃ : MDifferentiableAt Iℝ₃ Iℝ (Prod.snd ∘ Prod.snd) p :=
    mdifferentiableAt_snd.comp p hs
  change mfderiv Iℝ₃ Iℝ₃
    (fun q ↦ ((Prod.snd ∘ Prod.snd) q, Prod.fst q, (Prod.fst ∘ Prod.snd) q)) p v =
      rotateTriple v
  rw [mfderiv_prodMk h₃ (h₁.prodMk h₂), mfderiv_prodMk h₁ h₂,
    mfderiv_comp p mdifferentiableAt_fst hs, mfderiv_comp p mdifferentiableAt_snd hs]
  simp only [mfderiv_fst, mfderiv_snd]
  rfl

private theorem eval₂_trineRiemannForm (p : RiemannTrineProduct) (v w : TangentSpace Iℝ₃ p) :
    let sphereForm : SmoothTwoForm Iℝ (OnePoint ℂ) := (4 * Real.pi) • OnePoint.fubiniStudyForm
    SmoothBundleForm.eval₂ trineRiemannForm p v w =
      SmoothBundleForm.eval₂ sphereForm p.1 v.1 w.1 +
        (SmoothBundleForm.eval₂ sphereForm p.2.1 v.2.1 w.2.1 +
          SmoothBundleForm.eval₂ sphereForm p.2.2 v.2.2 w.2.2) := by
  simp only [trineRiemannForm, SmoothTwoForm.eval₂_prod,
    Manifold.tangentSpaceProdEquiv_apply]

private theorem mpullback_rotateTriple_trineRiemannForm :
    mpullback Iℝ₃ Iℝ₃ rotateTriple trineRiemannForm.val = trineRiemannForm.val := by
  funext p
  ext v
  have hv : v = ![v 0, v 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hv, mpullback_apply_pair]
  let w (j : Fin 2) := mfderiv Iℝ₃ Iℝ₃ rotateTriple p (v j)
  change trineRiemannForm.val (rotateTriple p) ![w 0, w 1] =
    trineRiemannForm.val p ![v 0, v 1]
  rw [← SmoothBundleForm.eval₂_apply trineRiemannForm (rotateTriple p) (w 0) (w 1),
    ← SmoothBundleForm.eval₂_apply trineRiemannForm p (v 0) (v 1)]
  rw [show w 0 = rotateTriple (v 0) from mfderiv_rotateTriple_apply p (v 0),
    show w 1 = rotateTriple (v 1) from mfderiv_rotateTriple_apply p (v 1)]
  rw [eval₂_trineRiemannForm (rotateTriple p) (rotateTriple (v 0)) (rotateTriple (v 1)),
    eval₂_trineRiemannForm p (v 0) (v 1)]
  dsimp only [rotateTriple]
  ac_rfl

private theorem mdifferentiable_trineDisc_real : MDifferentiable Iℝ Iℝ₃ trineDisc := by
  have hC : Differentiable ℂ (fun z : ℂ ↦ trineDiscScale * z) :=
    differentiable_id.const_mul trineDiscScale
  have h : MDifferentiable Iℝ Iℝ (fun z : ℂ ↦ trineDiscScale * z) :=
    (hC.restrictScalars ℝ).mdifferentiable
  have hc : ContMDiff Iℝ Iℝ ω ((↑) : ℂ → OnePoint ℂ) := by
    simpa using (OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ
  have hcoe := hc.mdifferentiable (by simp)
  exact mdifferentiable_const.prodMk ((hcoe.comp h).prodMk (hcoe.comp h.neg))

/-- Every one of the three rotated holomorphic discs has area `2π`. -/
theorem area_rotatedTrineDisc (i : Fin 3) :
    ∫ z in closedBall (0 : ℂ) 1,
      mpullback Iℝ Iℝ₃ (rotatedTrineDisc i) trineRiemannForm.val z
      ![((1 : ℂ) : TangentSpace Iℝ z), (Complex.I : TangentSpace Iℝ z)] = 2 * Real.pi := by
  have h (n : ℕ) :
      MDifferentiable Iℝ Iℝ₃ ((rotateTriple^[n]) ∘ trineDisc) ∧
        mpullback Iℝ Iℝ₃ ((rotateTriple^[n]) ∘ trineDisc) trineRiemannForm.val =
          mpullback Iℝ Iℝ₃ trineDisc trineRiemannForm.val := by
    induction n with
    | zero => exact ⟨mdifferentiable_trineDisc_real, rfl⟩
    | succ n ih =>
        rw [Function.iterate_succ', Function.comp_assoc]
        exact ⟨mdifferentiable_rotateTriple_real.comp ih.1,
          by rw [mpullback_comp ih.1 mdifferentiable_rotateTriple_real,
            mpullback_rotateTriple_trineRiemannForm, ih.2]⟩
  change (∫ z in closedBall (0 : ℂ) 1,
      mpullback Iℝ Iℝ₃ ((rotateTriple^[i.val]) ∘ trineDisc) trineRiemannForm.val z
      ![((1 : ℂ) : TangentSpace Iℝ z), (Complex.I : TangentSpace Iℝ z)]) = _
  rw [(h i.val).2]
  exact area_trineDisc

end JainFirst
