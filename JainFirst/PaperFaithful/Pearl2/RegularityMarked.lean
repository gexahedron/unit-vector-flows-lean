module

public import JainFirst.PaperFaithful.Pearl2.RegularityEvaluation
public import JainFirst.DiscMaslovOrientation
import all JainFirst.PaperFaithful.Pearl2.RegularityEvaluation
import all JainFirst.PaperFaithful.Pearl.Evaluation
import all JainFirst.Floer.V2.TriangleSweep
import all JainFirst.DiscMaslov
import all JainFirst.TrineRelativeDisc
import all JainFirst.TrineLagrangian
import all Mathlib.Topology.Category.TopPair
import all JainFirst.J0MarkedSourceSlice
import all JainFirst.Floer.Disc

/-!
# The actual two-marked triangle fibre and its second-mark parameter

The unique normalized one-marked representative identifies the actual
two-marked quotient over the first evaluation point with the source boundary
minus the first mark. This is an exhaustive equivalence of actual quotient
orbits, and second evaluation is the actual boundary map of that representative.

The circle boundary map extends second evaluation over the omitted coincident
mark. No compactification topology or native stable-map identification is
asserted by the set-theoretic equivalence.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Complex Function Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology
open scoped unitInterval

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- AD03, adaptation. The fixed first source mark on the actual closed disc. -/
def triangleFirstMark : discBoundary := ⟨1, by simp [discBoundary]⟩

/-- AD03, adaptation. The allowed second source marks, distinct from the first. -/
abbrev TriangleSecondMark := {w : discBoundary // w ≠ triangleFirstMark}

/-- AD03, adaptation. The actual two-marked classwise J0 quotient over the first
boundary evaluation point. Its representatives retain two distinct source marks. -/
abbrev TriangleTwoMarkedFibre (i : Fin 3) (p : triangle) :=
  {q : DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i) //
    DiscModuli.eval 0 q = p}

/-- AD03, adaptation. In every other Maslov-two integral class the actual two-marked
J0 fibre is empty. The statement concerns the actual quotient and its relative class. -/
theorem isEmpty_triangleTwoMarkedFibre_of_not_basis
    (B : IntegralTrineRelativeSecondHomology) (hμ : trineRelativeMaslov B = 2)
    (hB : ∀ i : Fin 3, B ≠ trineDiagonalBasis i) (p : triangle) :
    IsEmpty {q : DiscModuli (L := triangle) triangleProductStructure 2 B //
      DiscModuli.eval 0 q = p} := by
  constructor
  intro q
  obtain ⟨u, -⟩ := Quotient.exists_rep q.val
  obtain ⟨i, hi⟩ := triangle_product_maslovTwo_support u.map (u.class_eq.symm ▸ hμ)
  exact hB i (u.class_eq.symm.trans hi)

/-- AD03, adaptation. Choose a normalized actual representative of the unique
one-marked diagonal-class disc orbit through the actual triangle point. -/
def triangleNormalizedDisc (i : Fin 3) (p : triangle) :
    MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i) :=
  (exists_normalized_triangleEvaluationFiberRepresentative i
    (triangleClassFibreUnique i p).default).choose

/-- AD03, adaptation. The chosen actual representative has mark one and collision zero. -/
theorem triangleNormalizedDisc_normalized (i : Fin 3) (p : triangle) :
    TriangleMarkedNormalized i (triangleNormalizedDisc i p) :=
  (exists_normalized_triangleEvaluationFiberRepresentative i
    (triangleClassFibreUnique i p).default).choose_spec.1

/-- AD03, adaptation. The chosen source mark is exactly one, as a boundary point. -/
theorem triangleNormalizedDisc_firstMark (i : Fin 3) (p : triangle) :
    (triangleNormalizedDisc i p).mark 0 = triangleFirstMark :=
  Subtype.ext (triangleNormalizedDisc_normalized i p).1

/-- AD03, adaptation. The chosen actual representative evaluates to the specified
boundary point, with no auxiliary point or free cycle. -/
theorem triangleNormalizedDisc_evaluation (i : Fin 3) (p : triangle) :
    (triangleNormalizedDisc i p).map.val.eval triangleFirstMark = p := by
  have h : (triangleNormalizedDisc i p).map.val.eval
      ((triangleNormalizedDisc i p).mark 0) = p :=
    (exists_normalized_triangleEvaluationFiberRepresentative i
      (triangleClassFibreUnique i p).default).choose_spec.2.2
  rwa [triangleNormalizedDisc_firstMark] at h

private def firstMarkedDisc {i : Fin 3}
    (u : MarkedDisc (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i)) :
    MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i) where
  map := u.map
  class_eq := u.class_eq
  mark := ⟨fun _ ↦ u.mark 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩

private def secondMarkEmbedding (w : TriangleSecondMark) : Fin 2 ↪ discBoundary where
  toFun := ![triangleFirstMark, w.val]
  inj' a b hab := by
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (w.property hab.symm)
    · exact False.elim (w.property hab)
    · rfl

/-- AD03, adaptation. The actual normalized two-marked J0 representative with
the specified distinct second boundary mark. -/
def triangleTwoMarkedDisc (i : Fin 3) (p : triangle) (w : TriangleSecondMark) :
    MarkedDisc (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i) where
  map := (triangleNormalizedDisc i p).map
  class_eq := (triangleNormalizedDisc i p).class_eq
  mark := secondMarkEmbedding w

/-- AD03, adaptation. The actual two-marked quotient orbit associated to a second mark. -/
def triangleTwoMarkedOrbit (i : Fin 3) (p : triangle) (w : TriangleSecondMark) :
    TriangleTwoMarkedFibre i p :=
  ⟨Quotient.mk _ (triangleTwoMarkedDisc i p w), triangleNormalizedDisc_evaluation i p⟩

private theorem normalized_preserving_automorphism_eqOn_id (i : Fin 3) (p : triangle)
    (f : DiscAutomorphism)
    (hmap : EqOn (triangleNormalizedDisc i p).map.val
      ((triangleNormalizedDisc i p).map.val ∘ f.toFun) closedDisc)
    (hmark : f.toFun 1 = 1) : EqOn f.toFun id closedDisc := by
  have hn := (triangleNormalizedDisc_normalized i p).2
  have hz : 0 ∈ (triangleNormalizedDisc i p).map.val.triangleDiagonalPoints i :=
    hn.symm ▸ mem_singleton 0
  have hfz : f.toFun 0 ∈
      (triangleNormalizedDisc i p).map.val.triangleDiagonalPoints i := by
    refine ⟨f.interior hz.1, ?_⟩
    have he := congrArg (trineDiagonalProjection i) (hmap (ball_subset_closedBall hz.1))
    exact (congrArg Prod.fst he).symm.trans (hz.2.trans (congrArg Prod.snd he))
  have hf0 : f.toFun 0 = 0 := by simpa only [hn, mem_singleton_iff] using hfz
  exact f.eqOn_id_of_fixes_zero_one hf0 hmark

/-- AD03, adaptation. Distinct second source marks give distinct actual two-marked
quotient orbits. The normalized map has no residual source automorphism. -/
theorem triangleTwoMarkedOrbit_injective (i : Fin 3) (p : triangle) :
    Injective (triangleTwoMarkedOrbit i p) := by
  intro w v h
  have hq := congrArg Subtype.val h
  obtain ⟨f, hmap, hmark⟩ := Quotient.exact hq
  have hf1 : f.toFun 1 = 1 := hmark 0
  have hid := normalized_preserving_automorphism_eqOn_id i p f hmap hf1
  have hsecond := hmark 1
  change f.toFun w.val = (v.val : ℂ) at hsecond
  rw [hid (sphere_subset_closedBall w.val.property)] at hsecond
  exact Subtype.ext (Subtype.ext hsecond)

/-- AD03, adaptation. Every actual two-marked J0 orbit over the first evaluation
point has the normalized representative with one of the distinct second marks. -/
theorem triangleTwoMarkedOrbit_surjective (i : Fin 3) (p : triangle) :
    Surjective (triangleTwoMarkedOrbit i p) := by
  rintro ⟨q, hq⟩
  obtain ⟨u, rfl⟩ := Quotient.exists_rep q
  let a := firstMarkedDisc u
  have heval : a.map.val.eval (a.mark 0) = p := hq
  have hcanonical :
      (Quotient.mk _ a : DiscModuli (L := triangle) triangleProductStructure 1
        (trineDiagonalBasis i)) = Quotient.mk _ (triangleNormalizedDisc i p) := by
    apply (triangleClassEvaluation_bijective i).1
    change a.map.val.eval (a.mark 0) =
      (triangleNormalizedDisc i p).map.val.eval ((triangleNormalizedDisc i p).mark 0)
    rw [triangleNormalizedDisc_firstMark, triangleNormalizedDisc_evaluation]
    exact heval
  obtain ⟨f, hmap, hmark⟩ := Quotient.exact hcanonical
  let w : discBoundary := ⟨f.toFun (u.mark 1), f.boundary (u.mark 1).property⟩
  have hw : w ≠ triangleFirstMark := by
    intro h
    have hsecond : f.toFun (u.mark 1) = 1 := congrArg Subtype.val h
    have hfirst : f.toFun (u.mark 0) = 1 :=
      (hmark 0).trans (triangleNormalizedDisc_normalized i p).1
    have hsame := congrArg f.invFun (hsecond.trans hfirst.symm)
    rw [f.inverse.1 (sphere_subset_closedBall (u.mark 1).property),
      f.inverse.1 (sphere_subset_closedBall (u.mark 0).property)] at hsame
    have hindices := u.mark.injective (Subtype.ext hsame)
    exact (by decide : (1 : Fin 2) ≠ 0) hindices
  let w' : TriangleSecondMark := ⟨w, hw⟩
  have hrep : u.Reparametrized (triangleTwoMarkedDisc i p w') := by
    refine ⟨f, hmap, fun j ↦ ?_⟩
    fin_cases j
    · exact (hmark 0).trans (triangleNormalizedDisc_normalized i p).1
    · rfl
  exact ⟨w', Subtype.ext (Quotient.sound hrep).symm⟩

/-- AD03, adaptation. The actual two-marked J0 quotient over first evaluation p is
exhaustively equivalent to its distinct second source marks. -/
def triangleTwoMarkedFibreEquiv (i : Fin 3) (p : triangle) :
    TriangleTwoMarkedFibre i p ≃ TriangleSecondMark :=
  (Equiv.ofBijective (triangleTwoMarkedOrbit i p)
    ⟨triangleTwoMarkedOrbit_injective i p, triangleTwoMarkedOrbit_surjective i p⟩).symm

/-- AD03, adaptation. The exhaustive quotient equivalence returns the actual second
mark of the normalized representative used to construct an orbit. -/
@[simp] theorem triangleTwoMarkedFibreEquiv_orbit (i : Fin 3) (p : triangle)
    (w : TriangleSecondMark) :
    triangleTwoMarkedFibreEquiv i p (triangleTwoMarkedOrbit i p w) = w :=
  (Equiv.ofBijective (triangleTwoMarkedOrbit i p)
    ⟨triangleTwoMarkedOrbit_injective i p,
      triangleTwoMarkedOrbit_surjective i p⟩).symm_apply_apply w

/-- AD03, adaptation. Under the exhaustive parameterization, second evaluation is
the actual boundary evaluation of the chosen normalized J0 disc. -/
theorem triangleTwoMarked_secondEvaluation (i : Fin 3) (p : triangle)
    (w : TriangleSecondMark) :
    DiscModuli.eval 1 (triangleTwoMarkedOrbit i p w).val =
      (triangleNormalizedDisc i p).map.val.eval w.val := by rfl

/-- AD03, adaptation. The full boundary circle of an actual triangle disc, as a
continuous map into the actual boundary label. The source orientation is the
complex-oriented forward circuit, transported through the standard source circle. -/
def triangleDiscBoundaryCircleMap (u : Disc triangleModel triangle) :
    TopCat.of Circle ⟶ TopCat.of TrineLevel :=
  sphereOneIsoCircleUnlifted.inv ≫ TopPair.Hom.snd u.pairMap

/-- AD03, adaptation. The circle map is the literal boundary evaluation of the
actual disc, including the first source mark. -/
theorem triangleDiscBoundaryCircleMap_apply (u : Disc triangleModel triangle) (w : Circle) :
    triangleDiscBoundaryCircleMap u w = u.eval w := by
  apply Subtype.ext
  change u (diskComplexParameter
    (TopCat.diskBoundaryInclusion 2 (sphereOneIsoCircleUnlifted.inv w))) = u w
  rw [diskComplexParameter_boundary_eq_circle, Iso.inv_hom_id_apply]

/-- AD03, adaptation. Agreement on the actual closed source gives equality of the
actual full-circle evaluation maps; encodings outside that source play no role. -/
theorem triangleDiscBoundaryCircleMap_congr (u v : Disc triangleModel triangle)
    (h : EqOn u v closedDisc) :
    triangleDiscBoundaryCircleMap u = triangleDiscBoundaryCircleMap v := by
  apply TopCat.ext
  intro w
  rw [triangleDiscBoundaryCircleMap_apply, triangleDiscBoundaryCircleMap_apply]
  exact Subtype.ext (h (sphere_subset_closedBall w.property))

/-- AD03, adaptation. Every normalized actual representative of the same class
through p has the identical full-circle evaluation map. The actual pushforward
therefore does not depend on the normalized representative selected by choice. -/
theorem triangleNormalizedDisc_boundaryCircle_unique (i : Fin 3) (p : triangle)
    (u : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i))
    (hu : TriangleMarkedNormalized i u) (hp : u.map.val.eval (u.mark 0) = p) :
    triangleDiscBoundaryCircleMap u.map.val =
      triangleDiscBoundaryCircleMap (triangleNormalizedDisc i p).map.val := by
  apply triangleDiscBoundaryCircleMap_congr
  apply triangleNormalized_eqOn_of_evaluation_eq i u (triangleNormalizedDisc i p)
    hu (triangleNormalizedDisc_normalized i p)
  rw [triangleNormalizedDisc_firstMark, triangleNormalizedDisc_evaluation]
  exact hp

/-- AD03, adaptation. The full circle evaluation map extends the actual second
evaluation on every two-marked quotient orbit over the fixed first evaluation point. -/
theorem triangleTwoMarked_secondEvaluation_eq_circle (i : Fin 3) (p : triangle)
    (q : TriangleTwoMarkedFibre i p) :
    DiscModuli.eval 1 q.val =
      triangleDiscBoundaryCircleMap (triangleNormalizedDisc i p).map.val
        (triangleTwoMarkedFibreEquiv i p q).val := by
  obtain ⟨w, rfl⟩ := triangleTwoMarkedOrbit_surjective i p q
  rw [triangleTwoMarkedFibreEquiv_orbit, triangleTwoMarked_secondEvaluation,
    triangleDiscBoundaryCircleMap_apply]

/-- LI04/AD03, adaptation. Traverse the actual second evaluation once around the
source boundary. The two ends agree at the fixed first evaluation point. -/
def triangleSecondEvaluationLoop (i : Fin 3) (p : triangle) :
    Path (triangleDiscBoundaryCircleMap (triangleNormalizedDisc i p).map.val 1)
      (triangleDiscBoundaryCircleMap (triangleNormalizedDisc i p).map.val 1) :=
  Circle.expLoop.map (triangleDiscBoundaryCircleMap
    (triangleNormalizedDisc i p).map.val).hom.continuous

/-- LI04/AD03, adaptation. Both ends of the actual second-evaluation traversal
are the specified actual first evaluation point. -/
theorem triangleSecondEvaluationLoop_basepoint (i : Fin 3) (p : triangle) :
    triangleDiscBoundaryCircleMap (triangleNormalizedDisc i p).map.val 1 = p := by
  rw [triangleDiscBoundaryCircleMap_apply]
  exact triangleNormalizedDisc_evaluation i p

/-- LI04/AD03, adaptation. Every interior point of the traversal is the actual
second evaluation of a genuine two-marked quotient orbit with distinct marks. -/
theorem triangleSecondEvaluationLoop_interior (i : Fin 3) (p : triangle)
    (t : I) (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) :
    ∃ w : TriangleSecondMark,
      triangleSecondEvaluationLoop i p t =
        DiscModuli.eval 1 (triangleTwoMarkedOrbit i p w).val := by
  have ht : Circle.expLoop t ≠ triangleFirstMark := by
    intro h
    rw [Circle.expLoop_apply] at h
    change Circle.exp (2 * Real.pi * (t : ℝ)) = 1 at h
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h
    have htn : (t : ℝ) = (n : ℝ) :=
      mul_left_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (hn.trans (mul_comm _ _))
    rw [htn] at ht₀ ht₁
    have hn₀ : (0 : ℤ) < n := by exact_mod_cast ht₀
    have hn₁ : n < (1 : ℤ) := by exact_mod_cast ht₁
    omega
  refine ⟨⟨Circle.expLoop t, ht⟩, ?_⟩
  rw [triangleTwoMarked_secondEvaluation]
  exact triangleDiscBoundaryCircleMap_apply _ _

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- LI04/AD03, adaptation. Naturality identifies the genuine integral pushforward of
the actual boundary-circle circuit with the boundary of the actual relative disc class.
The identity retains torsion and has the complex-oriented sign. -/
theorem triangleDiscBoundaryCircleMap_pushforward (u : Disc triangleModel triangle) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ).map
        (triangleDiscBoundaryCircleMap u)
        (loopSingularHomologyClass (X := TopCat.of Circle) Circle.expLoop) =
      (trinePair.singularHomologyδ Zₘ 2 1).hom u.relClass := by
  let f : diskBoundaryPair.{0} 2 ⟶ trinePair := u.pairMap
  have hn := ConcreteCategory.congr_hom
    (TopPair.singularHomologyδ_naturality Zₘ f 2 1 (by simp))
      complexOrientedDiskClass
  change ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ).map (TopPair.Hom.snd f)
      (((diskBoundaryPair 2).singularHomologyδ Zₘ 2 1).hom complexOrientedDiskClass) =
    (trinePair.singularHomologyδ Zₘ 2 1).hom u.relClass at hn
  rw [singularHomologyδ_complexOrientedDiskClass, diskBoundaryCircuit_def] at hn
  have hmap : triangleDiscBoundaryCircleMap u =
      sphereOneIsoCircleUnlifted.inv ≫ TopPair.Hom.snd f := rfl
  rw [hmap, Functor.map_comp, ModuleCat.comp_apply]
  exact hn

/-- LI04/AD03, adaptation. The genuine singular class of the actual traversal,
whose two ends evaluate to p, is the integral boundary of its actual disc class. -/
theorem triangleSecondEvaluationLoop_homology (i : Fin 3) (p : triangle) :
    loopSingularHomologyClass (X := TopCat.of TrineLevel) (triangleSecondEvaluationLoop i p) =
      (trinePair.singularHomologyδ Zₘ 2 1).hom (triangleNormalizedDisc i p).map.val.relClass := by
  simpa only [map_loopSingularHomologyClass, triangleSecondEvaluationLoop] using
    triangleDiscBoundaryCircleMap_pushforward (triangleNormalizedDisc i p).map.val

/-- LI04/AD03, adaptation. The actual mod-two cycle is the genuine singular-homology
pushforward of the full source circle extending the actual second evaluation. -/
def triangleSecondEvaluationCycle (i : Fin 3) (p : triangle) : TrineModTwoH₁ :=
  V2.triangleHomologyReduction
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ).map
      (triangleDiscBoundaryCircleMap (triangleNormalizedDisc i p).map.val)
      (loopSingularHomologyClass (X := TopCat.of Circle) Circle.expLoop))

/-- LI04/AD03, adaptation. The genuine circle pushforward is the actual prescribed
mod-two boundary of the diagonal class, without a cycle-comparison hypothesis. -/
theorem triangleSecondEvaluationCycle_eq_boundary (i : Fin 3) (p : triangle) :
    triangleSecondEvaluationCycle i p = trineDiscBoundaryModTwo i := by
  rw [triangleSecondEvaluationCycle, triangleDiscBoundaryCircleMap_pushforward]
  exact V2.triangleDiscBoundary_eq (triangleNormalizedDisc i p).map.val
    (triangleNormalizedDisc i p).class_eq

/-- LI04/AD03, adaptation. Retain the actual integral relative class in the circle
pushforwards. Classification supplies zero outside the three diagonal classes. -/
def triangleClasswiseSecondEvaluationCycle (p : triangle)
    (B : IntegralTrineRelativeSecondHomology) : TrineModTwoH₁ := by
  classical
  exact ∑ i : Fin 3, if B = trineDiagonalBasis i then
    triangleSecondEvaluationCycle i p else 0

/-- LI04/AD03, adaptation. The genuine source-circle pushforward extending the actual
two-marked J0 quotient evaluation satisfies the exact marked-cycle comparison.
This does not identify it with a separately constructed native pearl incidence cycle. -/
theorem triangleMarkedCycleComparison_secondEvaluationCycle (p : triangle) :
    Pearl.TriangleMarkedCycleComparison (triangleClasswiseSecondEvaluationCycle p) p := by
  classical
  intro B
  change (∑ i : Fin 3, if B = trineDiagonalBasis i then
    triangleSecondEvaluationCycle i p else 0) = _
  simp_rw [triangleSecondEvaluationCycle_eq_boundary, triangleSweepClass_eq_boundary]

/-- LI04/AD03, adaptation. The genuine full-circle pushforward agrees with the sum
of the actual finite-disc orbit boundaries, retaining every integral relative class. -/
theorem triangleBoundaryCycle_eq_secondEvaluationCycle (p : triangle)
    (B : IntegralTrineRelativeSecondHomology) :
    triangleBoundaryCycle p B = triangleClasswiseSecondEvaluationCycle p B :=
  (triangleMarkedCycleComparison_boundaryCycle p B).trans
    (triangleMarkedCycleComparison_secondEvaluationCycle p B).symm

end JainFirst.PaperFaithful.Pearl2
