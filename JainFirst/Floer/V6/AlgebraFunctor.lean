module

public import JainFirst.Floer.V6.SourceClasses
import all JainFirst.Floer.V5.Cards.AlgebraCountEquations
import all JainFirst.Floer.V5.Cards.AlgebraSourceCoefficients
import all JainFirst.Floer.V6.Counts
import all JainFirst.Floer.V6.Coefficients
import all JainFirst.Floer.ModuliCount
import all JainFirst.FloerCountData
import all JainFirst.Floer.V3.MixedCounts

/-!
# The V6 own-count functor from the existing V5 algebra

Only the basis and its class labels change. The generator-independent constructor
proves all functor equations and fixes all four count blocks. Source weights, parity,
source boundary, positive mixed Stasheff and scalar squares remain explicit premises.
No unit conclusion is inferred from the module equations.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace JainFirst.Floer.V6

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : DoubleTilt E} (D : Geometry G g)
  (P : CountPresentation D) (fR : RigidFiniteness D P)
  [∀ X Y, Fintype (D.Generators X Y)]
  {R : Type} [CommRing R] [CharP R 2] [Algebra K R]
  (w : CountClass (G := G) (g := g) →+ Additive Kˣ)
  (wR : CountClass (G := G) (g := g) →+ Additive Rˣ)

omit [∀ X Y, Fintype (D.Generators X Y)] in
private theorem sourceCounts_specialization
    (hweights : ∀ n (X : Fin (n + 2) → V2.Label)
      (x : ∀ i : Fin (n + 1), D.Generators (some (X i.castSucc)) (some (X i.succ)))
      (z : D.Generators (some (X 0)) (some (X (Fin.last (n + 1)))))
      (u : P.rigid n (some ∘ X) x z),
      Additive.toMul (wR (P.relClass n (some ∘ X) x z u)) =
        Units.map (algebraMap K R).toMonoidHom
          (Additive.toMul (w (P.relClass n (some ∘ X) x z u))))
    (n : ℕ) (X : Fin (n + 1) → V2.Label)
    (x : ∀ i : Fin n, D.Generators (some (X i.castSucc)) (some (X i.succ)))
    (z : D.Generators (some (X 0)) (some (X (Fin.last n)))) :
    algebraMap K R ((sourceCounts D P fR w).coeff n X x z) =
      (ringCounts D P fR wR).coeff n (some ∘ X) x z := by
  cases n with
  | zero =>
    change algebraMap K R (V3.ringWeightSpecialization w 0) =
      V3.ringWeightSpecialization wR 0
    simp only [map_zero]
  | succ n =>
    let := fR n (some ∘ X) x z
    let := Fintype.ofFinite (P.rigid n (some ∘ X) x z)
    change algebraMap K R (V3.ringWeightSpecialization w
      (modTwoClassCount (P.relClass n (some ∘ X) x z))) =
        V3.ringWeightSpecialization wR (modTwoClassCount (P.relClass n (some ∘ X) x z))
    unfold modTwoClassCount
    simp only [map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [V3.ringWeightSpecialization, AddMonoidAlgebra.liftNCRingHom_single,
      map_one, one_mul]
    exact (congrArg (fun a : Rˣ ↦ a.val) (hweights n X x z u)).symm

private theorem sourceCoefficientCompatibility_of_weights
    (hweights : ∀ n (X : Fin (n + 2) → V2.Label)
      (x : ∀ i : Fin (n + 1), D.Generators (some (X i.castSucc)) (some (X i.succ)))
      (z : D.Generators (some (X 0)) (some (X (Fin.last (n + 1)))))
      (u : P.rigid n (some ∘ X) x z),
      Additive.toMul (wR (P.relClass n (some ∘ X) x z u)) =
        Units.map (algebraMap K R).toMonoidHom
          (Additive.toMul (w (P.relClass n (some ∘ X) x z u))))
    (hdegree : CountParity D P fR) (hboundary : SourceBoundary D P fR w) :
    V5.AlgebraFunctor.SourceCoefficientCompatibility D.Generators D.degree
      (ringCounts D P fR wR) some (sourceCategory D P fR w hdegree hboundary) := by
  intro n _ X x z
  change algebraMap K R ((sourceCounts D P fR w).operations
    (fun X Y ↦ D.degree (some X) (some Y)) n X (fun i ↦ Finsupp.single (x i) 1) z) = _
  rw [FloerCountData.operations_on_generators, FloerCountData.generatorValue_apply]
  exact sourceCounts_specialization D P fR w wR hweights n X x z

/-- Construct the V6 own-count functor from source weight compatibility and honest equations.
The source weight clause is only required on the classes of counted source configurations. -/
theorem exists_ownCountFunctor_of_sourceWeights
    (hweights : ∀ n (X : Fin (n + 2) → V2.Label)
      (x : ∀ i : Fin (n + 1), D.Generators (some (X i.castSucc)) (some (X i.succ)))
      (z : D.Generators (some (X 0)) (some (X (Fin.last (n + 1)))))
      (u : P.rigid n (some ∘ X) x z),
      Additive.toMul (wR (P.relClass n (some ∘ X) x z u)) =
        Units.map (algebraMap K R).toMonoidHom
          (Additive.toMul (w (P.relClass n (some ∘ X) x z u))))
    (hdegree : CountParity D P fR) (hboundary : SourceBoundary D P fR w)
    (potential : R) (hsquare : ∀ X, MixedScalarSquare D P fR wR X potential)
    (hpositive : MixedPositiveStasheff D P fR wR) :
    let C := sourceCategory D P fR w hdegree hboundary
    ∃ (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := K)
        (w := potential)).toAInfinity)
      (hobj : ∀ X, F.obj X = ownMixedObjects D P fR wR potential hsquare X),
      OwnCountComponents D P fR wR potential hsquare C F hobj := by
  have hparity := FloerCountData.respectsParity_map (classCounts D P fR)
    (V3.ringWeightSpecialization wR) hdegree
  obtain ⟨F, hobj, hown, _⟩ :=
    V5.AlgebraFunctor.exists_ownCountFunctor_of_honestEquations D.Generators D.degree
      (ringCounts D P fR wR) none some potential hsquare
      (sourceCategory D P fR w hdegree hboundary) hparity
      (sourceCoefficientCompatibility_of_weights D P fR w wR hweights hdegree hboundary)
      hpositive
  exact ⟨F, hobj, hown⟩

/-- Native source classes and pinned coefficients discharge source compatibility.
Every analytic and boundary premise remains explicit. -/
theorem exists_ownCountFunctor_of_pinnedWeights
    (roots : Dart E → Kˣ)
    (ν : CountClass (G := G) (g := g) →+ (Dart E → ℤ))
    (wC : CountClass (G := G) (g := g) →+
      Additive (EquatorJacobian.Completion roots)ˣ)
    (H : V5_1.InteriorHamiltonians (E := E))
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (flow : V5.FlowData (V := V) (E := E))
    (hnative : NativeCounts D H φ flow P) (hpinned : PinnedWeights G g roots w ν wC)
    (hd : CountParity D P fR) (hb : SourceBoundary D P fR w)
    (potential : EquatorJacobian.Completion roots)
    (hsquare : ∀ X, MixedScalarSquare D P fR wC X potential)
    (hpositive : MixedPositiveStasheff D P fR wC) :
    let C := sourceCategory D P fR w hd hb
    ∃ (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := K)
        (w := potential)).toAInfinity)
      (hobj : ∀ X, F.obj X = ownMixedObjects D P fR wC potential hsquare X),
      OwnCountComponents D P fR wC potential hsquare C F hobj := by
  apply exists_ownCountFunctor_of_sourceWeights D P fR w wC _ hd hb
    potential hsquare hpositive
  intro n X x z u
  obtain ⟨B, hB⟩ := source_relClass_mem_range D H φ flow P hnative n X x z u
  rw [← hB]
  exact hpinned.2.1 B

end JainFirst.Floer.V6
