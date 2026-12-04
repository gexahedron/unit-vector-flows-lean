module

public import JainFirst.Pairwise.NativeHeightTrineSelected
public import JainFirst.Pairwise.NativeHeightTorusCounts
import all TauCeti.Topology.Category.TopPair

/-!
# Both true native boundary potentials of the same height datum

The original two native branes are pulled back through their actual
ambient-identity label maps. They have one identical original ambient
background, one fixed coefficient field, and the same prescribed units.
Their complete original determinant-Maslov-two fibres are those of the
same F.data a at its actual frozen time-zero and time-one structures.
Both potentials vanish at reciprocal circulation units. This is a boundary
potential identity; it supplies no compactification or strip gluing theorem.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeHeightTrine

open JainFirst.Analysis Floer Floer.V4 TrineAmbient NativeTorusWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxErrors 1

variable {K : Type} [Field K]

/-- Both physical labels carry their original native branes over one
identical background, pulled back by the actual ambient identity. -/
def boundaryBranes (lambda : Fin 3 → Kˣ) (b : Bool) :
    BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of TrineProduct)
        (if b then globalEquators else globalTrine))
      (ModuleCat.of ℤ (Additive Kˣ))
      (TopCat.singularCohomologyMap (𝟙 (TopCat.of TrineProduct)) 2
        (nativeAmbientBackground lambda)) := by
  cases b
  · change BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of TrineProduct) globalTrine)
      (ModuleCat.of ℤ (Additive Kˣ))
      (TopCat.singularCohomologyMap (𝟙 (TopCat.of TrineProduct)) 2
        (nativeAmbientBackground lambda))
    refine ⟨(boundaryBrane lambda).val, ?_⟩
    have hf : TopPair.Hom.fst globalToNativePair = 𝟙 (TopCat.of TrineProduct) :=
      TopPair.ofSubsetMap_fst _ _
    exact (boundaryBrane lambda).property.trans
      (congrArg (fun f : TopCat.of TrineProduct ⟶ TopCat.of TrineProduct ↦
        TopCat.singularCohomologyMap f 2 (nativeAmbientBackground lambda)) hf)
  · change BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of TrineProduct) globalEquators)
      (ModuleCat.of ℤ (Additive Kˣ))
      (TopCat.singularCohomologyMap (𝟙 (TopCat.of TrineProduct)) 2
        (nativeAmbientBackground lambda))
    refine ⟨(NativeHeightTorus.boundaryBrane lambda).val, ?_⟩
    have hf : TopPair.Hom.fst NativeHeightTorus.globalToNativePair =
        𝟙 (TopCat.of TrineProduct) := TopPair.ofSubsetMap_fst _ _
    exact (NativeHeightTorus.boundaryBrane lambda).property.trans
      (congrArg (fun f : TopCat.of TrineProduct ⟶ TopCat.of TrineProduct ↦
        TopCat.singularCohomologyMap f 2 (nativeAmbientBackground lambda)) hf)

/-- The common identity pullback is exactly the original ambient background. -/
theorem boundaryBackground_eq_original (lambda : Fin 3 → Kˣ) :
    TopCat.singularCohomologyMap (𝟙 (TopCat.of TrineProduct)) 2
      (nativeAmbientBackground lambda) = nativeAmbientBackground lambda := by
  rw [TopCat.singularCohomologyMap_id]
  rfl

/-- The original shared native coefficient is retained on every full
disc class at either physical boundary. -/
theorem boundaryBranes_evaluate (lambda : Fin 3 → Kˣ) (b : Bool)
    (B : DiscClass (if b then globalEquators else globalTrine)) :
    ((boundaryBranes lambda b).evaluate B).toMul = trineNativeBoundaryWeight lambda b B := by
  cases b
  · exact boundaryBrane_evaluate lambda B
  · exact NativeHeightTorus.boundaryBrane_evaluate lambda B

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (a : HilbertParameters)

/-- Both entire true-native fibres of this same datum are finite as a
consequence of their actual frozen round boundary structures. -/
instance finite_selectedBoundaryFibre (b : Bool)
    (p : ↥(if b then globalEquators else globalTrine)) :
    Finite (MaslovTwoEvaluationFiber
      ((F.data a).complexStructure.freezeSmooth (if b then 1 else 0))
      (trineNativeBoundaryMaslov b) p) := by
  cases b
  · exact finite_selectedEvaluationFiber F a p
  · exact NativeHeightTorus.finite_selectedEvaluationFiber F a p

/-- Both actual boundary potentials of one unchanged datum vanish
with the same original native branes and compatible coefficient units. -/
theorem selectedBoundaryPotential_eq_zero [CharP K 2] (lambda : Fin 3 → Kˣ)
    (hflow : ∑ i : Fin 3, ((lambda i : K)⁻¹) = 0) (b : Bool)
    (p : ↥(if b then globalEquators else globalTrine)) :
    discPotential ((F.data a).complexStructure.freezeSmooth (if b then 1 else 0))
      (boundaryBranes lambda b) (trineNativeBoundaryMaslov b) p = 0 := by
  cases b
  · exact selectedPotential_eq_zero F a lambda hflow p
  · exact NativeHeightTorus.selectedPotential_eq_zero F a lambda p

theorem selectedBoundaryPotential_inverse_eq_zero [CharP K 2] (f : Fin 3 → Kˣ)
    (hflow : ∑ i : Fin 3, (f i : K) = 0) (b : Bool)
    (p : ↥(if b then globalEquators else globalTrine)) :
    discPotential ((F.data a).complexStructure.freezeSmooth (if b then 1 else 0))
      (boundaryBranes (fun i ↦ (f i)⁻¹) b) (trineNativeBoundaryMaslov b) p = 0 := by
  apply selectedBoundaryPotential_eq_zero
  simpa only [Units.val_inv_eq_inv_val, inv_inv] using hflow

/-- The two original full potentials cancel for the same retained F/a,
with their actual native indices and one common original background. -/
theorem selectedBoundaryPotentials_cancel [CharP K 2] (lambda : Fin 3 → Kˣ)
    (hflow : ∑ i : Fin 3, ((lambda i : K)⁻¹) = 0)
    (p : globalTrine) (q : globalEquators) :
    discPotential ((F.data a).complexStructure.freezeSmooth 0)
        (boundaryBranes lambda false) (trineNativeBoundaryMaslov false) p +
      discPotential ((F.data a).complexStructure.freezeSmooth 1)
        (boundaryBranes lambda true) (trineNativeBoundaryMaslov true) q = 0 := by
  calc
    _ = (0 : K) + 0 := congrArg₂ (fun x y : K ↦ x + y)
      (selectedBoundaryPotential_eq_zero F a lambda hflow false p)
      (selectedBoundaryPotential_eq_zero F a lambda hflow true q)
    _ = 0 := zero_add 0

/-- The paper's already specified inverse-circulation convention gives
this same full boundary-potential cancellation without choosing any new units. -/
theorem selectedBoundaryPotentials_inverse_cancel [CharP K 2] (f : Fin 3 → Kˣ)
    (hflow : ∑ i : Fin 3, (f i : K) = 0) (p : globalTrine) (q : globalEquators) :
    discPotential ((F.data a).complexStructure.freezeSmooth 0)
        (boundaryBranes (fun i ↦ (f i)⁻¹) false) (trineNativeBoundaryMaslov false) p +
      discPotential ((F.data a).complexStructure.freezeSmooth 1)
        (boundaryBranes (fun i ↦ (f i)⁻¹) true) (trineNativeBoundaryMaslov true) q = 0 := by
  apply selectedBoundaryPotentials_cancel
  simpa only [Units.val_inv_eq_inv_val, inv_inv] using hflow

end JainFirst.Pairwise.NativeHeightTrine
