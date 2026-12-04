module

public import JainFirst.Pairwise.GraphNativeDiscTransport
public import JainFirst.HamiltonianBubbleTransport
public import JainFirst.Pairwise.HamiltonianImageStripWeights

/-!
# Entire graph-disc potentials on prescribed pushed-round boundaries

Every full relative-class weight is the pullback of the original brane by
the actual inverse image map. The original complete native fibre transport
therefore preserves the existing Floer potential. The prescribed round
vertex and stage cancellations transfer to their exact physical images,
including the actual Hamiltonian time-one map of any given strip datum.
No perturbation family or independent target determinant is selected here.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeGraphDiscTransport

open Floer Floer.V4 GraphCoefficients JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {K : Type} [Field K]

local notation "I" => sphereProductModel (Dart E)
local notation "M" => (Dart E → UnitSphere)
local notation "J₀" => potentialProductStructure (Dart E)

/-- Pull back the original coefficient-image brane by the actual inverse
physical pair map. Its background is transported by that same map. -/
def imageBrane (j : Option (Finset E)) (ψ : M ≃ₘ⟮I, I⟯ M) (f : E → Kˣ) :=
  TiltedTorus.transportLift ψ (inverse_mapsTo G j ψ) (unitBranes G φ f j)

omit [Fintype V] [DecidableEq E] in
/-- Every original full relative class has exactly the same coefficient
after the physical image transport, before any count is formed. -/
theorem imageBrane_evaluate_class (j : Option (Finset E)) (ψ : M ≃ₘ⟮I, I⟯ M)
    (f : E → Kˣ) (B : DiscClass (mixedStageLabels G j)) :
    (imageBrane G φ j ψ f).evaluate (imageClassEquiv G j ψ B) =
      (unitBranes G φ f j).evaluate B :=
  TiltedTorus.evaluate_transportLift ψ (image_mapsTo G j ψ) (inverse_mapsTo G j ψ)
    (unitBranes G φ f j) B

/-- The original coefficient of each element of the entire native
evaluation fibre is retained on its actual image quotient element. -/
theorem imageFibre_weight (j : Option (Finset E)) (ψ : M ≃ₘ⟮I, I⟯ M)
    (f : E → Kˣ) (p : imageSupport G j ψ)
    (u : MaslovTwoEvaluationFiber J₀ (mixedStageDiscMaslov G φ j) (originalPoint G j ψ p)) :
    (imageBrane G φ j ψ f).evaluate (imageFibreEquiv G φ j ψ p u).1.val =
      (unitBranes G φ f j).evaluate u.1.val := by
  rw [imageFibreEquiv_class, imageBrane_evaluate_class]

/-- The existing actual image potential equals the complete original
native potential, with both finite-fibre witnesses derived geometrically. -/
theorem imagePotential_eq_original (j : Option (Finset E)) (ψ : M ≃ₘ⟮I, I⟯ M)
    (f : E → Kˣ) (p : imageSupport G j ψ) :
    discPotential (imageStructure ψ) (imageBrane G φ j ψ f) (imageMaslov G φ j ψ) p =
      discPotential J₀ (unitBranes G φ f j) (mixedStageDiscMaslov G φ j)
        (originalPoint G j ψ p) := by
  let := Fintype.ofFinite (MaslovTwoEvaluationFiber J₀
    (mixedStageDiscMaslov G φ j) (originalPoint G j ψ p))
  let := Fintype.ofFinite (MaslovTwoEvaluationFiber (imageStructure ψ)
    (imageMaslov G φ j ψ) p)
  unfold discPotential
  symm
  apply Fintype.sum_equiv (imageFibreEquiv G φ j ψ p)
  intro u
  rw [imageFibre_weight]

/-- The complete original graph boundary potentials vanish for the
same conserved units, with the original actual determinant Maslov maps. -/
theorem sourcePotential_eq_zero [CharP K 2] (j : Option (Finset E)) (f : E → Kˣ)
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (p : mixedStageLabels G j) :
    discPotential J₀ (unitBranes G φ f j) (mixedStageDiscMaslov G φ j) p = 0 := by
  cases j with
  | none => exact graphVertexNative_discPotential_eq_zero G φ f hflow p
  | some s => exact NativeGraphStage.discPotential_eq_zero G φ s f p

/-- The complete original native disc potential remains zero on every
prescribed physical image with its exact pushed round structure and
the original index and brane transported by the actual inverse pair map. -/
theorem imagePotential_eq_zero [CharP K 2] (j : Option (Finset E))
    (ψ : M ≃ₘ⟮I, I⟯ M) (f : E → Kˣ)
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (p : imageSupport G j ψ) :
    discPotential (imageStructure ψ) (imageBrane G φ j ψ f) (imageMaslov G φ j ψ) p = 0 := by
  rw [imagePotential_eq_original]
  exact sourcePotential_eq_zero G φ j f hflow _

/-- The same already selected generic circulation cancels the full
actual image potential at every original graph boundary and image point. -/
theorem imagePotential_generic_eq_zero (hb : G.Bridgeless) (j : Option (Finset E))
    (ψ : M ≃ₘ⟮I, I⟯ M) (p : imageSupport G j ψ) :
    discPotential (imageStructure ψ)
      (imageBrane G φ j ψ (GenericCirculation.circulation G hb))
      (imageMaslov G φ j ψ) p = 0 :=
  imagePotential_eq_zero G φ j ψ (GenericCirculation.circulation G hb)
    (fun v ↦ GenericCirculation.circulation_vertex G hb v (φ v)) p

/-- Use the literal Hamiltonian time-one map of the given strip datum.
The target boundary structure is its prescribed pushed round structure,
and the original field, circulation, support and inverse-pair classes remain fixed. -/
theorem timeOnePotential_eq_zero [CharP K 2]
    (P : StripData (sphereProductForm (Dart E))) (j : Option (Finset E)) (f : E → Kˣ)
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0) :
    let ψ := chordFlowDiffeomorph P (sphereProductForm_isSymplectic (Dart E)) 0 1
    ∀ p : imageSupport G j ψ,
      discPotential (imageStructure ψ) (imageBrane G φ j ψ f) (imageMaslov G φ j ψ) p = 0 := by
  dsimp only
  exact fun p ↦ imagePotential_eq_zero G φ j _ f hflow p

/-- The actual Hamiltonian time-one boundary has the original complete
geometric fibre cardinality, with the exact pushed structure and index. -/
theorem timeOneFibre_card (P : StripData (sphereProductForm (Dart E)))
    (j : Option (Finset E)) :
    let ψ := chordFlowDiffeomorph P (sphereProductForm_isSymplectic (Dart E)) 0 1
    ∀ p : imageSupport G j ψ,
      Nat.card (MaslovTwoEvaluationFiber (imageStructure ψ) (imageMaslov G φ j ψ) p) =
        (match j with | none => Fintype.card V * 3 | some s => (Fintype.card E - s.card) * 4) := by
  dsimp only
  exact fun p ↦ imageFibre_card G φ j _ p

/-- The actual Hamiltonian image brane lies over the unchanged original
common background. The same flow homotopy supplies background invariance. -/
def timeOneOriginalBackgroundBrane (P : StripData (sphereProductForm (Dart E)))
    (j : Option (Finset E)) (f : E → Kˣ) :
    BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of M)
        (imageSupport G j (chordFlowDiffeomorph P (sphereProductForm_isSymplectic (Dart E)) 0 1)))
      (ModuleCat.of ℤ (Additive Kˣ)) (unitBackground f) :=
  CoefficientTransport.imageBrane (mixedStageLabels G j)
    (chordTimeOneHomeomorph P (sphereProductForm_isSymplectic (Dart E)))
    (chordTimeOneHomotopic P (sphereProductForm_isSymplectic (Dart E))) (unitBranes G φ f j)

omit [Fintype V] [DecidableEq E] in
/-- The unchanged-background Hamiltonian brane and the generic image
pullback evaluate identically on every actual full image class because
their inverse physical pair maps are equal. -/
theorem timeOneOriginalBackgroundBrane_evaluate
    (P : StripData (sphereProductForm (Dart E))) (j : Option (Finset E)) (f : E → Kˣ)
    (B : DiscClass
      (imageSupport G j (chordFlowDiffeomorph P (sphereProductForm_isSymplectic (Dart E)) 0 1))) :
    (timeOneOriginalBackgroundBrane G φ P j f).evaluate B =
      (imageBrane G φ j (chordFlowDiffeomorph P (sphereProductForm_isSymplectic (Dart E)) 0 1) f).evaluate B := by
  let ψ := chordFlowDiffeomorph P (sphereProductForm_isSymplectic (Dart E)) 0 1
  have hp : (CoefficientTransport.imagePairIso (mixedStageLabels G j)
      (chordTimeOneHomeomorph P (sphereProductForm_isSymplectic (Dart E)))).inv =
        TiltedTorus.pairMap ψ.symm (inverse_mapsTo G j ψ) := by
    apply TopPair.hom_ext_of_fst
    rw [CoefficientTransport.imagePairIso_inv_fst, TiltedTorus.pairMap,
      TopPair.ofSubsetMap_fst]
    exact TopCat.ext fun _ ↦ rfl
  calc
    _ = (unitBranes G φ f j).evaluate
        (TopPair.singularHomologyMap
          (CoefficientTransport.imagePairIso (mixedStageLabels G j)
            (chordTimeOneHomeomorph P (sphereProductForm_isSymplectic (Dart E)))).inv
          (ModuleCat.of ℤ ℤ) 2 B) :=
      CoefficientTransport.imageBrane_evaluate (mixedStageLabels G j)
        (chordTimeOneHomeomorph P (sphereProductForm_isSymplectic (Dart E)))
        (chordTimeOneHomotopic P (sphereProductForm_isSymplectic (Dart E)))
        (unitBranes G φ f j) B
    _ = (unitBranes G φ f j).evaluate
        (TopPair.singularHomologyMap (TiltedTorus.pairMap ψ.symm (inverse_mapsTo G j ψ))
          (ModuleCat.of ℤ ℤ) 2 B) :=
      congrArg (fun m : TopPair.ofSubset (X := TopCat.of M) (imageSupport G j ψ) ⟶
          TopPair.ofSubset (X := TopCat.of M) (mixedStageLabels G j) ↦
        (unitBranes G φ f j).evaluate (TopPair.singularHomologyMap m (ModuleCat.of ℤ ℤ) 2 B)) hp
    _ = _ := (BackgroundBrane.evaluate_pullback (unitBranes G φ f j)
      (TiltedTorus.pairMap ψ.symm (inverse_mapsTo G j ψ)) B).symm

/-- The actual unchanged-background Hamiltonian brane gives exactly the
same complete disc potential as the generic physical-image pullback. -/
theorem timeOneOriginalBackgroundPotential_eq_image
    (P : StripData (sphereProductForm (Dart E))) (j : Option (Finset E)) (f : E → Kˣ)
    (p : imageSupport G j (chordFlowDiffeomorph P (sphereProductForm_isSymplectic (Dart E)) 0 1)) :
    discPotential
        (imageStructure (chordFlowDiffeomorph P (sphereProductForm_isSymplectic (Dart E)) 0 1))
        (timeOneOriginalBackgroundBrane G φ P j f)
        (imageMaslov G φ j (chordFlowDiffeomorph P (sphereProductForm_isSymplectic (Dart E)) 0 1)) p =
      discPotential
        (imageStructure (chordFlowDiffeomorph P (sphereProductForm_isSymplectic (Dart E)) 0 1))
        (imageBrane G φ j (chordFlowDiffeomorph P (sphereProductForm_isSymplectic (Dart E)) 0 1) f)
        (imageMaslov G φ j (chordFlowDiffeomorph P (sphereProductForm_isSymplectic (Dart E)) 0 1)) p := by
  unfold discPotential
  apply Finset.sum_congr rfl
  intro u _
  rw [timeOneOriginalBackgroundBrane_evaluate]

/-- The full Hamiltonian image potential vanishes over the unchanged
original background, at the same conserved original field coefficients. -/
theorem timeOneOriginalBackgroundPotential_eq_zero [CharP K 2]
    (P : StripData (sphereProductForm (Dart E))) (j : Option (Finset E)) (f : E → Kˣ)
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (p : imageSupport G j (chordFlowDiffeomorph P (sphereProductForm_isSymplectic (Dart E)) 0 1)) :
    discPotential
      (imageStructure (chordFlowDiffeomorph P (sphereProductForm_isSymplectic (Dart E)) 0 1))
      (timeOneOriginalBackgroundBrane G φ P j f)
      (imageMaslov G φ j (chordFlowDiffeomorph P (sphereProductForm_isSymplectic (Dart E)) 0 1)) p = 0 := by
  rw [timeOneOriginalBackgroundPotential_eq_image]
  exact imagePotential_eq_zero G φ j _ f hflow p

end JainFirst.Pairwise.NativeGraphDiscTransport
