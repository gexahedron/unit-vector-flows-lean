module

public import JainFirst.Pairwise.GraphVertexNativePotential
public import JainFirst.Pairwise.GraphStageNativePotential
public import JainFirst.TiltedTorusTransport
public import JainFirst.Floer.RoundDiscHamiltonianTransportBrane
import all JainFirst.Floer.RoundDiscHamiltonianTransportMarked
import all JainFirst.Pairwise.NativeGraphBackground

/-!
# Actual graph-disc transport to prescribed physical images

The prescribed diffeomorphism moves the original vertex or stage support.
The target complex structure is exactly the pushed round structure. The
index is the original genuine determinant Maslov read through the actual
inverse relative pair map; no separately defined target determinant is
identified here. Original full classes, source marks, conformal quotients
and physical boundary evaluations are transported together.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeGraphDiscTransport

open Floer Floer.V4 GraphCoefficients JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "I" => sphereProductModel (Dart E)
local notation "M" => (Dart E → UnitSphere)
local notation "J₀" => potentialProductStructure (Dart E)

/-- The exact physical image of the original chosen boundary support. -/
def imageSupport (j : Option (Finset E)) (ψ : M ≃ₘ⟮I, I⟯ M) : Set M :=
  (ψ : M → M) '' mixedStageLabels G j

omit [Fintype V] [DecidableEq E] in
theorem image_mapsTo (j : Option (Finset E)) (ψ : M ≃ₘ⟮I, I⟯ M) :
    MapsTo ψ (mixedStageLabels G j) (imageSupport G j ψ) :=
  fun x hx ↦ ⟨x, hx, rfl⟩

omit [Fintype V] [DecidableEq E] in
theorem inverse_mapsTo (j : Option (Finset E)) (ψ : M ≃ₘ⟮I, I⟯ M) :
    MapsTo ψ.symm (imageSupport G j ψ) (mixedStageLabels G j) := by
  rintro _ ⟨x, hx, rfl⟩
  simpa only [Diffeomorph.symm_apply_apply] using hx

/-- Original points are moved by the same prescribed ambient map. -/
def imagePoint (j : Option (Finset E)) (ψ : M ≃ₘ⟮I, I⟯ M)
    (p : mixedStageLabels G j) : imageSupport G j ψ :=
  ⟨ψ p.val, image_mapsTo G j ψ p.property⟩

/-- Read the same target point through the actual inverse diffeomorphism. -/
def originalPoint (j : Option (Finset E)) (ψ : M ≃ₘ⟮I, I⟯ M)
    (p : imageSupport G j ψ) : mixedStageLabels G j :=
  ⟨ψ.symm p.val, inverse_mapsTo G j ψ p.property⟩

/-- Integral equivalence on all full original relative classes, induced
by the actual forward and inverse physical pair maps. -/
def imageClassEquiv (j : Option (Finset E)) (ψ : M ≃ₘ⟮I, I⟯ M) :
    DiscClass (mixedStageLabels G j) ≃ₗ[ℤ] DiscClass (imageSupport G j ψ) :=
  TiltedTorus.classEquiv ψ (image_mapsTo G j ψ) (inverse_mapsTo G j ψ)

/-- The actual native source determinant is transported by the actual
integral inverse pair map; this is the unchanged source index in image coordinates. -/
def imageMaslov (j : Option (Finset E)) (ψ : M ≃ₘ⟮I, I⟯ M)
    (B : DiscClass (imageSupport G j ψ)) : ℤ :=
  mixedStageDiscMaslov G φ j ((imageClassEquiv G j ψ).symm B)

/-- The same full original class retains its native determinant value. -/
theorem imageMaslov_class (j : Option (Finset E)) (ψ : M ≃ₘ⟮I, I⟯ M)
    (B : DiscClass (mixedStageLabels G j)) :
    imageMaslov G φ j ψ (imageClassEquiv G j ψ B) = mixedStageDiscMaslov G φ j B := by
  rw [imageMaslov, LinearEquiv.symm_apply_apply]

/-- The target structure is exactly the pushed original round structure. -/
def imageStructure (ψ : M ≃ₘ⟮I, I⟯ M) : SmoothAlmostComplexStructure I M :=
  roundDiscHamiltonianPushACS ψ J₀

omit [Fintype V] [DecidableEq E] G φ in
theorem sourceStructure_eq_pullback (ψ : M ≃ₘ⟮I, I⟯ M) :
    J₀ = SmoothAlmostComplexStructure.pullback ψ (imageStructure ψ) :=
  roundDiscHamiltonianPushACS_pullback ψ J₀

/-- Transport the entire original classwise compact-open conformal
quotient, retaining all source marks, to the actual physical image. -/
def imageModuliHomeomorph (j : Option (Finset E)) (ψ : M ≃ₘ⟮I, I⟯ M)
    (k : ℕ) (B : DiscClass (mixedStageLabels G j)) :
    DiscModuli J₀ k B ≃ₜ DiscModuli (imageStructure ψ) k (imageClassEquiv G j ψ B) := by
  have hm : ∀ x, x ∈ mixedStageLabels G j ↔ ψ x ∈ imageSupport G j ψ :=
    roundDiscHamiltonianTransport_image_mem ψ (mixedStageLabels G j)
  have hc : roundDiscHamiltonianTransportClass ψ hm B = imageClassEquiv G j ψ B := by
    have hp : (TopPair.ofSubsetIso (X := TopCat.of M) (Y := TopCat.of M)
        ψ.toHomeomorph hm).hom =
        TiltedTorus.pairMap ψ (image_mapsTo G j ψ) := by
      apply TopPair.hom_ext_of_fst
      rw [TopPair.ofSubsetIso_hom, TiltedTorus.pairMap,
        TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
      exact TopCat.ext fun _ ↦ rfl
    rw [roundDiscHamiltonianTransportClass, hp]
    rfl
  exact roundDiscHamiltonianTransportMarkedHomeomorph ψ hm
    (sourceStructure_eq_pullback ψ) hc

omit [Fintype V] [DecidableEq E] in
/-- Every actual marked evaluation is moved by the same prescribed map. -/
theorem imageModuliHomeomorph_eval (j : Option (Finset E)) (ψ : M ≃ₘ⟮I, I⟯ M)
    (k : ℕ) (B : DiscClass (mixedStageLabels G j))
    (u : DiscModuli J₀ k B) (i : Fin k) :
    (DiscModuli.eval i (imageModuliHomeomorph G j ψ k B u)).val =
      ψ (DiscModuli.eval i u).val :=
  roundDiscHamiltonianTransportMarkedHomeomorph_eval ψ _ _ _ i u

/-- Equality of actual structures changes neither the original full
class nor the original marked conformal fibre. -/
def changeFibreStructure {L : Set M}
    {A B : SmoothAlmostComplexStructure I M} (h : A = B)
    (μ : DiscClass L → ℤ) (p : L) :
    MaslovTwoEvaluationFiber A μ p ≃ MaslovTwoEvaluationFiber B μ p := by
  subst B
  exact Equiv.refl _

omit [DecidableEq E] in
/-- Structure equality retains every original full relative class. -/
theorem changeFibreStructure_class {L : Set M}
    {A B : SmoothAlmostComplexStructure I M} (h : A = B)
    (μ : DiscClass L → ℤ) (p : L) (u : MaslovTwoEvaluationFiber A μ p) :
    (changeFibreStructure h μ p u).1.val = u.1.val := by
  subst B
  rfl

/-- The complete original native Maslov-two fibre is transported to
every actual image point, without supplying any finite model or equivalence. -/
def imageFibreEquiv (j : Option (Finset E)) (ψ : M ≃ₘ⟮I, I⟯ M)
    (p : imageSupport G j ψ) :
    MaslovTwoEvaluationFiber J₀ (mixedStageDiscMaslov G φ j) (originalPoint G j ψ p) ≃
      MaslovTwoEvaluationFiber (imageStructure ψ) (imageMaslov G φ j ψ) p :=
  (changeFibreStructure (sourceStructure_eq_pullback ψ) (mixedStageDiscMaslov G φ j)
    (originalPoint G j ψ p)).trans
      (TiltedTorus.maslovTwoFiberEquiv ψ (image_mapsTo G j ψ) (inverse_mapsTo G j ψ)
        (imageStructure ψ) (mixedStageDiscMaslov G φ j) (imageMaslov G φ j ψ)
        (imageMaslov_class G φ j ψ) (originalPoint G j ψ p) p
        (ψ.apply_symm_apply p.val).symm)

/-- The entire native fibre transport reads back the actual full
forward relative class of each original quotient element. -/
theorem imageFibreEquiv_class (j : Option (Finset E)) (ψ : M ≃ₘ⟮I, I⟯ M)
    (p : imageSupport G j ψ)
    (u : MaslovTwoEvaluationFiber J₀ (mixedStageDiscMaslov G φ j) (originalPoint G j ψ p)) :
    (imageFibreEquiv G φ j ψ p u).1.val = imageClassEquiv G j ψ u.1.val := by
  change imageClassEquiv G j ψ
    (changeFibreStructure (sourceStructure_eq_pullback ψ) (mixedStageDiscMaslov G φ j)
      (originalPoint G j ψ p) u).1.val = _
  rw [changeFibreStructure_class]

/-- Every original boundary has a finite entire round native fibre. -/
instance sourceFibre_finite (j : Option (Finset E)) (p : mixedStageLabels G j) :
    Finite (MaslovTwoEvaluationFiber J₀ (mixedStageDiscMaslov G φ j) p) := by
  cases j with
  | none => exact graphVertexNativeMaslovTwoFibre_finite G φ p
  | some s => exact NativeGraphStage.maslovTwoFibre_finite G φ s p

/-- Finiteness of the complete actual image fibre is derived from the
original entire fibre through the physical transport. -/
instance imageFibre_finite (j : Option (Finset E)) (ψ : M ≃ₘ⟮I, I⟯ M)
    (p : imageSupport G j ψ) :
    Finite (MaslovTwoEvaluationFiber (imageStructure ψ) (imageMaslov G φ j ψ) p) :=
  Finite.of_equiv _ (imageFibreEquiv G φ j ψ p)

/-- The complete native image fibre has the original geometric cardinality. -/
theorem imageFibre_card (j : Option (Finset E)) (ψ : M ≃ₘ⟮I, I⟯ M)
    (p : imageSupport G j ψ) :
    Nat.card (MaslovTwoEvaluationFiber (imageStructure ψ) (imageMaslov G φ j ψ) p) =
      (match j with | none => Fintype.card V * 3 | some s => (Fintype.card E - s.card) * 4) := by
  rw [← Nat.card_congr (imageFibreEquiv G φ j ψ p)]
  cases j with
  | none => exact graphVertexNativeMaslovTwoFibre_card G φ _
  | some s => exact NativeGraphStage.maslovTwoFibre_card_edges G φ s _

end JainFirst.Pairwise.NativeGraphDiscTransport
