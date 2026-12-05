module

public import JainFirst.Floer.GraphDiscEndpointAcceptance
public import JainFirst.Floer.GraphDiscEndpointTransportChart
public import JainFirst.Pairwise.GraphNativeDiscTransport
import all JainFirst.Floer.GraphDiscEndpointAcceptance
import all JainFirst.Floer.RoundDiscHamiltonianTransportBrane
import all JainFirst.Floer.RoundDiscHamiltonianTransportMarked
import all JainFirst.Pairwise.GraphNativeDiscTransport
import all JainFirst.Pairwise.MixedStageMaslovSections
import all JainFirst.Floer.DiscPotential

/-!
# Complete endpoint acceptance on the prescribed graph-brane image

The original vertex or stage brane and its genuine native determinant are
transported by the same prescribed diffeomorphism.  All original integral
relative classes and every point of the actual image evaluation fibre are
covered.  The target structure is exactly the pushed round structure, and
the analytic chart is the transported chart of the original fibre witness.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Pairwise.NativeGraphDiscTransport
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "I" => sphereProductModel (Dart E)
local notation "M" => (Dart E → UnitSphere)
local notation "J₀" => potentialProductStructure (Dart E)

/-- One uniform statement of the original full round endpoint contract
for the actual vertex and every actual stage presentation. -/
theorem graphDiscEndpointNativeAcceptance (hq : 2 < q) (j : Option (Finset E))
    (p₀ : mixedStageLabels G j) :
    DiscEndpointAcceptance (mixedStageLabelBrane G φ j) J₀
      (mixedStageDiscMaslov G φ j) p₀ (q : ℝ≥0∞) := by
  cases j with
  | none => exact graphVertexDiscEndpointAcceptance G φ hq p₀
  | some s => exact graphStageDiscEndpointAcceptance G φ hq s p₀

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- The class used by the physical marked-chart transport is the
original integral image-class equivalence, not a new class selector. -/
theorem graphDiscEndpointTransportClass_eq (j : Option (Finset E))
    (ψ : M ≃ₘ⟮I, I⟯ M) (B : DiscClass (mixedStageLabels G j)) :
    roundDiscHamiltonianTransportClass ψ
      (roundDiscHamiltonianTransport_image_mem ψ (mixedStageLabels G j)) B =
        imageClassEquiv G j ψ B := by
  have hp : (TopPair.ofSubsetIso (X := TopCat.of M) (Y := TopCat.of M)
      ψ.toHomeomorph (roundDiscHamiltonianTransport_image_mem ψ (mixedStageLabels G j))).hom =
      TiltedTorus.pairMap ψ (image_mapsTo G j ψ) := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.ofSubsetIso_hom, TiltedTorus.pairMap,
      TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
    exact TopCat.ext fun _ ↦ rfl
  rw [roundDiscHamiltonianTransportClass, hp]
  rfl

/-- Every actual image fibre has the complete transported nonlinear,
physical, marked-quotient, Fredholm, index and evaluation endpoint chart.
The prescribed map and pushed round structure are used literally. -/
theorem graphDiscEndpointImageAcceptance (hq : 2 < q) (j : Option (Finset E))
    (ψ : M ≃ₘ⟮I, I⟯ M) (p₁ : imageSupport G j ψ) :
    DiscEndpointAcceptance (roundDiscHamiltonianTransportBrane ψ (mixedStageLabelBrane G φ j))
      (imageStructure ψ) (imageMaslov G φ j ψ) p₁ (q : ℝ≥0∞) := by
  let Br := mixedStageLabelBrane G φ j
  let p₀ := originalPoint G j ψ p₁
  have hBr : ContMDiff Br.model I ∞ Br.embedding :=
    (mixedStageLabelBrane_valid G φ j).2.1.isImmersion.contMDiff
  have hp : ψ p₀.val = p₁.val := ψ.apply_symm_apply p₁.val
  have hS : (roundDiscHamiltonianTransportBrane ψ Br).support = imageSupport G j ψ :=
    (roundDiscHamiltonianTransportBrane_support ψ Br).trans
      (congrArg (Set.image (ψ : M → M)) (mixedStageLabelBrane_support G φ j))
  have hSource := (discEndpointAcceptance_iff_charts Br J₀
    (mixedStageDiscMaslov G φ j) p₀ (q : ℝ≥0∞)).1
      (graphDiscEndpointNativeAcceptance G φ hq j p₀)
  rw [discEndpointAcceptance_iff_charts]
  refine ⟨hS, hSource.2.1, ?_⟩
  intro v
  let β := (imageClassEquiv G j ψ).symm v.1.val
  have hβ : roundDiscHamiltonianTransportClass ψ
      (roundDiscHamiltonianTransport_image_mem ψ (mixedStageLabels G j)) β = v.1.val :=
    (graphDiscEndpointTransportClass_eq G j ψ β).trans
      ((imageClassEquiv G j ψ).apply_symm_apply v.1.val)
  have hμ : mixedStageDiscMaslov G φ j β = 2 := v.1.property
  let H : DiscModuli J₀ 1 β ≃ₜ DiscModuli (imageStructure ψ) 1 v.1.val :=
    roundDiscHamiltonianTransportMarkedHomeomorph ψ
      (roundDiscHamiltonianTransport_image_mem ψ (mixedStageLabels G j))
      (sourceStructure_eq_pullback ψ) hβ
  let w := H.symm v.2.val
  have hw : DiscModuli.eval 0 w = p₀ := by
    apply Subtype.ext
    apply ψ.injective
    have he := roundDiscHamiltonianTransportMarkedHomeomorph_eval ψ
      (roundDiscHamiltonianTransport_image_mem ψ (mixedStageLabels G j))
      (sourceStructure_eq_pullback ψ) hβ (0 : Fin 1) w
    change (DiscModuli.eval 0 (H w)).val = ψ (DiscModuli.eval 0 w).val at he
    rw [show H w = v.2.val from H.apply_symm_apply v.2.val] at he
    exact he.symm.trans ((congrArg Subtype.val v.2.property).trans hp.symm)
  obtain ⟨u, hu, hm, hc⟩ := hSource.2.2 ⟨⟨β, hμ⟩, ⟨w, hw⟩⟩
  let u' := roundDiscHamiltonianTransportMarked ψ
    (roundDiscHamiltonianTransport_image_mem ψ (mixedStageLabels G j))
    (sourceStructure_eq_pullback ψ) hβ u
  have hu' : (Quotient.mk _ u' : DiscModuli (imageStructure ψ) 1 v.1.val) = v.2.val :=
    (roundDiscHamiltonianTransportMarkedHomeomorph_mk ψ _ _ hβ u).symm.trans
      ((congrArg H hu).trans (H.apply_symm_apply v.2.val))
  refine ⟨u', hu', hm, ?_⟩
  exact graphDiscEndpointChart_transport Br hBr J₀ ψ hβ u p₀ p₁ hp hc

end JainFirst.NativeInterface.V2
