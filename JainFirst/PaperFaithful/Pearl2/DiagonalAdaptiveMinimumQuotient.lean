module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRawTransport
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumCompactification
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRawTransport
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
import Mathlib.Topology.Homeomorph.Quotient

/-! The quotient and compact interval completion of the actual replacement interior. -/

public noncomputable section

open Function Set TauCeti Topology
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryCarrier FirstUnaryMorseBoundary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

@[expose] def reparametrization (i : Fin 3) : Setoid (Raw 0 0 i) :=
  (MarkedDisc.reparametrization (L := triangle) triangleProductStructure 2
    (trineDiagonalBasis i)).comap Raw.disc

theorem reparametrization_iff {i : Fin 3} (a b : Raw 0 0 i) :
    reparametrization i a b ↔ a.disc.Reparametrized b.disc ∧
      a.output.curve = b.output.curve ∧ a.input.curve = b.input.curve := by
  change a.disc.Reparametrized b.disc ↔ _
  refine ⟨fun h ↦ ⟨h, ?_, ?_⟩, And.left⟩
  · rw [← (rawObservation_rays a).1, ← (rawObservation_rays b).1]
    change ⇑(adaptiveRay (Iic 0) (markedEval a.disc 0)) = ⇑(adaptiveRay (Iic 0) (markedEval b.disc 0))
    rw [FirstUnaryCarrier.Raw.eval_eq_of_reparametrized h 0]
  · rw [← (rawObservation_rays a).2, ← (rawObservation_rays b).2]
    change ⇑(adaptiveRay (Ici 0) (markedEval a.disc 1)) = ⇑(adaptiveRay (Ici 0) (markedEval b.disc 1))
    rw [FirstUnaryCarrier.Raw.eval_eq_of_reparametrized h 1]

abbrev Fibre (i : Fin 3) := Quotient (reparametrization i)

/-- The actual marked maps descend to the completed topology across the
same source automorphisms, with compact-open observation of the new rays. -/
def fibreHomeomorphMinimum (i : Fin 3) : Fibre i ≃ₜ MinimumFibre i :=
  Homeomorph.Quotient.congr (rawHomeomorphMinimum i) (fun _ _ ↦ Iff.rfl)

def fibreHomeomorphPhase (i : Fin 3) : Fibre i ≃ₜ MinimumPhase :=
  (fibreHomeomorphMinimum i).trans (minimumFibreHomeomorphPhase i)

def embedFibre (i : Fin 3) : Fibre i → ClosedPhaseArcs :=
  embedMinimumFibre i ∘ fibreHomeomorphMinimum i

theorem embedFibre_open (i : Fin 3) : IsOpenEmbedding (embedFibre i) :=
  (embedMinimumFibre_open i).comp (fibreHomeomorphMinimum i).isOpenEmbedding

theorem embedFibre_dense (i : Fin 3) : DenseRange (embedFibre i) := by
  unfold embedFibre
  rw [denseRange_iff_closure_range, range_comp, (fibreHomeomorphMinimum i).surjective.range_eq, image_univ]
  exact (embedMinimumFibre_dense i).closure_range

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
