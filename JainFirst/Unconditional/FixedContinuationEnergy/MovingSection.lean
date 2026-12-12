module

public import JainFirst.Unconditional.FixedContinuationEnergy.Moving
public import JainFirst.Unconditional.FixedContinuationEnergy.FamilySection
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame
import all JainFirst.DeterminantSquareSection
import all JainFirst.DeterminantSquareBundle

/-! Choose one section along the complete Hamiltonian isotopy. The
boundary rays use the full tangent of the image brane at each time. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

open Bundle JainFirst.Pairwise
open scoped TauCeti.ComplexManifold

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)

variable (P : StripData (sphereProductForm D))
  (B : BraneData (sphereProductModel D) (D → UnitSphere))
  (hB : B.Valid (sphereProductForm_isSymplectic D).isNondegenerate)

theorem moving_section :
    ∃ s : ℝ × Target → ℂ,
      Continuous (fun x ↦ (⟨track P x,s x⟩ : (Det).TotalSpace)) ∧
        ∀ x : ℝ × B.carrier, s (x.1,B.embedding x.2) ∈
          determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm D)
            (plane_real P B hB x) := by
  let : IsManifold B.model ∞ B.carrier := hB.1
  let j : C(ℝ × B.carrier, ℝ × Target) :=
    ⟨Prod.map id B.embedding, continuous_id.prodMap hB.2.1.isSmoothEmbedding.contMDiff.continuous⟩
  have hb : Topology.IsClosedEmbedding B.embedding := ⟨hB.2.1.isEmbedding,hB.2.2.isClosed⟩
  have hj : Topology.IsClosedEmbedding j := Topology.IsClosedEmbedding.id.prodMap hb
  let : NormalSpace (ℝ × B.carrier) := hj.normalSpace
  let : ParacompactSpace (ℝ × B.carrier) := hj.paracompactSpace
  let g : C(ℝ × Target, Target) := ⟨track P,(track_smooth P).continuous⟩
  let e : C(ℝ × Target,D → OnePoint ℂ) :=
    ⟨potentialSphereCoordinates D ∘ track P,
      (potentialSphereCoordinates D).continuous.comp g.continuous⟩
  have hf : ContMDiff (𝓘(ℝ).prod B.model) 𝓘(ℝ,D → ℂ) ∞ (e ∘ j) :=
    (potentialSphereCoordinates D).contMDiff.comp ((track_smooth P).comp
      (contMDiff_fst.prodMk (hB.2.1.isSmoothEmbedding.contMDiff.comp contMDiff_snd)))
  have hi (x : ℝ × B.carrier) :
      Injective (mfderiv B.model 𝓘(ℝ,D → ℂ) (fun y ↦ e (j (x.1,y))) x.2) := by
    exact ((potentialSphereCoordinates D).mfderiv_diffeomorph_comp_injective_iff
      (K := B.model) (f := fun y : B.carrier ↦ track P (x.1,B.embedding y)) (by simp)).2
      ((moving_valid P B hB x.1).2.1.isImmersion.mfderiv_injective (by simp) x.2)
  obtain ⟨s,hs,hr⟩ := family_section j hj.isEmbedding hj.isClosed_range e hf hi
    (plane_real P B hB) (sphereProductComplexRealReference_isComplexRealForm D)
  refine ⟨s,?_,hr⟩
  exact (continuous_pullbackBundleCore_mk_iff (Det) g s).mp hs

end JainFirst.Unconditional.FixedContinuationEnergy
