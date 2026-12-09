module

public import JainFirst.PaperFaithful.Pearl2.MorseCupLinear
public import JainFirst.PaperFaithful.Pearl2.RegCupTransverse
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveCells
public import JainFirst.PaperFaithful.Pearl2.Assembly
public import JainFirst.Floer.V5.Cards.Morse3Transport
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Metric
import all JainFirst.PaperFaithful.Pearl2.MorseCupLinear

/-!
# Actual three-model Morse Y-node cup counts

Pull back the same constructed projective field by two fixed smooth linear
coordinate changes. The output field is the original projective field. Actual
flow conjugacy and the proved stable/unstable flag cells identify the complete
Y-node fibre with the actual projective flag incidence. Its cardinality is one.

The models are fixed independently of generator degrees. These are actual
adapted fields, generally for different pulled-back functions and metrics.
BC12 Appendix A.2.2 permits three metric choices. Realization by the native
admissible data, the complete Y-tree quotient and its comparison to this actual
three-model fibre remain the explicit adaptation in the final theorem.
-/

public noncomputable section

open Bundle Function Projectivization Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2

namespace Cup

set_option backward.isDefEq.respectTransparency false

/-- CE01/LI02, construction-existence. Pull back the actual symmetric field
along an actual smooth projective coordinate change. -/
@[expose] def inputField
    (d : ℙ ℝ (Fin 4 → ℝ) ≃ₘ⟮𝓘(ℝ, Fin 3 → ℝ), 𝓘(ℝ, Fin 3 → ℝ)⟯
      ℙ ℝ (Fin 4 → ℝ)) (p : ℙ ℝ (Fin 4 → ℝ)) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p :=
  VectorField.mpullback 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) d rp3SymmetricField p

/-- CE03/LI02, adaptation. Each actual input field is adapted to its
literal pulled-back function, with its exact local Morse normal form. -/
theorem inputField_adapted
    (d : ℙ ℝ (Fin 4 → ℝ) ≃ₘ⟮𝓘(ℝ, Fin 3 → ℝ), 𝓘(ℝ, Fin 3 → ℝ)⟯
      ℙ ℝ (Fin 4 → ℝ)) :
    IsAdaptedPseudoGradient (Floer.V5.Morse3.rp3Function ∘ d) (inputField d) :=
  Floer.V5.Morse3.adapted_mpullback rp3SymmetricField_adapted d

/-- CE01/CE03/LI02, construction-existence. Each fixed actual input field is
the literal negative gradient for an actual smooth metric. BC12 permits the
three data sets to use their own metrics; these are proved metric witnesses. -/
theorem inputField_exists_metric
    (d : ℙ ℝ (Fin 4 → ℝ) ≃ₘ⟮𝓘(ℝ, Fin 3 → ℝ), 𝓘(ℝ, Fin 3 → ℝ)⟯
      ℙ ℝ (Fin 4 → ℝ)) :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin 3 → ℝ) ∞ (Fin 3 → ℝ)
        (fun p : ℙ ℝ (Fin 4 → ℝ) ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p),
      letI : RiemannianBundle (fun p : ℙ ℝ (Fin 4 → ℝ) ↦
        TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) := ⟨g.toRiemannianMetric⟩
      ∀ p, -Manifold.mgradient 𝓘(ℝ, Fin 3 → ℝ)
        (Floer.V5.Morse3.rp3Function ∘ d) p = inputField d p :=
  TauCeti.IsAdaptedPseudoGradient.exists_contMDiffRiemannianMetric_neg_mgradient_eq
    (Floer.V5.Morse3.rp3_isMorse.contMDiff.comp d.contMDiff) (inputField_adapted d)

private theorem inputField_stable_iff
    (d : ℙ ℝ (Fin 4 → ℝ) ≃ₘ⟮𝓘(ℝ, Fin 3 → ℝ), 𝓘(ℝ, Fin 3 → ℝ)⟯
      ℙ ℝ (Fin 4 → ℝ)) (i : Fin 4) (p : ℙ ℝ (Fin 4 → ℝ)) :
    p ∈ (inputField_adapted d).flow.stableSet
        (d.symm (Floer.V5.Morse3.coordinateLine i)) ↔
      d p ∈ rp3SymmetricField_adapted.flow.stableSet (Floer.V5.Morse3.coordinateLine i) := by
  have h := Floer.V5.Morse3.preimage_stable (inputField_adapted d)
    rp3SymmetricField_adapted d (d.mfderiv_apply_mpullback (by simp) rp3SymmetricField)
    (d.symm (Floer.V5.Morse3.coordinateLine i))
  rw [← h]
  simp only [mem_preimage, d.apply_symm_apply]

/-- LI02/AD04, adaptation. The actual central point of a three-model Morse
Y-configuration: two actual descending stable half-trajectories and one actual
descending unstable half-trajectory, all on the same projective manifold. -/
@[expose] def FlowNode (i j z : Fin 4) (p : ℙ ℝ (Fin 4 → ℝ)) : Prop :=
  p ∈ (inputField_adapted valueDiffeomorph).flow.stableSet
      (valueDiffeomorph.symm (Floer.V5.Morse3.coordinateLine i)) ∧
  p ∈ (inputField_adapted reverseValueDiffeomorph).flow.stableSet
      (reverseValueDiffeomorph.symm (Floer.V5.Morse3.coordinateLine j)) ∧
  p ∈ rp3SymmetricField_adapted.flow.unstableSet (Floer.V5.Morse3.coordinateLine z)

/-- LI02/AD04, adaptation. Actual complete flow conjugacy identifies every
actual Y-node with the three fixed projective flag cells. -/
theorem flowNode_iff_flagCondition (i j z : Fin 4) (p : ℙ ℝ (Fin 4 → ℝ)) :
    FlowNode i j z p ↔ FlagCondition i j z p := by
  simp only [FlowNode, inputField_stable_iff, rp3SymmetricField_mem_stableSet_iff,
    rp3SymmetricField_mem_unstableSet_iff, FlagCondition]

/-- LI02/AD04, adaptation. On the actual open anchor neighbourhood, the actual
three-flow Y-node condition is exactly the zero set of the actual affine normal
map. Its bijective derivative is proved by `flagPoint_normalTransversality`.
This supplies a geometric transversality certificate, without native Y-tree data. -/
theorem flowNode_iff_affineNormalMap_zero (i j z : Fin 4)
    (p : ℙ ℝ (Fin 4 → ℝ)) (hp : p ∈ normalAnchorSet i j z) :
    FlowNode i j z p ↔ affineNormalMap i j z (affineChart z p) = 0 :=
  (flowNode_iff_flagCondition i j z p).trans
    (flagCondition_iff_affineNormalMap_zero i j z p hp)

/-- CE04/LI02, construction-existence and adaptation. The full actual
three-model flow-incidence fibre, before counting or weighting. -/
abbrev FlowFibre (i j z : Fin 4) := {p : ℙ ℝ (Fin 4 → ℝ) // FlowNode i j z p}

/-- LI02/AD04, adaptation. The entire actual Y-node fibre is exhaustively
equivalent to the entire actual projective flag fibre, with the point unchanged. -/
def flowFibreEquivFlagFibre (i j z : Fin 4) :
    FlowFibre i j z ≃ {p : ℙ ℝ (Fin 4 → ℝ) // FlagCondition i j z p} :=
  Equiv.subtypeEquivRight fun p ↦ flowNode_iff_flagCondition i j z p

/-- LI02/AD04, adaptation. Exactly one actual flow Y-node occurs in every
degree-compatible case; this is constructed geometry, not a count premise. -/
@[instance_reducible] def flowFibreUnique (i j z : Fin 4) (h : i.val + j.val = z.val) :
    Unique (FlowFibre i j z) where
  default := ⟨flagPoint i j z h,
    (flowNode_iff_flagCondition i j z _).2 (flagPoint_mem i j z h)⟩
  uniq p := Subtype.ext (flagCondition_unique i j z h p.val
    ((flowNode_iff_flagCondition i j z _).1 p.property))

/-- LI02/AD04, adaptation. The exact finite integer cardinality of the actual
Y-node fibre is one. It is reduced modulo two only when used as a pearl count. -/
theorem card_flowFibre (i j z : Fin 4) (h : i.val + j.val = z.val) :
    Nat.card (FlowFibre i j z) = 1 := by
  let := flowFibreUnique i j z h
  simp

end Cup

namespace OperationFamily

/-- CE04/LI02/AD04, adaptation. An exhaustive identification of the native
empty-disc Y-trees with the specified actual three-model flow fibres discharges
the zero-class cup identification. Native coherent perturbations, metric-backed
data realization and three-complex transport belong to this exact
fibre comparison; no cup count or cohomology conclusion is assumed. -/
theorem trineCupAtZeroClass_of_flowFibres
    {J : SmoothAlmostComplexStructure triangleModel TrineProduct}
    (D : Pearl.OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)
    (hf : D.FiniteFibres) (hJ : trineProductForm.Tames J)
    (discs : ∀ n x z, D.moduli n x z →
      List (HolomorphicDisc triangleModel triangle J))
    (hclass : DiscClassAccounting D discs)
    (eCup : ∀ (i j z : Fin 4), i.val + j.val = z.val →
      {c : D.moduli 2 ![i, j] z //
        nonconstantTriangleDiscs (discs 2 ![i, j] z c) = []} ≃ Cup.FlowFibre i j z) :
    Pearl.TrineCupAtZeroClass D hf (Pearl.trineCohomologyBasis (k := K)) := by
  let reduced := fun n x z c ↦ nonconstantTriangleDiscs (discs n x z c)
  apply trineCupAtZeroClass_of_emptyDiscs D reduced hf hJ
    (discClassAccounting_nonconstantDiscs D discs hclass) (nonconstantDiscs_filtered D discs)
  intro i j z h
  rw [Nat.card_congr (eCup i j z h), Cup.card_flowFibre i j z h]
  rfl

end OperationFamily

end JainFirst.PaperFaithful.Pearl2
