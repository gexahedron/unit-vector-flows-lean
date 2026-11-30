module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopNeckCarrier
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopNeckCarrier
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryY
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryShearField
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveFlags
import all JainFirst.PaperFaithful.Pearl2.RegularityEvaluation
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all TauCeti.Geometry.Manifold.Flow.TimeDependent

/-! The actual ordered minimum seam extends by a unique stationary inserted neck
and the same normalized marked disc at every length. -/

public noncomputable section

open Bundle Filter Function Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryCarrier FirstUnaryMarkCollision MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

local notation "p₀" => trineShearMorsePoint (0 : Fin 4)

private theorem constant_minimum (a t : ℝ) : sharedBinaryInputFamily a t p₀ = p₀ := by
  change sharedBinaryMove (a * topCommonTimeCut t) (trineAdaptiveField_adapted.flow t p₀) = p₀
  rw [trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero (trineShearMorsePoint_critical 0),
    sharedBinaryMove_minimum]

/-- The two exterior rays, ordered finite inserted edge, and normalized
one-marked leaf in the minimum collision stratum. -/
structure SharedMinimumNeckFibre (upper : Bool) (i : Fin 3) (L : Ici (0 : ℝ)) where
  node : TrineLevel
  input : SharedBinaryInputRay (sharedBinaryCoefficient (nodeSlot upper).rev) node p₀
  output : BackwardEdge trineAdaptiveField node p₀
  edge : Icc (0 : ℝ) L.val → TrineLevel
  leaf : DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)
  start : edge ⟨0, zero_mem_neck L⟩ = node
  terminal : edge ⟨L.val, terminal_mem_neck L⟩ = DiscModuli.eval 0 leaf
  solves : IsMIntegralCurveOn (fun t ↦ (t, extendCurve (zero_mem_neck L) edge t))
    (timeDependentSuspensionField (sharedBinaryInputField (sharedBinaryCoefficient (nodeSlot upper)))) (Icc 0 L.val)

private theorem stationaryNeckIntegral (upper : Bool) (L : Ici (0 : ℝ)) :
    IsMIntegralCurveOn (fun t ↦ (t, p₀))
      (timeDependentSuspensionField (sharedBinaryInputField (sharedBinaryCoefficient (nodeSlot upper)))) (Icc 0 L.val) := by
  apply (neckIntegral (sharedBinaryCoefficient (nodeSlot upper)) p₀ L).congr
  intro t _
  exact Prod.ext rfl (constant_minimum _ _).symm

private def minimumExterior (upper : Bool) :
    SharedBinaryInputRay (sharedBinaryCoefficient (nodeSlot upper).rev) p₀ p₀ := by
  have h : (![0, 0] : Fin 2 → Fin 4) (nodeSlot upper).rev = 0 := by cases upper <;> rfl
  exact Eq.rec (motive := fun k _ ↦
    SharedBinaryInputRay (sharedBinaryCoefficient (nodeSlot upper).rev) p₀ (trineShearMorsePoint k))
      (sharedMinimumY.input (nodeSlot upper).rev) h

def sharedMinimumNeckModel (upper : Bool) (i : Fin 3) (L : Ici (0 : ℝ)) :
    SharedMinimumNeckFibre upper i L where
  node := p₀
  input := minimumExterior upper
  output := sharedMinimumY.output
  edge _ := p₀
  leaf := Quotient.mk _ (triangleNormalizedDisc i p₀)
  start := rfl
  terminal := by
    change p₀ = (triangleNormalizedDisc i p₀).map.val.eval ((triangleNormalizedDisc i p₀).mark 0)
    rw [triangleNormalizedDisc_firstMark, triangleNormalizedDisc_evaluation]
  solves := by
    refine (stationaryNeckIntegral upper L).congr ?_
    intro t ht
    refine Prod.ext rfl ?_
    change extendCurve (zero_mem_neck L) (fun _ : Icc (0 : ℝ) L.val ↦ p₀) t = p₀
    exact extendCurve_apply _ _ ht

namespace SharedMinimumNeckFibre

variable {upper : Bool} {i : Fin 3} {L : Ici (0 : ℝ)}

theorem node_eq (u : SharedMinimumNeckFibre upper i L) : u.node = p₀ := by
  have h := Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineAdaptiveField_adapted
    isPreconnected_Iic u.output (Iic_mem_atBot 0))
  rw [trineAdaptive_same_unstable, unstableSet_minimum, mem_singleton_iff] at h
  exact h

theorem edge_eq (u : SharedMinimumNeckFibre upper i L) (t : Icc (0 : ℝ) L.val) : u.edge t = p₀ := by
  have h0 : extendCurve (zero_mem_neck L) u.edge 0 = p₀ :=
    (extendCurve_apply _ _ (zero_mem_neck L)).trans (u.start.trans u.node_eq)
  have he := u.solves.eqOn_of_isPreconnected (stationaryNeckIntegral upper L) isPreconnected_Icc
    (zero_mem_neck L) (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    (fun _ _ ↦ (contMDiff_timeDependentSuspensionField ((sharedBinaryInputField_smooth _).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞))).contMDiffAt) (Prod.ext rfl h0)
  have h := congrArg Prod.snd (he t.property)
  change extendCurve (zero_mem_neck L) u.edge t.val = p₀ at h
  rwa [extendCurve_apply _ _ t.property] at h

theorem leaf_eq (u : SharedMinimumNeckFibre upper i L) :
    u.leaf = Quotient.mk _ (triangleNormalizedDisc i p₀) := by
  apply (triangleClassEvaluation_bijective i).injective
  calc
    DiscModuli.eval 0 u.leaf = u.edge ⟨L.val, terminal_mem_neck L⟩ := u.terminal.symm
    _ = p₀ := u.edge_eq _
    _ = _ := by
      change p₀ = (triangleNormalizedDisc i p₀).map.val.eval ((triangleNormalizedDisc i p₀).mark 0)
      rw [triangleNormalizedDisc_firstMark, triangleNormalizedDisc_evaluation]

theorem eq_model (u : SharedMinimumNeckFibre upper i L) : u = sharedMinimumNeckModel upper i L := by
  obtain ⟨q, hi, ho, e, d, hs, ht, hd⟩ := u
  have hn : q = p₀ := node_eq ⟨q, hi, ho, e, d, hs, ht, hd⟩
  have he : e = fun _ ↦ p₀ := funext (edge_eq ⟨q, hi, ho, e, d, hs, ht, hd⟩)
  have hl : d = Quotient.mk _ (triangleNormalizedDisc i p₀) := leaf_eq ⟨q, hi, ho, e, d, hs, ht, hd⟩
  subst q e d
  have hir := SharedBinaryInputRay.eq_of_same_node hi (minimumExterior upper)
  have hor := HalfTrajectory.eq_of_same_node trineAdaptiveField_adapted isPreconnected_Iic ho sharedMinimumY.output
  subst hi ho
  rfl

end SharedMinimumNeckFibre

/-- Every minimum inserted neck has its actual length as its sole parameter. -/
def sharedMinimumNeckLengthEquiv (upper : Bool) (i : Fin 3) :
    (Σ L : Ici (0 : ℝ), SharedMinimumNeckFibre upper i L) ≃ Ici (0 : ℝ) where
  toFun := Sigma.fst
  invFun L := ⟨L, sharedMinimumNeckModel upper i L⟩
  left_inv u := congrArg (Sigma.mk u.1) u.2.eq_model.symm
  right_inv _ := rfl

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
