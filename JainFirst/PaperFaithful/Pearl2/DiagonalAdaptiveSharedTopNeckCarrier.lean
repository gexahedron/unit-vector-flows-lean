module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopNeck
public import JainFirst.PaperFaithful.Pearl2.RegularityEvaluation
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopNeck
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryY
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryInputRays
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.TopUnaryPhase
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveFlags
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all JainFirst.Floer.Disc

/-! The fixed-length neck carrier is exhausted by the actual phase-zero or finite-length model. -/

public noncomputable section

open Bundle Filter Function Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open MorseCarriers TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)

theorem zero_mem_neck (length : Ici (0 : ℝ)) : (0 : ℝ) ∈ Icc 0 length.val :=
  ⟨le_rfl, length.property⟩

theorem terminal_mem_neck (length : Ici (0 : ℝ)) : length.val ∈ Icc 0 length.val :=
  ⟨length.property, le_rfl⟩

private theorem neckIntegral (a : ℝ) (q : TrineLevel) (L : Ici (0 : ℝ)) :
    IsMIntegralCurveOn (fun t ↦ (t, sharedBinaryInputFamily a t q))
      (timeDependentSuspensionField (sharedBinaryInputField a)) (Icc 0 L.val) := by
  have h : IsMIntegralCurveOn (fun t ↦ (t, sharedBinaryInputFamily a t q))
      (timeDependentSuspensionField (sharedBinaryInputField a)) (Ici 0) := by
    apply SharedBinaryInputRay.lift_solution
    intro t _
    exact (sharedBinaryInputCurve_solves a t q).hasMFDerivWithinAt
  exact h.mono (fun _ ht ↦ ht.1)

/-- The actual two exterior half-rays, finite inserted trajectory, and
one marked disc quotient with the physical attaching evaluation. The
suspension curve records the same non-autonomous derivative and its clock. -/
structure SharedTopNeckFibre (exterior : Fin 2) (i : Fin 3) (length : Ici (0 : ℝ)) where
  node : TrineLevel
  exteriorInput : SharedBinaryInputRay (sharedBinaryCoefficient exterior) node p₃
  output : BackwardEdge trineAdaptiveField node p₃
  edge : Icc (0 : ℝ) length.val → TrineLevel
  leaf : DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)
  start : edge ⟨0, zero_mem_neck length⟩ = node
  terminal : edge ⟨length.val, terminal_mem_neck length⟩ = DiscModuli.eval 0 leaf
  solves : IsMIntegralCurveOn (fun t ↦ (t, extendCurve (zero_mem_neck length) edge t))
    (timeDependentSuspensionField (sharedBinaryInputField (sharedBinaryCoefficient exterior.rev))) (Icc 0 length.val)

private def exterior_ray (exterior : Fin 2) :
    SharedBinaryInputRay (sharedBinaryCoefficient exterior) (sharedTopBinaryY exterior).node p₃ := by
  have u := (sharedTopBinaryY exterior).input exterior
  rw [sharedTopBinaryInputs, ite_eq_left rfl] at u
  exact u

def sharedTopNeckModel (exterior : Fin 2) (i : Fin 3) (length : Ici (0 : ℝ)) :
    SharedTopNeckFibre exterior i length where
  node := (sharedTopBinaryY exterior).node
  exteriorInput := exterior_ray exterior
  output := (sharedTopBinaryY exterior).output
  edge t := sharedTopNeckCurve exterior t.val
  leaf := Quotient.mk _ (sharedTopNeckLeaf exterior i length.val)
  start := sharedTopNeckCurve_start exterior
  terminal := (sharedTopNeckLeaf_eval exterior i length.val).symm
  solves := by
    refine (neckIntegral (sharedBinaryCoefficient exterior.rev) (sharedNeckPreimage exterior) length).congr ?_
    intro t ht
    refine Prod.ext rfl ?_
    change extendCurve (zero_mem_neck length)
      (fun s : Icc (0 : ℝ) length.val ↦ sharedTopNeckCurve exterior s.val) t =
      sharedTopNeckCurve exterior t
    exact extendCurve_apply _ _ ht

namespace SharedTopNeckFibre

variable {exterior : Fin 2} {i : Fin 3} {length : Ici (0 : ℝ)}

theorem node_eq (u : SharedTopNeckFibre exterior i length) : u.node = (sharedTopBinaryY exterior).node := by
  let e := sharedBinaryMove (sharedBinaryCoefficient exterior)
  have hp := input_start_eq_top ((trineAdaptive_same_stable 3 _).1 u.exteriorInput.original_stable)
  exact (e.apply_symm_apply u.node).symm.trans (congrArg e hp)

theorem edge_eqOn (u : SharedTopNeckFibre exterior i length) :
    EqOn (extendCurve (zero_mem_neck length) u.edge) (sharedTopNeckCurve exterior) (Icc 0 length.val) := by
  have hv := neckIntegral (sharedBinaryCoefficient exterior.rev) (sharedNeckPreimage exterior) length
  have h0 : extendCurve (zero_mem_neck length) u.edge 0 = sharedTopNeckCurve exterior 0 :=
    (extendCurve_apply _ _ (zero_mem_neck length)).trans
      (u.start.trans (u.node_eq.trans (sharedTopNeckCurve_start exterior).symm))
  have he := u.solves.eqOn_of_isPreconnected hv isPreconnected_Icc (zero_mem_neck length)
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    (fun _ _ ↦ (contMDiff_timeDependentSuspensionField ((sharedBinaryInputField_smooth _).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞))).contMDiffAt) (Prod.ext rfl h0)
  intro t ht
  exact congrArg Prod.snd (he ht)

theorem leaf_eq (u : SharedTopNeckFibre exterior i length) :
    u.leaf = Quotient.mk _ (sharedTopNeckLeaf exterior i length.val) := by
  apply (triangleClassEvaluation_bijective i).injective
  have h := u.edge_eqOn (terminal_mem_neck length)
  rw [extendCurve_apply _ _ (terminal_mem_neck length), u.terminal] at h
  exact h.trans (sharedTopNeckLeaf_eval exterior i length.val).symm

private theorem ext_physical {u v : SharedTopNeckFibre exterior i length}
    (hn : u.node = v.node) (he : u.edge = v.edge) (hd : u.leaf = v.leaf) : u = v := by
  obtain ⟨p, uI, uO, uE, d, uS, uT, hu⟩ := u
  obtain ⟨q, vI, vO, vE, e, vS, vT, hv⟩ := v
  change p = q at hn
  change uE = vE at he
  change d = e at hd
  cases hn
  cases he
  cases hd
  rw [SharedBinaryInputRay.eq_of_same_node uI vI,
    HalfTrajectory.eq_of_same_node trineAdaptiveField_adapted isPreconnected_Iic uO vO]

/-- Every finite neck with the chosen datum has the explicit actual
holomorphic leaf and constituent curves. -/
theorem eq_model (u : SharedTopNeckFibre exterior i length) :
    u = sharedTopNeckModel exterior i length := by
  refine ext_physical ?_ ?_ ?_
  · change u.node = (sharedTopBinaryY exterior).node
    exact u.node_eq
  · funext t
    change u.edge t = sharedTopNeckCurve exterior t.val
    have he := u.edge_eqOn t.property
    rwa [extendCurve_apply _ _ t.property] at he
  · change u.leaf = Quotient.mk _ (sharedTopNeckLeaf exterior i length.val)
    exact u.leaf_eq

end SharedTopNeckFibre

/-- The full physical inserted-neck stratum has exactly its nonnegative
length coordinate, including its zero-length seam. -/
def sharedTopNeckLengthEquiv (exterior : Fin 2) (i : Fin 3) :
    (Σ length : Ici (0 : ℝ), SharedTopNeckFibre exterior i length) ≃ Ici (0 : ℝ) where
  toFun := Sigma.fst
  invFun L := ⟨L, sharedTopNeckModel exterior i L⟩
  left_inv u := congrArg (Sigma.mk u.1) u.2.eq_model.symm
  right_inv _ := rfl

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
