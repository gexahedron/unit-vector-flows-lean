module

public import JainFirst.Pairwise.HamiltonianImageStripData
public import Mathlib.Topology.ContinuousMap.Compact
import all JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Actual compactified strips in the final-time Hamiltonian frame

The mutually inverse time maps act on the literal compactified square. Their
common derivative calculation proves covariance of the Floer equation and
pointwise equality of the geometric energy densities. The upper boundary
remains fixed and the lower boundary moves to its time-one image.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Floer.V4

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (P : StripData form) (hform : form.IsNondegenerate)

local notation "Q" => ChordInterval × ChordInterval
local notation "S" => 𝓘(ℝ, ℝ × ℝ)

/-- Flow a compactified square pointwise at a continuous choice of times. -/
def chordFrameMap (times : ℝ → ℝ × ℝ) (ht : Continuous times) (u : C(Q, M)) : C(Q, M) where
  toFun q := chordFlow P (times q.2.val).1 (times q.2.val).2 (u q)
  continuous_toFun := (chordFlow_contMDiff P hform).continuous.comp
    ((ht.comp (continuous_subtype_val.comp continuous_snd)).prodMk u.continuous)

/-- Move a physical strip to the final frame. -/
def chordToFinalMap (u : C(Q, M)) : C(Q, M) :=
  chordFrameMap P hform (fun t ↦ (t, 1)) (continuous_id.prodMk continuous_const) u

/-- Move a final-frame strip back to the original physical coordinates. -/
def chordFromFinalMap (v : C(Q, M)) : C(Q, M) :=
  chordFrameMap P hform (fun t ↦ (1, t)) (continuous_const.prodMk continuous_id) v

@[simp] theorem chordToFinalMap_apply (u : C(Q, M)) (q : Q) :
    chordToFinalMap P hform u q = chordFlow P q.2.val 1 (u q) := rfl

@[simp] theorem chordFromFinalMap_apply (v : C(Q, M)) (q : Q) :
    chordFromFinalMap P hform v q = chordFlow P 1 q.2.val (v q) := rfl

@[simp] theorem chordFromFinalMap_toFinal (u : C(Q, M)) :
    chordFromFinalMap P hform (chordToFinalMap P hform u) = u := by
  ext q
  simp only [chordFromFinalMap_apply, chordToFinalMap_apply, chordFlow_trans P hform, chordFlow_self]

@[simp] theorem chordToFinalMap_fromFinal (v : C(Q, M)) :
    chordToFinalMap P hform (chordFromFinalMap P hform v) = v := by
  ext q
  simp only [chordFromFinalMap_apply, chordToFinalMap_apply, chordFlow_trans P hform, chordFlow_self]

/-- The transformation is continuous for the existing compact-open topology. -/
theorem continuous_chordFrameMap (times : ℝ → ℝ × ℝ) (ht : Continuous times) :
    Continuous (chordFrameMap P hform times ht : C(Q, M) → C(Q, M)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(Q, M) × Q ↦
    chordFlow P (times p.2.2.val).1 (times p.2.2.val).2 (p.1 p.2))
  exact (chordFlow_contMDiff P hform).continuous.comp
    ((ht.comp (continuous_subtype_val.comp continuous_snd.snd)).prodMk continuous_eval)

/-- The original compactification and the final one are homeomorphic by the
actual time maps, before restricting to the solution spaces. -/
def chordFinalMapHomeomorph : C(Q, M) ≃ₜ C(Q, M) where
  toFun := chordToFinalMap P hform
  invFun := chordFromFinalMap P hform
  left_inv := chordFromFinalMap_toFinal P hform
  right_inv := chordToFinalMap_fromFinal P hform
  continuous_toFun := continuous_chordFrameMap P hform (fun t ↦ (t, 1))
    (continuous_id.prodMk continuous_const)
  continuous_invFun := continuous_chordFrameMap P hform (fun t ↦ (1, t))
    (continuous_const.prodMk continuous_id)

private theorem stripMap_chordFrameMap (times : ℝ → ℝ × ℝ) (ht : Continuous times)
    (u : C(Q, M)) {z : ℝ × ℝ} (hz : z ∈ closedStrip) :
    stripMap (chordFrameMap P hform times ht u) z =
      chordFlow P (times z.2).1 (times z.2).2 (stripMap u z) := by
  have ht' := congrArg Subtype.val
    (show chordParameter z.2 = ⟨z.2, hz⟩ from projIcc_of_mem zero_le_one hz)
  change chordFlow P (times (chordParameter z.2).val).1 (times (chordParameter z.2).val).2
    (stripMap u z) = _
  rw [ht']

theorem stripMap_chordFromFinalMap (v : C(Q, M)) {z : ℝ × ℝ} (hz : z ∈ closedStrip) :
    stripMap (chordFromFinalMap P hform v) z = chordFlow P 1 z.2 (stripMap v z) :=
  stripMap_chordFrameMap P hform _ _ v hz

private theorem chordFrameMap_smooth (times : ℝ → ℝ × ℝ) (ht : ContDiff ℝ ∞ times)
    (u : C(Q, M)) (hu : ContMDiffOn S I ∞ (stripMap u) closedStrip) :
    ContMDiffOn S I ∞ (stripMap (chordFrameMap P hform times ht.continuous u)) closedStrip := by
  have h₁ : ContMDiff S (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (fun z : ℝ × ℝ ↦ times z.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (ht.comp contDiff_snd).contMDiff
  apply ((chordFlow_contMDiff P hform).comp_contMDiffOn (h₁.contMDiffOn.prodMk hu)).congr
  intro z hz
  exact stripMap_chordFrameMap P hform times ht.continuous u hz

theorem chordToFinalMap_smooth (u : C(Q, M))
    (hu : ContMDiffOn S I ∞ (stripMap u) closedStrip) :
    ContMDiffOn S I ∞ (stripMap (chordToFinalMap P hform u)) closedStrip :=
  chordFrameMap_smooth P hform _ (contDiff_id.prodMk contDiff_const) u hu

theorem chordFromFinalMap_smooth (v : C(Q, M))
    (hv : ContMDiffOn S I ∞ (stripMap v) closedStrip) :
    ContMDiffOn S I ∞ (stripMap (chordFromFinalMap P hform v)) closedStrip :=
  chordFrameMap_smooth P hform _ (contDiff_const.prodMk contDiff_id) v hv

/-- Under reinsertion of the Hamiltonian, the actual two derivatives are
transported by the same symplectic differential. -/
theorem chordFromFinalMap_derivatives (v : C(Q, M))
    (hv : ContMDiffOn S I ∞ (stripMap v) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    let e := chordFinalFrameTransport P hform (stripMap v z) z.2
    (mfderiv S I (stripMap (chordFromFinalMap P hform v)) z (1, 0) : E) =
        e (mfderiv S I (stripMap v) z (1, 0)) ∧
      (stripTimeDerivative P (chordFromFinalMap P hform v) z : E) =
        e (mfderiv S I (stripMap v) z (0, 1)) := by
  let w := fun q : ℝ × ℝ ↦ chordFlow P 1 q.2 (stripMap v q)
  have hn : openStrip ∈ 𝓝 z := (isOpen_Ioo.preimage continuous_snd).mem_nhds hz
  have hw : w =ᶠ[𝓝 z] stripMap (chordFromFinalMap P hform v) := by
    filter_upwards [hn] with q hq
    exact (stripMap_chordFromFinalMap P hform v (Ioo_subset_Icc_self hq)).symm
  have hvm : MDifferentiableAt S I (stripMap v) z :=
    (hv.mdifferentiableOn (by simp)).mdifferentiableAt
      (mem_of_superset hn (fun _ hq ↦ Ioo_subset_Icc_self hq))
  have hτ : HasMFDerivAt S 𝓘(ℝ) Prod.snd z
      (ContinuousLinearMap.snd ℝ ℝ ℝ) := hasMFDerivAt_iff_hasFDerivAt.2 hasFDerivAt_snd
  have hD := (hasMFDerivAt_timeDependentFlowOf_comp
    (chordVectorField_complete P hform) ((chordVectorField_smooth P hform).of_le (by simp))
    hτ hvm.hasMFDerivAt 1).mfderiv
  have hDz (a : TangentSpace S z) :
      (mfderiv S I (stripMap (chordFromFinalMap P hform v)) z a : E) =
        (mfderiv I I (chordFlow P 1 z.2) (stripMap v z)
          (mfderiv S I (stripMap v) z a) : E) +
          (show ℝ × ℝ from a).2 • (chordVectorField P z.2 (w z) : E) := by
    have hW : (mfderiv S I w z a : E) =
        mfderiv S I (stripMap (chordFromFinalMap P hform v)) z a :=
      DFunLike.congr_fun (hw.mfderiv_eq (I := S) (I' := I)) a
    exact hW.symm.trans (DFunLike.congr_fun hD a)
  constructor
  · rw [chordFinalFrameTransport_apply]
    simpa only [zero_smul, add_zero] using hDz (1, 0)
  · rw [chordFinalFrameTransport_apply]
    have ht := hDz (0, 1)
    change (mfderiv S I (stripMap (chordFromFinalMap P hform v)) z (0, 1) : E) -
      (chordVectorField P z.2 (stripMap (chordFromFinalMap P hform v) z) : E) = _
    have hx : (chordVectorField P z.2 (w z) : E) =
        chordVectorField P z.2 (stripMap (chordFromFinalMap P hform v) z) :=
      congrArg (fun x ↦ (chordVectorField P z.2 x : E)) hw.eq_of_nhds
    rw [ht, hx, one_smul, add_sub_cancel_right]

variable [I.Boundaryless] (hω : form.IsSymplectic)

/-- The residual of a compactified map in the prescribed native equation. -/
def chordFrameResidual (D : StripData form) (u : C(Q, M)) (z : ℝ × ℝ) : E :=
  mfderiv S I (stripMap u) z (1, 0) +
    D.complexStructure.tangentEndomorphism (z.2, stripMap u z) (stripTimeDerivative D u z)

/-- The equation in the final frame is equivalent to the original physical
Hamiltonian equation, with neither regularity nor finite energy assumed. -/
theorem chordFromFinalMap_residual_eq_zero_iff (v : C(Q, M))
    (hv : ContMDiffOn S I ∞ (stripMap v) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    chordFrameResidual P (chordFromFinalMap P hω.isNondegenerate v) z = 0 ↔
      chordFrameResidual (chordFinalFrameData P hω) v z = 0 := by
  let e : E ≃L[ℝ] E := chordFinalFrameTransport P hω.isNondegenerate (stripMap v z) z.2
  obtain ⟨hs, ht⟩ := chordFromFinalMap_derivatives P hω.isNondegenerate v hv hz
  have hp := stripMap_chordFromFinalMap P hω.isNondegenerate v (Ioo_subset_Icc_self hz)
  have hres : chordFrameResidual P (chordFromFinalMap P hω.isNondegenerate v) z =
      e (chordFrameResidual (chordFinalFrameData P hω) v z) := by
    unfold chordFrameResidual
    rw [chordFinalFrameData_timeDerivative, map_add]
    change _ = _ + e (e.symm (P.complexStructure.tangentEndomorphism
      (z.2, chordFlow P 1 z.2 (stripMap v z)) (e (mfderiv S I (stripMap v) z (0, 1)))))
    rw [e.apply_symm_apply]
    have he : (stripMap (chordFromFinalMap P hω.isNondegenerate v) z,
        (mfderiv S I (stripMap (chordFromFinalMap P hω.isNondegenerate v)) z (1, 0) : E),
        (stripTimeDerivative P (chordFromFinalMap P hω.isNondegenerate v) z : E)) =
        (chordFlow P 1 z.2 (stripMap v z), e (mfderiv S I (stripMap v) z (1, 0)),
          e (mfderiv S I (stripMap v) z (0, 1))) :=
      Prod.ext hp (Prod.ext hs ht)
    exact congrArg (fun q : M × E × E ↦ Add.add (α := E) q.2.1
      (P.complexStructure.tangentEndomorphism (z.2, q.1) q.2.2)) he
  constructor
  · intro h
    apply e.injective
    exact hres.symm.trans (h.trans e.map_zero.symm)
  · intro h
    rw [hres, h, map_zero]

/-- The energy density is unchanged, with the original native normalization. -/
theorem chordFromFinalMap_density (v : C(Q, M))
    (hv : ContMDiffOn S I ∞ (stripMap v) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripDensity P (chordFromFinalMap P hω.isNondegenerate v) z =
      stripDensity (chordFinalFrameData P hω) v z := by
  obtain ⟨hs, ht⟩ := chordFromFinalMap_derivatives P hω.isNondegenerate v hv hz
  have hp := stripMap_chordFromFinalMap P hω.isNondegenerate v (Ioo_subset_Icc_self hz)
  unfold stripDensity
  rw [chordFinalFrameData_timeDerivative]
  let e : E ≃L[ℝ] E := chordFinalFrameTransport P hω.isNondegenerate (stripMap v z) z.2
  let a : E := mfderiv S I (stripMap v) z (1, 0)
  let b : E := mfderiv S I (stripMap v) z (0, 1)
  have he : (stripMap (chordFromFinalMap P hω.isNondegenerate v) z,
      (mfderiv S I (stripMap (chordFromFinalMap P hω.isNondegenerate v)) z (1, 0) : E),
      (stripTimeDerivative P (chordFromFinalMap P hω.isNondegenerate v) z : E)) =
      (chordFlow P 1 z.2 (stripMap v z), e a, e b) :=
    Prod.ext hp (Prod.ext hs ht)
  exact (congrArg (fun q : M × E × E ↦ form.eval₂ q.1 q.2.1 q.2.2) he).trans
    (chordFinalFrameTransport_area P hω (stripMap v z) z.2 a b)

end JainFirst.Floer.V4
