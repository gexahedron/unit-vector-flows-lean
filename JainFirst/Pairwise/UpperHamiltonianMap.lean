module

public import JainFirst.Pairwise.UpperHamiltonianChord
public import JainFirst.Pairwise.HamiltonianImageStripMaps
import all JainFirst.Pairwise.HamiltonianImageStripMaps
import all JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! # Exact covariance of the strip equation and density under upper transport -/

public noncomputable section

open Bundle Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4.UpperTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (A P : StripData form) (hform : form.IsNondegenerate)

local notation "Q" => ChordInterval × ChordInterval
local notation "S" => 𝓘(ℝ, ℝ × ℝ)

/-- Apply the flow from zero on each transverse slice. -/
@[expose] def forward (v : C(Q, M)) :=
  chordFrameMap A hform (fun t ↦ (0, t)) (continuous_const.prodMk continuous_id) v

/-- Apply the inverse time map on each transverse slice. -/
@[expose] def backward (v : C(Q, M)) :=
  chordFrameMap A hform (fun t ↦ (t, 0)) (continuous_id.prodMk continuous_const) v

@[simp] theorem forward_apply (u : C(Q, M)) (q : Q) :
    forward A hform u q = chordFlow A 0 q.2.val (u q) := rfl

@[simp] theorem backward_apply (u : C(Q, M)) (q : Q) :
    backward A hform u q = chordFlow A q.2.val 0 (u q) := rfl

@[simp] theorem backward_forward (u : C(Q, M)) :
    backward A hform (forward A hform u) = u := by
  ext q
  simp only [forward_apply, backward_apply, chordFlow_trans A hform, chordFlow_self]

@[simp] theorem forward_backward (u : C(Q, M)) :
    forward A hform (backward A hform u) = u := by
  ext q
  simp only [forward_apply, backward_apply, chordFlow_trans A hform, chordFlow_self]

theorem stripMap_forward (v : C(Q, M)) {z : ℝ × ℝ} (hz : z ∈ closedStrip) :
    stripMap (forward A hform v) z = chordFlow A 0 z.2 (stripMap v z) :=
  stripMap_chordFrameMap A hform _ _ v hz

theorem forward_smooth (v : C(Q, M)) (hv : ContMDiffOn S I ∞ (stripMap v) closedStrip) :
    ContMDiffOn S I ∞ (stripMap (forward A hform v)) closedStrip :=
  chordFrameMap_smooth A hform _ (contDiff_const.prodMk contDiff_id) v hv

theorem backward_smooth (v : C(Q, M)) (hv : ContMDiffOn S I ∞ (stripMap v) closedStrip) :
    ContMDiffOn S I ∞ (stripMap (backward A hform v)) closedStrip :=
  chordFrameMap_smooth A hform _ (contDiff_id.prodMk contDiff_const) v hv

variable [I.Boundaryless] (hω : form.IsSymplectic)
local notation "nd" => hω.isNondegenerate
local notation "B" => upperFrameData A P hω

/-- Both derivatives, with the time derivative corrected by the transformed
Hamiltonian, are the images of their original counterparts. -/
theorem forward_derivatives (v : C(Q, M))
    (hv : ContMDiffOn S I ∞ (stripMap v) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    let T := mfderiv I I (chordFlow A 0 z.2) (stripMap v z)
    (mfderiv S I (stripMap (forward A nd v)) z (1, 0) : E) =
        T (mfderiv S I (stripMap v) z (1, 0)) ∧
      (stripTimeDerivative B (forward A nd v) z : E) =
        T (stripTimeDerivative P v z) := by
  let w := fun q : ℝ × ℝ ↦ chordFlow A 0 q.2 (stripMap v q)
  have hn : openStrip ∈ 𝓝 z := (isOpen_Ioo.preimage continuous_snd).mem_nhds hz
  have hw : w =ᶠ[𝓝 z] stripMap (forward A nd v) := by
    filter_upwards [hn] with q hq
    exact (stripMap_forward A nd v (Ioo_subset_Icc_self hq)).symm
  have hvm : MDifferentiableAt S I (stripMap v) z :=
    (hv.mdifferentiableOn (by simp)).mdifferentiableAt
      (mem_of_superset hn (fun _ hq ↦ Ioo_subset_Icc_self hq))
  have hτ : HasMFDerivAt S 𝓘(ℝ) Prod.snd z
      (ContinuousLinearMap.snd ℝ ℝ ℝ) := hasMFDerivAt_iff_hasFDerivAt.2 hasFDerivAt_snd
  have hD := (hasMFDerivAt_timeDependentFlowOf_comp
    (chordVectorField_complete A nd) ((chordVectorField_smooth A nd).of_le (by simp))
    hτ hvm.hasMFDerivAt 0).mfderiv
  have hDz (a : TangentSpace S z) :
      (mfderiv S I (stripMap (forward A nd v)) z a : E) =
        (mfderiv I I (chordFlow A 0 z.2) (stripMap v z)
          (mfderiv S I (stripMap v) z a) : E) +
          (show ℝ × ℝ from a).2 • (chordVectorField A z.2 (w z) : E) := by
    have hW : (mfderiv S I w z a : E) =
        mfderiv S I (stripMap (forward A nd v)) z a :=
      DFunLike.congr_fun (hw.mfderiv_eq (I := S) (I' := I)) a
    exact hW.symm.trans (DFunLike.congr_fun hD a)
  constructor
  · simpa only [zero_smul, add_zero] using hDz (1, 0)
  · change (mfderiv S I (stripMap (forward A nd v)) z (0, 1) : E) -
      (chordVectorField B z.2 (stripMap (forward A nd v) z) : E) = _
    rw [hDz (0, 1), one_smul]
    have he : (chordVectorField B z.2 (stripMap (forward A nd v) z) : E) =
        chordVectorField B z.2 (chordFlow A 0 z.2 (stripMap v z)) :=
      congrArg (fun x ↦ (chordVectorField B z.2 x : E)) hw.eq_of_nhds.symm
    rw [he, upper_velocity_forward, add_sub_add_right_eq_sub]
    unfold stripTimeDerivative
    rw [map_sub]
    rfl

omit [I.Boundaryless] in
private theorem reverse_forward_tangent (t : ℝ) (x : M) (a : E) :
    (upperInverseTangent A hform (chordFlow A 0 t x) t
      (mfderiv I I (chordFlow A 0 t) x a) : E) = a := by
  let y := chordFlow A 0 t x
  let e : E ≃L[ℝ] E := upperInverseTangent A hform y t
  have he : (e.symm a : E) = mfderiv I I (chordFlow A 0 t) x a := by
    have hh : (e.symm a : E) =
        mfderiv I I (chordFlow A 0 t) (chordFlow A t 0 y) a :=
      upperInverseTangent_symm_apply A hform y t a
    have hy : chordFlow A t 0 y = x := by
      unfold y
      rw [chordFlow_trans A hform, chordFlow_self]
    rw [hy] at hh
    exact hh
  rw [← he]
  exact e.apply_symm_apply _

theorem forward_equation (v : C(Q, M))
    (hv : ContMDiffOn S I ∞ (stripMap v) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    chordFrameResidual B (forward A nd v) z = 0 ↔
      chordFrameResidual P v z = 0 := by
  obtain ⟨hs, ht⟩ := forward_derivatives A P hω v hv hz
  have hp := stripMap_forward A nd v (Ioo_subset_Icc_self hz)
  let y := stripMap (forward A nd v) z
  let e : E ≃L[ℝ] E := upperInverseTangent A nd y z.2
  have he (a : E) : e (mfderiv I I (chordFlow A 0 z.2) (stripMap v z) a) = a := by
    unfold e y
    rw [hp]
    exact reverse_forward_tangent A nd z.2 (stripMap v z) a
  have hy : chordFlow A z.2 0 y = stripMap v z := by
    unfold y
    rw [hp, chordFlow_trans A nd, chordFlow_self]
  have hres : e (chordFrameResidual B (forward A nd v) z) = chordFrameResidual P v z := by
    have hJ (a : E) : e ((B).complexStructure.tangentEndomorphism (z.2, y) a) =
        P.complexStructure.tangentEndomorphism (z.2, stripMap v z) (e a) := by
      have hh : e ((B).complexStructure.tangentEndomorphism (z.2, y) a) =
          P.complexStructure.tangentEndomorphism (z.2, chordFlow A z.2 0 y) (e a) :=
        upper_complex A P hω y z.2 a
      rw [hy] at hh
      exact hh
    unfold chordFrameResidual
    rw [map_add, hs, he, hJ, ht, he]
  rw [← hres, map_eq_zero_iff e e.injective]

theorem forward_density (v : C(Q, M))
    (hv : ContMDiffOn S I ∞ (stripMap v) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripDensity B (forward A nd v) z = stripDensity P v z := by
  obtain ⟨hs, ht⟩ := forward_derivatives A P hω v hv hz
  have hp := stripMap_forward A nd v (Ioo_subset_Icc_self hz)
  let x := stripMap v z
  let T := mfderiv I I (chordFlow A 0 z.2) x
  let a : E := mfderiv S I (stripMap v) z (1, 0)
  let b : E := stripTimeDerivative P v z
  have he : (stripMap (forward A nd v) z,
      (mfderiv S I (stripMap (forward A nd v)) z (1, 0) : E),
      (stripTimeDerivative B (forward A nd v) z : E)) =
      (chordFlow A 0 z.2 x, T a, T b) := Prod.ext hp (Prod.ext hs ht)
  refine (congrArg (fun q : M × E × E ↦ form.eval₂ q.1 q.2.1 q.2.2) he).trans ?_
  have h := congrArg (fun α : RoughForm I M ℝ 2 ↦ α x ![a, b])
    (chordFinalFrame_flow_mpullback A hω 0 z.2)
  change form.eval₂ (chordFlow A 0 z.2 x) (T a) (T b) = form.eval₂ x a b
  simp only [mpullback_apply] at h
  simp only [SmoothBundleForm.eval₂_apply]
  convert h using 2
  ext i
  fin_cases i <;> simp [T]

end JainFirst.Floer.V4.UpperTransport
