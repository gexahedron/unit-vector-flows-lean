module

public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all JainFirst.Native.BlockF2ClosedCore

/-!
# First chain rule for the genuine perturbed strip residual

The derivative of the tube in the fibre direction is exactly the inverse of
its spatial frame. The two derivatives of a represented section therefore
give the actual principal and zeroth-order coefficients of the geometric
Hamiltonian residual.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 120000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Domain" => (StripW1p δ P 4)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

variable (T : SpatialStripTube I (M := M) δ P)
variable (A : PairData (form := form))

/-- The exact principal part at a displaced point in the actual tube. -/
@[expose] def pairPrincipalInFrame (z : Point) (x : E) : E →L[ℝ] E := by
  classical
  exact if hx : x ∈ ball 0 T.radius then
    (T.tube_frame z x hx).toContinuousLinearMap.comp
      ((A.complexStructure.tangentEndomorphism (z.2, T.tube (z, x))).comp
        (T.tube_frame z x hx).symm.toContinuousLinearMap)
    else 0

/-- The exact perturbed geometric residual of a displacement held fixed. -/
@[expose] def pairZerothResidualInFrame (z : Point) (x : E) : E := by
  classical
  exact if hx : x ∈ ball 0 T.radius then
    T.tube_frame z x hx
      (mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, x)) z (1, 0) +
        A.complexStructure.tangentEndomorphism (z.2, T.tube (z, x))
          (mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, x)) z (0, 1) -
            form.hamiltonianVectorField (fun y ↦ A.hamiltonian (z.2, y)) (T.tube (z, x))))
    else 0

omit [IsManifold I ∞ M] in
private theorem mfderiv_tube_composed_section {ξ : Point → E} {z : Point}
    (hz : z ∈ Floer.openStrip) (hξ : DifferentiableAt ℝ ξ z)
    (hx : ξ z ∈ ball 0 T.radius) (a : Point) :
    mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, ξ w)) z a =
      mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, ξ z)) z a +
        (T.tube_frame z (ξ z) hx).symm (fderiv ℝ ξ z a) := by
  let x := ξ z
  let D : (Point × E) →L[ℝ] E := mfderiv 𝓘(ℝ, Point × E) I T.tube (z, x)
  have hT : MDifferentiableAt 𝓘(ℝ, Point × E) I T.tube (z, x) :=
    (T.tube_smooth.mdifferentiableOn (by simp) _ ⟨Ioo_subset_Icc_self hz, hx⟩).mdifferentiableAt
      (prod_mem_nhds (stripClosed_mem_nhds hz) (isOpen_ball.mem_nhds hx))
  have harg : HasFDerivAt (fun w : Point ↦ (w, ξ w))
      ((ContinuousLinearMap.id ℝ Point).prod (fderiv ℝ ξ z)) z :=
    (hasFDerivAt_id z).prodMk hξ.hasFDerivAt
  have hbase : HasFDerivAt (fun w : Point ↦ (w, x)) (ContinuousLinearMap.inl ℝ Point E) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const x z)
  have hfibre : HasFDerivAt (fun q : E ↦ (z, q)) (ContinuousLinearMap.inr ℝ Point E) x :=
    (hasFDerivAt_const z x).prodMk (hasFDerivAt_id x)
  have ha : mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, ξ w)) z a = D (a, fderiv ℝ ξ z a) := by
    have hd := mfderiv_comp z hT harg.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, harg.fderiv] at hd
    exact DFunLike.congr_fun hd a
  have hb : mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, x)) z a = D (a, 0) := by
    have hd := mfderiv_comp z hT hbase.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hbase.fderiv] at hd
    exact DFunLike.congr_fun hd a
  have he (v : E) : (T.tube_frame z x hx).symm v = D (0, v) := by
    rw [T.tube_frame_symm z x hx]
    have hd := mfderiv_comp x hT hfibre.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hfibre.fderiv] at hd
    exact DFunLike.congr_fun hd v
  rw [ha, hb, he]
  change D (a, fderiv ℝ ξ z a) = D (a, 0) + D (0, fderiv ℝ ξ z a)
  calc
    D (a, fderiv ℝ ξ z a) = D ((a, 0) + (0, fderiv ℝ ξ z a)) := by simp
    _ = _ := map_add D _ _

/-- On the actual smooth core, the framed Hamiltonian strip residual has
the exact first chain rule with the true derivative and displacement fields. -/
theorem frame_stripResidual_eq_pairCoefficients {b : Domain} (hb : b ∈ T.core)
    (ξ : Point → E) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (b.val : Point → E × E × E) =ᵐ[μStrip] stripJet δ ξ)
    {z : Point} (hz : z ∈ Floer.openStrip) :
    T.frame b z (stripResidual A (T.map b) z) =
      fderivWithin ℝ ξ Floer.closedStrip z (1, 0) +
        T.pairPrincipalInFrame A z (ξ z) (fderivWithin ℝ ξ Floer.closedStrip z (0, 1)) +
        T.pairZerothResidualInFrame A z (ξ z) := by
  classical
  have hclosed : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have hn := stripClosed_mem_nhds hz
  have hb' := T.core_subset_region hb
  let u := Floer.stripMap (T.map b)
  let x := ξ z
  have hval : T.value b ⟨z, hclosed⟩ = x := T.value_smooth ξ b hξ hjet _
  have hx : x ∈ ball 0 T.radius := hval ▸ T.value_ball hb' ⟨z, hclosed⟩
  have hf : (T.frame b z : E ≃L[ℝ] E) = T.tube_frame z x hx := by
    let fr (q : E) : E ≃L[ℝ] E :=
      if h : q ∈ ball 0 T.radius then T.tube_frame z q h else ContinuousLinearEquiv.refl ℝ E
    have hfr (q : E) (hq : q ∈ ball 0 T.radius) : fr q = T.tube_frame z q hq := by
      simp only [fr, dite_eq_left hq]
    rw [T.frame_eq_tubeFrame hb' hclosed, ← hfr _ (T.value_ball hb' ⟨z, hclosed⟩), hval, hfr x hx]
  have hmap : u =ᶠ[𝓝 z] fun w ↦ T.tube (w, ξ w) := by
    filter_upwards [hn] with w hw
    exact (T.stripMap_eq_tube hb' hw).trans
      (congrArg (fun a ↦ T.tube (w, a)) (T.value_smooth ξ b hξ hjet _))
  have hξd := ((hξ z hclosed).contDiffAt hn).differentiableAt (by simp)
  have hm (a : Point) : (mfderiv 𝓘(ℝ, Point) I u z a : E) =
      mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, x)) z a +
        (T.tube_frame z x hx).symm (fderiv ℝ ξ z a) := by
    rw [hmap.mfderiv_eq]
    exact T.mfderiv_tube_composed_section hz hξd hx a
  have hu : u z = T.tube (z, x) := hmap.self_of_nhds
  let J (m : M) : E →L[ℝ] E := A.complexStructure.tangentEndomorphism (z.2, m)
  let X (m : M) : E := form.hamiltonianVectorField (fun y ↦ A.hamiltonian (z.2, y)) m
  let F : E ≃L[ℝ] E := T.tube_frame z x hx
  let dₛ : E := mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, x)) z (1, 0)
  let dₜ : E := mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, x)) z (0, 1)
  let ξₛ := fderiv ℝ ξ z (1, 0)
  let ξₜ := fderiv ℝ ξ z (0, 1)
  let uₛ : E := mfderiv 𝓘(ℝ, Point) I u z (1, 0)
  let uₜ : E := mfderiv 𝓘(ℝ, Point) I u z (0, 1)
  have hms : uₛ = dₛ + F.symm ξₛ := hm (1, 0)
  have hmt : uₜ = dₜ + F.symm ξₜ := hm (0, 1)
  rw [fderivWithin_of_mem_nhds hn]
  change (T.frame b z : E ≃L[ℝ] E) (uₛ + J (u z) (uₜ - X (u z))) = _
  rw [hf, hms, hmt, congrArg J hu, congrArg X hu]
  change _ = ξₛ + T.pairPrincipalInFrame A z x ξₜ + T.pairZerothResidualInFrame A z x
  simp only [pairPrincipalInFrame, pairZerothResidualInFrame, dite_eq_left hx,
    ContinuousLinearMap.comp_apply]
  change F (dₛ + F.symm ξₛ + J (T.tube (z, x)) (dₜ + F.symm ξₜ - X (T.tube (z, x)))) =
    ξₛ + F (J (T.tube (z, x)) (F.symm ξₜ)) + F (dₛ + J (T.tube (z, x)) (dₜ - X (T.tube (z, x))))
  simp only [map_add, map_sub, ContinuousLinearEquiv.apply_symm_apply]
  abel

end JainFirst.NativeInterface.V2.SpatialStripTube
