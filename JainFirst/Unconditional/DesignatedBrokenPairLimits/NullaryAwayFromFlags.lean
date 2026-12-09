module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.NullaryActualCurl
import all JainFirst.Unconditional.DesignatedBrokenPairLimits.NullaryActualCurl
import all JainFirst.Floer.StableEndHamiltonians
import all JainFirst.Unconditional.DesignatedBrokenPairLimits.RadialNullaryReadback

/-! The literal nonzero nullary source curl cannot be hidden at the
finite node flags of a selected building. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer Floer.StableEndHamiltonians

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {Iₘ : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M]
  {form : SmoothTwoForm Iₘ M}

/-- On any one-ended domain retain a true nonzero-curl interior point
off any given finite set of node flags. -/
theorem nullary_actual_curl_nonzero_off_finite
    {d : PolygonDomain 0} (C : RadialEnds d) (A : StripData form)
    {J : SmoothAlmostComplexStructure Iₘ M} (hJ : form.Compatible J)
    (x : M) {c : ℝ} (hc : c ≠ 0) (hH : ∀ t,A.hamiltonian (t,x) = c)
    {F : Set ℂ} (hF : F.Finite) :
    let K := fun z v ↦ NativeInterface.oneForm (C.singlePuncturePolygonData A hJ) z v x
    ∃ z ∈ openDisc \ F, fderiv ℝ (fun w ↦ K w I) z 1 ≠ fderiv ℝ (fun w ↦ K w 1) z I := by
  let K := fun z v ↦ NativeInterface.oneForm (C.singlePuncturePolygonData A hJ) z v x
  let curl (z : ℂ) := fderiv ℝ (fun w ↦ K w I) z 1 - fderiv ℝ (fun w ↦ K w 1) z I
  let b := nullaryRadialBump C
  let τ := nullaryRadialTime d
  have hb : ContDiff ℝ ∞ b := by
    rw [show b = endBump (d.puncture 0) C.radius from nullaryRadialBump_eq C]
    exact endBump_contDiff _ _
  have hτ (z : ℂ) (hz : z ∈ openDisc) : ContDiffAt ℝ ∞ τ z := by
    have hnorm : ‖z‖ < 1 := by simpa only [openDisc,mem_ball,dist_zero_right] using hz
    have hdist : dist z (d.puncture 0) < 2 := calc
      _ ≤ ‖z‖ + ‖d.puncture 0‖ := dist_le_norm_add_norm z (d.puncture 0)
      _ < 2 := by rw [norm_puncture]; linarith
    rw [show τ = endTime d 0 from nullaryRadialTime_eq d]
    exact endTime_contDiffAt d 0 (DiscBoundaryExpansion.openDisc_subset_surface d hz) hdist
  have hO : IsOpen openDisc := isOpen_ball
  have hb' (v : ℂ) : ContinuousOn (fun z ↦ fderiv ℝ b z v) openDisc :=
    (((hb.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous).continuousOn
  have hτOn : ContDiffOn ℝ ∞ τ openDisc := fun z hz ↦ (hτ z hz).contDiffWithinAt
  have hτW : ContDiffOn ℝ 0 (fderivWithin ℝ τ openDisc) openDisc :=
    hτOn.fderivWithin hO.uniqueDiffOn (by simp)
  have hτ' (v : ℂ) : ContinuousOn (fun z ↦ fderiv ℝ τ z v) openDisc := by
    refine ((hτW.clm_apply (contDiffOn_const (c := v))).continuousOn).congr ?_
    intro z hz
    change fderiv ℝ τ z v = fderivWithin ℝ τ openDisc z v
    rw [fderivWithin_of_mem_nhds (hO.mem_nhds hz)]
  have hcC : ContinuousOn (fun _ : ℂ ↦ c) openDisc := continuousOn_const
  have hCont : ContinuousOn curl openDisc := by
    refine (hcC.mul (((hb' 1).mul (hτ' I)).sub ((hb' I).mul (hτ' 1)))).congr ?_
    intro z hz
    dsimp only [curl,K]
    simp_rw [nullary_oneForm_literal C A hJ x hH]
    exact cutoff_curl_of_scalar hb.contDiffAt (hτ z hz) c
  obtain ⟨z,hz,hzC⟩ := nullary_actual_curl_nonzero C A hJ x hc hH
  let U := openDisc ∩ curl ⁻¹' ({0} : Set ℝ)ᶜ
  have hU : IsOpen U := hCont.isOpen_inter_preimage hO isClosed_singleton.isOpen_compl
  have hzU : z ∈ U := by
    refine ⟨hz,?_⟩
    change curl z ≠ 0
    exact sub_ne_zero.mpr hzC
  obtain ⟨w,hwU,hwF⟩ := (infinite_of_mem_nhds z (hU.mem_nhds hzU)).exists_notMem_finite hF
  have hwne : curl w ≠ 0 := hwU.2
  exact ⟨w,⟨hwU.1,hwF⟩,sub_ne_zero.mp hwne⟩

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.nullary_actual_curl_nonzero_off_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.nullary_actual_curl_nonzero_off_finite
