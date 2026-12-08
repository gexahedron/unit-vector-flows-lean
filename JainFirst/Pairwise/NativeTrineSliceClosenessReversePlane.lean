module

public import JainFirst.Pairwise.NativeTrineSliceClosenessFibreInverse
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
Reverse trace recovery in the original fibre. The nearest point in the
trace plane is used only as an estimate; the actual displacement is
unchanged. This avoids any uniform choice of projections onto the
varying original trace planes.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A fibre map close to the identity that takes trace values into the
same plane also reads that plane backwards in a smaller ball. -/
theorem mem_plane_of_near_identity_fibre (P : Submodule ℝ E)
    (H : E → E) {r : ℝ} (hr : 0 < r)
    (hH : ∀ y ∈ ball (0:E) r, DifferentiableAt ℝ H y)
    (hD : ∀ y ∈ ball (0:E) r, ‖fderiv ℝ H y - 1‖ ≤ (1/2 : ℝ))
    (hTrace : ∀ y ∈ ball (0:E) r, y ∈ P → H y ∈ P)
    {x : E} (hx : x ∈ ball (0:E) (r/2)) (hHx : H x ∈ P) : x ∈ P := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨p,hp,hnearest⟩ := P.isClosed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0,P.zero_mem⟩ x
  have hmin (z : E) (hz : z ∈ P) : dist x p ≤ dist x z := by
    rw [← hnearest]
    exact infDist_le_dist_of_mem hz
  have hxnorm : ‖x‖ < r/2 := mem_ball_zero_iff.mp hx
  have hxp : ‖x-p‖ ≤ ‖x‖ := by
    simpa only [dist_eq_norm,sub_zero] using hmin 0 P.zero_mem
  have hpn : ‖p‖ < r := by
    have hh := norm_le_norm_add_norm_sub x p
    linarith only [hh,hxp,hxnorm]
  have hxb : x ∈ ball (0:E) r := mem_ball_zero_iff.mpr (hxnorm.trans (half_lt_self hr))
  have hpb : p ∈ ball (0:E) r := mem_ball_zero_iff.mpr hpn
  let C (y : E) := H y - y
  have hC (y : E) (hy : y ∈ ball (0:E) r) :
      HasFDerivWithinAt C (fderiv ℝ H y - 1) (ball (0:E) r) y :=
    (((hH y hy).hasFDerivAt).sub (hasFDerivAt_id y)).hasFDerivWithinAt
  have hLip := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    hC hD (convex_ball (0:E) r) hpb hxb
  have hCand : H x - H p + p ∈ P := P.add_mem (P.sub_mem hHx (hTrace p hpb hp)) hp
  have hdist : ‖x-p‖ ≤ ‖C x - C p‖ := by
    have hh := hmin _ hCand
    rw [dist_eq_norm,dist_eq_norm] at hh
    have he : x - (H x - H p + p) = -(C x - C p) := by dsimp [C]; abel
    simpa only [he,norm_neg] using hh
  have heq : ‖x-p‖ = 0 := by
    have hh := norm_nonneg (x-p)
    linarith only [hLip,hdist,hh]
  rw [sub_eq_zero.mp (norm_eq_zero.mp heq)]
  exact hp

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The actual normalized vertical Jacobian is uniformly close to the
identity at every point of a ball over the compact family. -/
theorem exists_trine_reverseFibre_derivativeBall
    (F : A × E → E) {V K : Set A} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hF : ContDiffOn ℝ ∞ F (V ×ˢ ball 0 r₀))
    (hInv : ∀ q ∈ V, (fiberDerivative F (q,(0:E))).IsInvertible) :
    ∃ (W : Set A) (s : ℝ), IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧ 0 < s ∧ s ≤ r₀ ∧
      ∀ q ∈ W, ∀ x ∈ ball 0 s,
        ‖(ContinuousLinearMap.inverse (fiberDerivative F (q,0))).comp (fiberDerivative F (q,x)) - 1‖
          ≤ (1/2 : ℝ) := by
  let O : Set (A × E) := V ×ˢ ball 0 r₀
  let D (p : A × E) := (fderivWithin ℝ F O p).comp (ContinuousLinearMap.inr ℝ A E)
  have hO : IsOpen O := hV.prod isOpen_ball
  have hD : ContinuousOn D O :=
    (hF.continuousOn_fderivWithin hO.uniqueDiffOn (by simp)).clm_comp continuousOn_const
  have hEq (p : A × E) (hp : p ∈ O) : D p = fiberDerivative F p := by
    simp only [D,fiberDerivative,fderivWithin_of_mem_nhds (hO.mem_nhds hp)]
  have h0 (p : A × E) (hp : p ∈ O) : (p.1,(0:E)) ∈ O := ⟨hp.1,mem_ball_self hr₀⟩
  let J (p : A × E) :=
    (ContinuousLinearMap.inverse (D (p.1,0))).comp (D p) - 1
  have hc : ContinuousOn (fun p : A × E ↦ ContinuousLinearMap.inverse (D (p.1,0))) O := by
    intro p hp
    have hinv := hInv p.1 hp.1
    rw [← hEq _ (h0 p hp)] at hinv
    have H : ContinuousWithinAt (fun q : A × E ↦ D (q.1,0)) O p :=
      (hD.comp (continuousOn_fst.prodMk continuousOn_const) h0) p hp
    exact (hinv.contDiffAt_map_inverse (n := 1)).continuousAt.comp_continuousWithinAt_of_eq H rfl
  have hJ : ContinuousOn J O := (hc.clm_comp hD).sub continuousOn_const
  let O' := O ∩ J ⁻¹' ball 0 (1/2)
  have hO' : IsOpen O' := hJ.isOpen_inter_preimage hO isOpen_ball
  have hK0 : K ×ˢ ({0} : Set E) ⊆ O' := by
    rintro ⟨q,x⟩ ⟨hq,hx⟩
    have hxe : x = 0 := hx
    subst x
    have hm : (q,(0:E)) ∈ O := ⟨hKV hq,mem_ball_self hr₀⟩
    refine ⟨hm,?_⟩
    have hInvq := hInv q (hKV hq)
    rw [← hEq _ hm] at hInvq
    obtain ⟨e,he⟩ := hInvq
    change (ContinuousLinearMap.inverse (D (q,0))).comp (D (q,0)) - 1 ∈ ball 0 (1/2)
    rw [← he,ContinuousLinearMap.inverse_equiv]
    have hi : ((e.symm : E →L[ℝ] E).comp (e : E →L[ℝ] E)) = 1 := by
      ext y
      exact e.symm_apply_apply y
    rw [hi,sub_self]
    exact mem_ball_self (by norm_num)
  obtain ⟨W₀,U,hW₀,hU,hKW₀,h0U,hProd⟩ := generalized_tube_lemma hK isCompact_singleton hO' hK0
  obtain ⟨s₀,hs₀,hsU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds (h0U (mem_singleton 0)))
  let s := min s₀ r₀
  refine ⟨W₀ ∩ V,s,hW₀.inter hV,subset_inter hKW₀ hKV,inter_subset_right,
    lt_min hs₀ hr₀,min_le_right _ _,?_⟩
  intro q hq x hx
  have hn := hProd (show (q,x) ∈ W₀ ×ˢ U from ⟨hq.1,hsU (ball_subset_ball (min_le_left _ _) hx)⟩)
  have hj : ‖J (q,x)‖ < 1/2 := mem_ball_zero_iff.mp hn.2
  simpa only [J,hEq _ (h0 (q,x) hn.1),hEq _ hn.1] using hj.le

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.mem_plane_of_near_identity_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.mem_plane_of_near_identity_fibre

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trine_reverseFibre_derivativeBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trine_reverseFibre_derivativeBall
