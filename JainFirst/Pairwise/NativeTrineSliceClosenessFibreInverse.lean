module

public import JainFirst.Floer.V4.PairExistence.CompactFibreCoordinateInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
The actual local-S middle splice has a nonidentity vertical Jacobian
before it is read back through the Hamiltonian flow. A compact family
of such original fibres admits a uniform reverse ball, without
changing the map being inverted or replacing the inherited alignment.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Around a compact family of parameters, invert the literal displaced
fibre map around its own zero value. No identity Jacobian is assumed. -/
theorem exists_trine_reverseFibreInverse
    (F : A × E → E) {V K : Set A} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hF : ContDiffOn ℝ ∞ F (V ×ˢ ball 0 r₀))
    (hInv : ∀ q ∈ V, (fiberDerivative F (q,(0:E))).IsInvertible)
    {r : ℝ} (hr : 0 < r) :
    ∃ (W : Set A) (Q : A × E → E) (ρ : ℝ),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧ 0 < ρ ∧ ContDiffOn ℝ ∞ Q (W ×ˢ ball 0 ρ) ∧
      (∀ q ∈ W, Q (q,0) = 0) ∧
      ∀ q ∈ W, ∀ d ∈ ball (0:E) ρ,
        Q (q,d) ∈ ball 0 r ∧ F (q,Q (q,d)) = F (q,0) + d := by
  let O : Set (A × E) := V ×ˢ ball 0 r₀
  let D (q : A) := fiberDerivative F (q,(0:E))
  let J (q : A) := ContinuousLinearMap.inverse (D q)
  let H (p : A × E) := J p.1 (F p - F (p.1,0))
  have hO : IsOpen O := hV.prod isOpen_ball
  have h0 (q : A) (hq : q ∈ V) : (q,(0:E)) ∈ O := ⟨hq,mem_ball_self hr₀⟩
  have hD : ContDiffOn ℝ ∞ D V := by
    have hh := (hF.fderivWithin (m := ∞) hO.uniqueDiffOn (by simp)).comp
      (contDiffOn_id.prodMk contDiffOn_const) h0
    apply (hh.clm_comp contDiffOn_const).congr
    intro q hq
    change fiberDerivative F (q,(0:E)) =
      (fderivWithin ℝ F O (q,0)).comp (ContinuousLinearMap.inr ℝ A E)
    rw [fiberDerivative, fderivWithin_of_mem_nhds (hO.mem_nhds (h0 q hq))]
  have hJ : ContDiffOn ℝ ∞ J V := by
    intro q hq
    exact (hInv q hq).contDiffAt_map_inverse.comp_contDiffWithinAt q (hD q hq)
  have hproj : MapsTo (Prod.fst : A × E → A) O V := fun _ hp ↦ hp.1
  have hH : ContDiffOn ℝ ∞ H O :=
    (hJ.comp contDiffOn_fst hproj).clm_apply
      (hF.sub (hF.comp (contDiffOn_fst.prodMk contDiffOn_const) (fun p hp ↦ h0 p.1 hp.1)))
  have hzero (q : A) : H (q,0) = 0 := by simp [H]
  have hJac (q : A) (hq : q ∈ K) : fiberDerivative H (q,0) = 1 := by
    have hqV := hKV hq
    have ht := hO.mem_nhds (h0 q hqV)
    have hdf := hasFDerivAt_fiberDerivative F (p := (q,(0:E)))
      ((hF.contDiffAt ht).differentiableAt (by simp))
    have hdh := hasFDerivAt_fiberDerivative H (p := (q,(0:E)))
      ((hH.contDiffAt ht).differentiableAt (by simp))
    have hComp := ((J q).hasFDerivAt.comp 0 (hdf.sub_const (F (q,0)))).unique hdh
    rw [← hComp]
    obtain ⟨e,he⟩ := hInv q hqV
    change (J q).comp (D q) = 1
    have hEq : D q = (e : E →L[ℝ] E) := he.symm
    rw [show J q = ContinuousLinearMap.inverse (D q) from rfl, hEq,
      ContinuousLinearMap.inverse_equiv]
    ext x
    exact e.symm_apply_apply x
  obtain ⟨e,V₀,σ,hσ,hV₀,hKV₀,hT,hS,hSB,hForward,hInverse⟩ :=
    exists_compact_fibreCoordinateInverse H hK hO hH
      (prod_mono hKV (singleton_subset_iff.mpr (mem_ball_self hr₀))) hzero hJac hr
  let W₀ := (V₀ ∩ V) ∩ (fun q : A ↦ (q,(0:E))) ⁻¹' e.source
  have hW₀ : IsOpen W₀ := (hV₀.inter hV).inter
    (e.open_source.preimage (continuous_id.prodMk continuous_const))
  have hKW₀ : K ⊆ W₀ := fun q hq ↦ ⟨⟨hKV₀ hq,hKV hq⟩,hS ⟨hq,rfl⟩⟩
  have hW₀V : W₀ ⊆ V := fun _ hq ↦ hq.1.2
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hJ.continuousOn.mono hKV)
  let N := max M 0 + 1
  have hN : 0 < N := by dsimp [N]; positivity
  let W := W₀ ∩ {q | ‖J q‖ < N}
  have hW : IsOpen W := (hJ.continuousOn.mono hW₀V).norm.isOpen_inter_preimage hW₀ isOpen_Iio
  have hKW : K ⊆ W := fun q hq ↦ ⟨hKW₀ hq,
    (hM q hq).trans_lt (by dsimp [N]; linarith [le_max_left M (0:ℝ)])⟩
  let ρ := σ / N
  have hρ : 0 < ρ := div_pos hσ hN
  let T (p : A × E) := (p.1, J p.1 p.2)
  have hT' (p : A × E) (hp : p ∈ W ×ˢ ball 0 ρ) : T p ∈ e.target := by
    apply hT
    refine ⟨hp.1.1.1.1,?_⟩
    have hd := mem_ball_zero_iff.mp hp.2
    rw [mem_ball_zero_iff]
    calc ‖J p.1 p.2‖ ≤ ‖J p.1‖ * ‖p.2‖ := (J p.1).le_opNorm p.2
      _ ≤ N * ‖p.2‖ := mul_le_mul_of_nonneg_right hp.1.2.le (norm_nonneg _)
      _ < σ := by
        have h := (lt_div_iff₀ hN).mp (show ‖p.2‖ < σ / N from hd)
        rwa [mul_comm] at h
  let Q (p : A × E) := (e.symm (T p)).2
  have hprojW : MapsTo (Prod.fst : A × E → A) (W ×ˢ ball 0 ρ) V :=
    fun _ hp ↦ hW₀V hp.1.1
  have hQ : ContDiffOn ℝ ∞ Q (W ×ˢ ball 0 ρ) :=
    (hInverse.comp (contDiffOn_fst.prodMk
      ((hJ.comp contDiffOn_fst hprojW).clm_apply contDiffOn_snd)) hT').snd
  refine ⟨W,Q,ρ,hW,hKW,fun _ hq ↦ hW₀V hq.1,hρ,hQ,?_,?_⟩
  · intro q hq
    have hs : (q,(0:E)) ∈ e.source := hq.1.2
    have hf : e (q,(0:E)) = (q,0) := (hForward _).trans (Prod.ext rfl (hzero q))
    have h := e.left_inv hs
    rw [hf] at h
    simpa only [Q,T,map_zero] using congrArg Prod.snd h
  · intro q hq d hd
    let x := e.symm (T (q,d))
    have ht := hT' (q,d) ⟨hq,hd⟩
    have hs : x ∈ e.source := e.map_target ht
    have he : (x.1,H x) = T (q,d) := (hForward x).symm.trans (e.right_inv ht)
    have hfirst : x.1 = q := congrArg (Prod.fst : A × E → A) he
    have hp : x = (q,Q (q,d)) := Prod.ext hfirst rfl
    have hh := congrArg Prod.snd he
    rw [hp] at hh
    change J q (F (q,Q (q,d)) - F (q,0)) = J q d at hh
    obtain ⟨L,hL⟩ := hInv q (hW₀V hq.1)
    have hEq : D q = (L : E →L[ℝ] E) := hL.symm
    have hJq : J q = (L.symm : E →L[ℝ] E) := by
      change ContinuousLinearMap.inverse (D q) = _
      rw [hEq,ContinuousLinearMap.inverse_equiv]
    rw [hJq] at hh
    exact ⟨(hSB hs).2.2,(sub_eq_iff_eq_add.1 (L.symm.injective hh)).trans (add_comm _ _)⟩

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trine_reverseFibreInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trine_reverseFibreInverse
