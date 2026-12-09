module

public import JainFirst.Floer.V4.PairExistence.CompactAlignedFibreRadius
public import JainFirst.Floer.V4.PairExistence.CompactChordFibreSplice
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.CompactAlignedFibreRadius

/-!
# Uniform fibre balls with a moving invertible limiting frame

The direct physical trine frames retain the time-dependent Hamiltonian
rotation on a middle chord. A compact family of invertible vertical
Jacobians is sufficient for a common fibre radius; constancy or identity
of that family is unnecessary. The normalization below is used only in
the proof and preserves the original nonlinear fibre maps in its result.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Pairwise.TrineGluing

open Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Invertibility at every point of a compact set of zero fibres produces
one genuine injective source ball on an open neighbourhood of that set.
The original derivative remains invertible on the entire ball. -/
theorem exists_compact_invertibleFibre_radius
    (F : Z × E → E) {K : Set Z} (hK : IsCompact K)
    {O : Set (Z × E)} (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O)
    (hKO : K ×ˢ ({0} : Set E) ⊆ O)
    (hAt : ∀ z ∈ K, (fiberDerivative F (z, 0)).IsInvertible) :
    ∃ (U : Set Z) (r : ℝ), IsOpen U ∧ K ⊆ U ∧ 0 < r ∧
      U ×ˢ ball (0 : E) r ⊆ O ∧
      (∀ z ∈ U, InjOn (fun v : E ↦ F (z, v)) (ball 0 r)) ∧
      ∀ z ∈ U, ∀ v ∈ ball (0 : E) r,
        (fiberDerivative F (z, v)).IsInvertible := by
  let A (z : Z) := fiberDerivative F (z, 0)
  let V : Set Z := {z | (z, (0 : E)) ∈ O}
  have hV : IsOpen V := hO.preimage (continuous_id.prodMk continuous_const)
  have hAD (z : Z) (hz : z ∈ V) : ContDiffAt ℝ ∞ A z := by
    have h := (hF (z, 0) hz).contDiffAt (hO.mem_nhds hz)
    exact ((h.fderiv_right (m := ∞) (by simp)).comp z
      (contDiffAt_id.prodMk contDiffAt_const)).clm_comp contDiffAt_const
  let V₁ := V ∩ {z | (A z).IsInvertible}
  have hV₁ : IsOpen V₁ :=
    (show ContinuousOn A V from fun z hz ↦ (hAD z hz).continuousAt.continuousWithinAt).isOpen_inter_preimage
      hV ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hAi : ContDiffOn ℝ ∞ (fun z ↦ (A z).inverse) V₁ :=
    fun z hz ↦ ((hAD z hz.1).clm_inverse hz.2).contDiffWithinAt
  let O₁ : Set (Z × E) := O ∩ Prod.fst ⁻¹' V₁
  have hO₁ : IsOpen O₁ := hO.inter (hV₁.preimage continuous_fst)
  let H (p : Z × E) := (A p.1).inverse (F p - F (p.1, 0))
  have hFO : ContDiffOn ℝ ∞ (fun p : Z × E ↦ F (p.1, 0)) O₁ :=
    hF.comp (contDiff_fst.prodMk contDiff_const).contDiffOn (fun p hp ↦ hp.2.1)
  have hH : ContDiffOn ℝ ∞ H O₁ :=
    (hAi.comp contDiff_fst.contDiffOn (fun (p : Z × E) (hp : p ∈ O₁) ↦ hp.2)).clm_apply
      ((hF.mono inter_subset_left).sub hFO)
  have hK₁ : K ×ˢ ({0} : Set E) ⊆ O₁ := by
    rintro ⟨z, x⟩ hz
    have hx : x = 0 := hz.2
    subst x
    exact ⟨hKO hz, hKO hz, hAt z hz.1⟩
  have hDerivative (p : Z × E) (hp : p ∈ O₁) :
      fiberDerivative H p = (A p.1).inverse.comp (fiberDerivative F p) := by
    have hd := hasFDerivAt_fiberDerivative F
      (((hF p hp.1).contDiffAt (hO.mem_nhds hp.1)).differentiableAt (by simp))
    have he := ((A p.1).inverse.hasFDerivAt).comp p.2
      (hd.sub_const (F (p.1, 0)))
    have hh := hasFDerivAt_fiberDerivative H
      (((hH p hp).contDiffAt (hO₁.mem_nhds hp)).differentiableAt (by simp))
    exact hh.unique he
  have hId (z : Z) (hz : z ∈ K) : fiberDerivative H (z, 0) = 1 := by
    rw [hDerivative (z, 0) (hK₁ ⟨hz, rfl⟩)]
    exact (hAt z hz).inverse_comp_self
  obtain ⟨U, r, hU, hKU, hr, hUO, hInj, hInv⟩ :=
    exists_compact_alignedFibre_radius H hK hO₁ hH hK₁ hId
  refine ⟨U, r, hU, hKU, hr, hUO.trans inter_subset_left, ?_, ?_⟩
  · intro z hz x hx y hy he
    apply hInj z hz hx hy
    change (A z).inverse (F (z, x) - F (z, 0)) =
      (A z).inverse (F (z, y) - F (z, 0))
    change F (z, x) = F (z, y) at he
    rw [he]
  · intro z hz x hx
    have hi := (hInv z hz x hx).2.injective
    have hD := hDerivative (z, x) (hUO ⟨hz, hx⟩)
    rw [hD] at hi
    have hInjective : Injective (fiberDerivative F (z, x)) := by
      intro a b hab
      apply hi
      exact congrArg (A z).inverse hab
    exact ⟨(LinearEquiv.ofInjectiveEndo (fiberDerivative F (z, x)).toLinearMap hInjective).toContinuousLinearEquiv, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- The derivative of the actual finite chord splice is its explicit
weighted Jacobian whenever the two component Jacobians are invertible.
This formula retains a time-dependent common limiting frame. -/
theorem fiberDerivative_compactChordSplice_eq_jacobian
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X × E → E) (R : Y × E → E) (eL eR : E ≃L[ℝ] E)
    (q : X × Y × ℝ)
    (hL : DifferentiableAt ℝ L (q.1, 0))
    (hR : DifferentiableAt ℝ R (q.2.1, 0))
    (hAt : DifferentiableAt ℝ (compactChordSplice L R eL eR) (q, 0))
    (hLi : (fiberDerivative L (q.1, 0)).IsInvertible)
    (hRi : (fiberDerivative R (q.2.1, 0)).IsInvertible) :
    fiberDerivative (compactChordSplice L R eL eR) (q, 0) =
      compactChordSpliceJacobian L R eL eR q := by
  let J := compactChordSpliceJacobian L R eL eR q
  let A := (fiberDerivative L (q.1, 0)).inverse.comp J
  let B := (fiberDerivative R (q.2.1, 0)).inverse.comp J
  have hL₀ : HasFDerivAt (fun x ↦ L (q.1, x)) (fiberDerivative L (q.1, 0)) (A 0) := by
    simpa only [map_zero] using hasFDerivAt_fiberDerivative L hL
  have hR₀ : HasFDerivAt (fun x ↦ R (q.2.1, x)) (fiberDerivative R (q.2.1, 0)) (B 0) := by
    simpa only [map_zero] using hasFDerivAt_fiberDerivative R hR
  have hD₀ := hL₀.comp 0 A.hasFDerivAt
  have hD₁ := hR₀.comp 0 B.hasFDerivAt
  have h0 : (fiberDerivative L (q.1, 0)).comp A = J := by
    change (fiberDerivative L (q.1, 0)).comp
      ((fiberDerivative L (q.1, 0)).inverse.comp J) = J
    rw [← ContinuousLinearMap.comp_assoc, hLi.self_comp_inverse, ContinuousLinearMap.id_comp]
  have h1 : (fiberDerivative R (q.2.1, 0)).comp B = J := by
    change (fiberDerivative R (q.2.1, 0)).comp
      ((fiberDerivative R (q.2.1, 0)).inverse.comp J) = J
    rw [← ContinuousLinearMap.comp_assoc, hRi.self_comp_inverse, ContinuousLinearMap.id_comp]
  rw [h0] at hD₀
  rw [h1] at hD₁
  have hD := (hD₀.const_smul q.2.2).add (hD₁.const_smul (1 - q.2.2))
  have he : q.2.2 • J + (1 - q.2.2) • J = J := by
    rw [← add_smul]
    simp
  rw [he] at hD
  exact (hasFDerivAt_fiberDerivative (compactChordSplice L R eL eR) hAt).unique hD

end JainFirst.Pairwise.TrineGluing
