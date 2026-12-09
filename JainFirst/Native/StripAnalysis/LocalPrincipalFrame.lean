module

public import JainFirst.Native.StripAnalysis.CoreFrame
public import JainFirst.Native.BlockF2PrincipalStraightening

/-!
# Exact local straightening of a varying closed-strip principal field

The principal coefficient can vary along the strip and across its width.
The affine fibre straightener and its inverse are smooth within the actual
closed strip on a neighbourhood of each core point.
-/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripPrincipalStraightener stripPrincipalStraightener_self
  stripPrincipalStraightener_intertwines)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)

/-- The exact local simultaneous principal straightener, using smoothness
within the closed strip along either boundary. -/
theorem exists_local_stripPrincipalStraightener_closed [CompleteSpace V]
    {U : Set Point} (hU : IsOpen U) (J : Point → Endomorphism)
    (hJ : ContDiffOn ℝ ∞ J (U ∩ Floer.closedStrip))
    (hSq : ∀ z ∈ U ∩ Floer.closedStrip, J z * J z = -1)
    {x : Point} (hx : x ∈ U ∩ Floer.closedStrip) :
    ∃ O ⊆ U, IsOpen O ∧ x ∈ O ∧
      let A := fun z ↦ stripPrincipalStraightener (J x) (J z)
      let B := fun z ↦ (A z).inverse
      ContDiffOn ℝ ∞ A (O ∩ Floer.closedStrip) ∧ ContDiffOn ℝ ∞ B (O ∩ Floer.closedStrip) ∧
      ∀ z ∈ O ∩ Floer.closedStrip, LeftInverse (B z) (A z) ∧ RightInverse (B z) (A z) ∧
        ∀ v, J x (A z v) = A z (J z v) := by
  let A := fun z ↦ stripPrincipalStraightener (J x) (J z)
  have hA : ContDiffOn ℝ ∞ A (U ∩ Floer.closedStrip) := by
    unfold A stripPrincipalStraightener
    exact (contDiffOn_const (c := (2 : ℝ)⁻¹)).smul
      (contDiffOn_const.sub (contDiffOn_const.mul hJ))
  have hA₀ : A x = ContinuousLinearMap.id ℝ V := stripPrincipalStraightener_self (hSq x hx)
  have hf : ContinuousWithinAt (fun z ↦ ‖A z - ContinuousLinearMap.id ℝ V‖)
      (U ∩ Floer.closedStrip) x := (hA.continuousOn x hx).sub continuousWithinAt_const |>.norm
  have hc : Tendsto (fun z ↦ ‖A z - ContinuousLinearMap.id ℝ V‖)
      (𝓝[U ∩ Floer.closedStrip] x) (𝓝 0) := by
    simpa only [hA₀, sub_self, norm_zero] using hf.tendsto
  have hs : {z | ‖A z - ContinuousLinearMap.id ℝ V‖ < 1} ∈ 𝓝[U ∩ Floer.closedStrip] x :=
    hc.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨T, hT, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hs
  obtain ⟨R, hRT, hR, hxR⟩ := mem_nhds_iff.mp hT
  let O := U ∩ R
  have hOU : O ⊆ U := inter_subset_left
  have hA' : ContDiffOn ℝ ∞ A (O ∩ Floer.closedStrip) :=
    hA.mono (inter_subset_inter hOU Subset.rfl)
  have hI (z : Point) (hz : z ∈ O ∩ Floer.closedStrip) : (A z).IsInvertible := by
    apply ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt
      (L := ContinuousLinearMap.id ℝ V) (C := 1) Function.surjective_id (fun v ↦ by simp)
    have h : ‖A z - ContinuousLinearMap.id ℝ V‖ < 1 :=
      hsub ⟨hRT hz.1.2, hz.1.1, hz.2⟩
    simpa only [one_mul] using h
  refine ⟨O, hOU, hU.inter hR, ⟨hx.1, hxR⟩, hA', hA'.clm_inverse hI, fun z hz ↦ ?_⟩
  have hComm (v : V) : J x (A z v) = A z (J z v) :=
    DFunLike.congr_fun (stripPrincipalStraightener_intertwines (hSq x hx) (hSq z ⟨hz.1.1, hz.2⟩)) v
  obtain ⟨e, he⟩ := hI z hz
  change LeftInverse (A z).inverse (A z) ∧ RightInverse (A z).inverse (A z) ∧
    ∀ v, J x (A z v) = A z (J z v)
  have hi : (A z).inverse = e.symm.toContinuousLinearMap := by
    rw [← he, ContinuousLinearMap.inverse_equiv]
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, hComm⟩
  · rw [hi, ← he]
    exact e.symm_apply_apply v
  · rw [hi, ← he]
    exact e.apply_symm_apply v

variable [FiniteDimensional ℝ V]

/-- On an interior core patch, exact compatibility of the reference fibre
frame at the center extends to the varying principal field. -/
theorem exists_variablePrincipal_interior_coreFrame (c : StripTransverseModel V)
    (P : PlaneField) (J : Point → Endomorphism) {U : Set Point} (hU : IsOpen U)
    (hUo : U ⊆ Floer.openStrip) {x : Point} (hx : x ∈ U)
    (hJ : ContDiffOn ℝ ∞ J (U ∩ Floer.closedStrip))
    (hSq : ∀ z ∈ U ∩ Floer.closedStrip, J z * J z = -1)
    (E : V ≃L[ℝ] V) (hE : ∀ v, c.principal x (E v) = E (J x v))
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ F : StripTransverseLocalFrame P J κ, F.model = c ∧ x ∈ F.region := by
  obtain ⟨O, hOU, hO, hxO, hC, hCi, hData⟩ := exists_local_stripPrincipalStraightener_closed
    hU J hJ hSq (show x ∈ U ∩ Floer.closedStrip from ⟨hx, Ioo_subset_Icc_self (hUo hx)⟩)
  let C := fun z ↦ stripPrincipalStraightener (J x) (J z)
  let Ci := fun z ↦ (C z).inverse
  let A := fun z ↦ E.toContinuousLinearMap.comp (C z)
  let B := fun z ↦ (Ci z).comp E.symm.toContinuousLinearMap
  have hA : ContDiffOn ℝ ∞ A (O ∩ Floer.closedStrip) := contDiffOn_const.clm_comp hC
  have hB : ContDiffOn ℝ ∞ B (O ∩ Floer.closedStrip) := hCi.clm_comp contDiffOn_const
  have hNoEdges (s : ℝ) : ((s, (0 : ℝ)) ∈ O → False) ∧ ((s, (1 : ℝ)) ∈ O → False) :=
    ⟨fun h ↦ (lt_irrefl 0) (hUo (hOU h)).1, fun h ↦ (lt_irrefl 1) (hUo (hOU h)).2⟩
  have hAB (z : Point) (hz : z ∈ O ∩ Floer.closedStrip) : LeftInverse (B z) (A z) ∧ RightInverse (B z) (A z) := by
    have h := hData z hz
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · change Ci z (E.symm (E (C z v))) = v
      rw [E.symm_apply_apply]
      exact h.1 v
    · change E (C z (Ci z (E.symm v))) = v
      rw [h.2.1 (E.symm v), E.apply_symm_apply]
  have hComm (z : Point) (hz : z ∈ O ∩ Floer.closedStrip) (v : V) :
      c.principal z (A z v) = A z (J z v) := by
    change c.principal x (E (C z v)) = E (C z (J z v))
    rw [hE, (hData z hz).2.2 v]
  obtain ⟨F, hFc, hFx, _⟩ := exists_stripTransverseLocalFrame_of_coreRegion c P J hO hxO
    A B hA hB hAB hComm
    (fun s ↦ ⟨fun h ↦ ((hNoEdges s).1 h).elim, fun h ↦ ((hNoEdges s).2 h).elim⟩)
    (fun s ↦ ⟨fun h ↦ ((hNoEdges s).1 h).elim, fun h ↦ ((hNoEdges s).2 h).elim⟩) hκ
  exact ⟨F, hFc, hFx⟩

end JainFirst.Native.StripAnalysis
