module

public import JainFirst.Native.StripAnalysis.FrameAtlas
public import JainFirst.Native.BlockF2LagrangianPairedBasis
public import JainFirst.Native.BlockF2PairedPrincipalBounds
import all JainFirst.Native.BlockF2ClosedCore

/-!
# A genuine two-sided model frame on the tail of the closed strip

Exponential coefficient convergence gives a near-identity interpolation of
the two paired bases. Its inverse and its first jets satisfy the estimates of
the actual closed-strip atlas and preserve the two literal trace planes.
-/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripClosed_mem_nhds exists_lagrangian_paired_basis
  stripPairedPrincipalFrame stripPairedPrincipalVariation stripPairedPrincipalFrame_var
  stripPairedPrincipalFrame_intertwines stripPairedPrincipalFrame_map_bottom stripPairedPrincipalFrame_map_top
  norm_stripPairedPrincipalFrame_sub_id_le norm_stripPairedPrincipalFrame_jet_le
  stripFibreMap_isInvertible_and_bound_of_norm_sub_id_le_half norm_fderiv_stripFibreMap_inverse_le)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)

omit [FiniteDimensional ℝ V] in
private theorem inverse_stripFibreMap {B : Endomorphism} (hB : B.IsInvertible) :
    LeftInverse B B.inverse ∧ RightInverse B B.inverse := by
  obtain ⟨e, rfl⟩ := hB
  rw [ContinuousLinearMap.inverse_equiv]
  exact ⟨e.apply_symm_apply, e.symm_apply_apply⟩

omit [FiniteDimensional ℝ V] in
private theorem maps_both_of_map_eq {B : Endomorphism} {P : Submodule ℝ V}
    (hB : B.IsInvertible) (hP : P.map B.toLinearMap = P) :
    MapsTo B.inverse P P ∧ MapsTo B P P := by
  constructor
  · intro x hx
    obtain ⟨v, hv, hvx⟩ := hP.symm ▸ hx
    change B v = x at hvx
    rw [← hvx, (inverse_stripFibreMap hB).2 v]
    exact hv
  · intro x hx
    rw [← hP]
    exact ⟨x, hx, rfl⟩

/-- On a sufficiently far part of any open region, exponential C¹ convergence
to a true model coefficient gives an exact local frame for the completed
strip operator. The two brane planes are those of the normalized local chart. -/
theorem exists_stripTransverseLocalFrame_of_principal_decay
    (c : StripTransverseModel V)
    {U : Set Point} (hU : IsOpen U) (J : Point → Endomorphism)
    (hJ : ContDiffOn ℝ ∞ J (U ∩ Floer.closedStrip))
    (hSq : ∀ z ∈ U ∩ Floer.closedStrip, ∀ v, J z (J z v) = -v)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hProf : ∀ z ∈ U ∩ Floer.closedStrip,
      ‖J z - c.principal z‖ + ‖fderivWithin ℝ J Floer.closedStrip z‖ ≤
        C * Real.exp (-κ * |z.1|)) :
    ∃ R ≥ (0 : ℝ), ∃ F : StripTransverseLocalFrame c.planes J κ,
      F.model = c ∧ F.region = U ∩ {z : Point | R < |z.1|} := by
  obtain ⟨b₀, hb₀, hpair₀⟩ := exists_lagrangian_paired_basis c.compatible c.lowerLagrangian
  obtain ⟨b₁, hb₁, hpair₁⟩ := exists_lagrangian_paired_basis c.compatible c.upperLagrangian
  let J₀ := c.principal 0
  have hJ₀ (v : V) : J₀ (J₀ v) = -v := (c.complexStructure).apply_apply v
  have h₀ (i) : J₀ (b₀ (Sum.inl i)) = b₀ (Sum.inr i) := hpair₀ i
  have h₁ (i) : J₀ (b₁ (Sum.inl i)) = b₁ (Sum.inr i) := hpair₁ i
  let B := fun z : Point ↦ stripPairedPrincipalFrame b₀ b₁ (J z) z.2
  let A := fun z : Point ↦ (B z).inverse
  let L₀ := stripPairedPrincipalVariation b₀
  let L₁ := stripPairedPrincipalVariation b₁
  let N := ‖L₀‖ + ‖L₁‖
  have hN : 0 ≤ N := add_nonneg (norm_nonneg L₀) (norm_nonneg L₁)
  have htend : Tendsto (fun s : ℝ ↦ (N * C) * Real.exp (-κ * s)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)).const_mul (N * C)
    simpa only [mul_zero, comp_apply, neg_mul, id_eq] using h
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let R := max R₀ 0
  let W : Set Point := U ∩ {z : Point | R < |z.1|}
  have hW : IsOpen W := hU.inter (isOpen_lt continuous_const continuous_fst.abs)
  have hWU : W ∩ Floer.closedStrip ⊆ U ∩ Floer.closedStrip :=
    fun _ hz ↦ ⟨hz.1.1, hz.2⟩
  have hSmall (z : Point) (hz : z ∈ W ∩ Floer.closedStrip) :
      ‖B z - ContinuousLinearMap.id ℝ V‖ ≤ (1 / 2 : ℝ) := by
    have htail := hR₀ |z.1| ((le_max_left R₀ 0).trans hz.1.2.le)
    have hzProf : ‖J z - J₀‖ ≤ C * Real.exp (-κ * |z.1|) :=
      (le_add_of_nonneg_right (norm_nonneg (fderivWithin ℝ J Floer.closedStrip z))).trans
        (hProf z (hWU hz))
    calc
      _ ≤ N * ‖J z - J₀‖ := norm_stripPairedPrincipalFrame_sub_id_le b₀ b₁ J₀ (J z) hz.2 h₀ h₁
      _ ≤ N * (C * Real.exp (-κ * |z.1|)) := mul_le_mul_of_nonneg_left hzProf hN
      _ ≤ _ := by rw [← mul_assoc]; exact htail.le
  have hBdata (z : Point) (hz : z ∈ W ∩ Floer.closedStrip) :
      (B z).IsInvertible ∧ ‖B z‖ ≤ 2 ∧ ‖A z‖ ≤ 2 :=
    stripFibreMap_isInvertible_and_bound_of_norm_sub_id_le_half (B z) (hSmall z hz)
  have hB : ContDiffOn ℝ ∞ B (W ∩ Floer.closedStrip) := by
    have hBvar : B = fun z ↦ ContinuousLinearMap.id ℝ V +
        ((1 - z.2) • L₀ (J z - J₀) + z.2 • L₁ (J z - J₀)) :=
      funext fun z ↦ stripPairedPrincipalFrame_var b₀ b₁ J₀ (J z) z.2 h₀ h₁
    rw [hBvar]
    have hconst : ContDiffOn ℝ ∞ (fun _ : Point ↦ J₀) (W ∩ Floer.closedStrip) := contDiffOn_const
    have hD := (hJ.mono hWU).sub hconst
    have h₀s := L₀.contDiff.comp_contDiffOn hD
    have h₁s := L₁.contDiff.comp_contDiffOn hD
    exact contDiffOn_const.add
      (((contDiffOn_const.sub contDiff_snd.contDiffOn).smul h₀s).add (contDiff_snd.contDiffOn.smul h₁s))
  have hA : ContDiffOn ℝ ∞ A (W ∩ Floer.closedStrip) :=
    hB.clm_inverse (fun z hz ↦ (hBdata z hz).1)
  have hInter (z : Point) (hz : z ∈ W ∩ Floer.closedStrip) (v : V) :
      J z (B z v) = B z (J₀ v) :=
    stripPairedPrincipalFrame_intertwines b₀ b₁ J₀ (J z) z.2 (hSq z (hWU hz)) hJ₀ h₀ h₁ v
  have hbottom (s : ℝ) (hs : (s, 0) ∈ W) :
      MapsTo (A (s, 0)) (c.lowerPlane) (c.lowerPlane) ∧
        MapsTo (B (s, 0)) (c.lowerPlane) (c.lowerPlane) :=
    maps_both_of_map_eq (hBdata (s, 0) ⟨hs, by change (0 : ℝ) ∈ Icc 0 1; norm_num⟩).1
      (stripPairedPrincipalFrame_map_bottom b₀ b₁ (J (s, 0)) _ hb₀)
  have htop (s : ℝ) (hs : (s, 1) ∈ W) :
      MapsTo (A (s, 1)) (c.upperPlane) (c.upperPlane) ∧
        MapsTo (B (s, 1)) (c.upperPlane) (c.upperPlane) :=
    maps_both_of_map_eq (hBdata (s, 1) ⟨hs, by change (1 : ℝ) ∈ Icc 0 1; norm_num⟩).1
      (stripPairedPrincipalFrame_map_top b₀ b₁ (J (s, 1)) _ hb₁)
  let D := 2 * N * C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hJet (z : Point) (hz : z ∈ W ∩ Floer.openStrip) :
      ‖fderiv ℝ A z‖ ≤ (4 * D) * Real.exp (-κ * |z.1|) ∧
        ‖fderiv ℝ B z‖ ≤ (4 * D) * Real.exp (-κ * |z.1|) := by
    have hc : z ∈ W ∩ Floer.closedStrip := ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
    have hn := inter_mem (hW.mem_nhds hz.1) (stripClosed_mem_nhds hz.2)
    have hJd := (((hJ.mono hWU) z hc).contDiffAt hn).differentiableAt (by simp)
    have hBd := ((hB z hc).contDiffAt hn).differentiableAt (by simp)
    have hP := hProf z (hWU hc)
    rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz.2)] at hP
    have hd : ‖fderiv ℝ B z‖ ≤ D * Real.exp (-κ * |z.1|) := by
      calc ‖fderiv ℝ B z‖ ≤ ‖B z - ContinuousLinearMap.id ℝ V‖ + ‖fderiv ℝ B z‖ :=
          le_add_of_nonneg_left (norm_nonneg _)
        _ ≤ (2 * N) * (‖J z - J₀‖ + ‖fderiv ℝ J z‖) :=
          norm_stripPairedPrincipalFrame_jet_le b₀ b₁ J₀ J hc.2 hJd h₀ h₁
        _ ≤ (2 * N) * (C * Real.exp (-κ * |z.1|)) := mul_le_mul_of_nonneg_left hP (by positivity)
        _ = _ := by dsimp [D]; ring
    have ha₂ : ‖A z‖ ^ 2 ≤ 4 := by
      have h := (hBdata z hc).2.2
      nlinarith [mul_nonneg (norm_nonneg (A z)) (sub_nonneg.mpr h)]
    constructor
    · calc
        ‖fderiv ℝ A z‖ ≤ ‖A z‖ ^ 2 * ‖fderiv ℝ B z‖ :=
          norm_fderiv_stripFibreMap_inverse_le B hBd (hBdata z hc).1
        _ ≤ 4 * (D * Real.exp (-κ * |z.1|)) :=
          mul_le_mul ha₂ hd (norm_nonneg (fderiv ℝ B z)) (by norm_num)
        _ = _ := by ring
    · exact hd.trans (mul_le_mul_of_nonneg_right (by linarith [hD]) (Real.exp_pos _).le)
  let F : StripTransverseLocalFrame c.planes J κ := {
    model := c
    region := W
    regionOpen := hW
    intoModel := A
    outOfModel := B
    intoSmooth := hA
    outSmooth := hB
    inverse := fun z hz ↦ inverse_stripFibreMap (hBdata z hz).1
    principal := fun z hz v ↦ by
      change J₀ (A z v) = A z (J z v)
      have hBz := inverse_stripFibreMap (hBdata z hz).1
      apply hBz.2.injective
      rw [← hInter z hz (A z v), hBz.1 v, hBz.1 (J z v)]
    intoPlanes := fun s ↦ ⟨fun hs ↦ (hbottom s hs).1, fun hs ↦ (htop s hs).1⟩
    outPlanes := fun s ↦ ⟨fun hs ↦ (hbottom s hs).2, fun hs ↦ (htop s hs).2⟩
    bounded := ⟨2, by norm_num, fun z hz ↦
      let h := hBdata z ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
      ⟨h.2.2, h.2.1⟩⟩
    jetDecay := ⟨4 * D, by positivity, hJet⟩ }
  exact ⟨R, le_max_right _ _, F, rfl, rfl⟩

end JainFirst.Native.StripAnalysis
