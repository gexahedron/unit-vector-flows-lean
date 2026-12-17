module

public import JainFirst.Native.StripAnalysis.CoreFrame
public import JainFirst.Native.BlockF2LocalBoundaryFrames
public import JainFirst.Native.BlockF2LagrangianPairedBasis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Actual core frames in a constant-principal strip trivialization

The identity handles interior patches. At a boundary point, a smooth spanning
tuple supplies the local complex-linear change of frame for that edge. The
patch is then shrunk to obtain bounded first jets in the literal strip norm.
-/

public noncomputable section

open Function Module Set
open scoped BigOperators ContDiff

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (exists_local_stripPairedBoundaryFrame
  stripPairedBoundaryFrame exists_lagrangian_fibreEquiv_intertwining exists_lagrangian_paired_basis)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)

/-- An interior core point needs only the identity in a constant-principal frame. -/
theorem exists_constPrincipal_interior_coreFrame (c : StripTransverseModel V)
    (P : PlaneField) {x : Point} (hx : x ∈ Floer.openStrip) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ F : StripTransverseLocalFrame P c.principal κ, F.model = c ∧ x ∈ F.region := by
  let A := fun _ : Point ↦ ContinuousLinearMap.id ℝ V
  have ho : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hPlanes : ∀ s : ℝ,
      ((s, (0 : ℝ)) ∈ Floer.openStrip → False) ∧ ((s, (1 : ℝ)) ∈ Floer.openStrip → False) :=
    fun _ ↦ ⟨fun h ↦ (lt_irrefl (0 : ℝ)) h.1, fun h ↦ (lt_irrefl (1 : ℝ)) h.2⟩
  obtain ⟨F, hF, hxF, _⟩ := exists_stripTransverseLocalFrame_of_coreRegion c P c.principal
    ho hx A A contDiffOn_const contDiffOn_const (fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩)
    (fun _ _ _ ↦ rfl)
    (fun s ↦ ⟨fun h ↦ ((hPlanes s).1 h).elim, fun h ↦ ((hPlanes s).2 h).elim⟩)
    (fun s ↦ ⟨fun h ↦ ((hPlanes s).1 h).elim, fun h ↦ ((hPlanes s).2 h).elim⟩) hκ
  exact ⟨F, hF, hxF⟩

private def stripEdgeHeight (side : Bool) : ℝ := if side then 1 else 0

/-- A smooth moving basis of one trace plane gives the exact compact-core
frame around the corresponding edge point when the principal part is constant. -/
theorem exists_constPrincipal_boundary_coreFrame
    (c : StripTransverseModel V) (P : PlaneField) (side : Bool) (s₀ : ℝ)
    (hL : c.form.IsLagrangian (P side s₀))
    {ι : Type} [Fintype ι] (b : Basis (Sum ι ι) ℝ V)
    (hb : Submodule.span ℝ (range fun i ↦ b (Sum.inl i)) = P side s₀)
    (hPair : ∀ i, c.principal 0 (b (Sum.inl i)) = b (Sum.inr i))
    {I : Set ℝ} (hI : IsOpen I) (hs₀ : s₀ ∈ I) (u : ℝ → ι → V)
    (hu : ∀ i, ContDiffOn ℝ ∞ (fun s ↦ u s i) I)
    (hu₀ : ∀ i, u s₀ i = b (Sum.inl i))
    (huP : ∀ s ∈ I, Submodule.span ℝ (range (u s)) = P side s)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ F : StripTransverseLocalFrame P c.principal κ,
      F.model = c ∧ (s₀, if side then (1 : ℝ) else 0) ∈ F.region := by
  let J := c.principal 0
  have hSq (v : V) : J (J v) = -v := c.complexStructure.apply_apply v
  have hQL : c.form.IsLagrangian (c.planes side s₀) := by
    cases side
    · exact c.lowerLagrangian
    · exact c.upperLagrangian
  obtain ⟨E, hEP, hEJ⟩ := exists_lagrangian_fibreEquiv_intertwining
    c.compatible c.compatible hL hQL
  have hComm (v : V) : J (E v) = E (J v) := hEJ v
  obtain ⟨O, hOI, hO, hsO, hD, hDi, hData⟩ :=
    exists_local_stripPairedBoundaryFrame b J hSq hPair hI hs₀ u hu hu₀
  let D := fun s ↦ stripPairedBoundaryFrame b J (u s)
  let Di := fun s ↦ (D s).inverse
  let r := stripEdgeHeight side
  let U : Set Point := Prod.fst ⁻¹' O ∩ {z : Point | |z.2 - r| < 1 / 2}
  have hU : IsOpen U := (hO.preimage continuous_fst).inter
    (isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const)
  have hx : (s₀, r) ∈ U := ⟨hsO, by change |r - r| < 1 / 2; simp⟩
  let A := fun z : Point ↦ E.toContinuousLinearMap.comp (Di z.1)
  let B := fun z : Point ↦ (D z.1).comp E.symm.toContinuousLinearMap
  have hDU : ContDiffOn ℝ ∞ (D ∘ Prod.fst) U :=
    (show ContDiffOn ℝ ∞ D O from hD).comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)
  have hDiU : ContDiffOn ℝ ∞ (Di ∘ Prod.fst) U :=
    (show ContDiffOn ℝ ∞ Di O from hDi).comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)
  have hAs : ContDiffOn ℝ ∞ A U := contDiffOn_const.clm_comp hDiU
  have hBs : ContDiffOn ℝ ∞ B U := hDU.clm_comp contDiffOn_const
  have hInv (z : Point) (hz : z ∈ U) : LeftInverse (B z) (A z) ∧ RightInverse (B z) (A z) := by
    have hl : LeftInverse (Di z.1) (D z.1) := (hData z.1 hz.1).1
    have hr : RightInverse (Di z.1) (D z.1) := (hData z.1 hz.1).2.1
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · change D z.1 (E.symm (E (Di z.1 v))) = v
      rw [E.symm_apply_apply]
      exact hr v
    · change E (Di z.1 (D z.1 (E.symm v))) = v
      rw [hl (E.symm v), E.apply_symm_apply]
  have hInt (z : Point) (hz : z ∈ U) (v : V) : c.principal z (A z v) = A z (c.principal z v) := by
    have hDJ (w : V) : J (D z.1 w) = D z.1 (J w) := DFunLike.congr_fun (hData z.1 hz.1).2.2.1 w
    have hl : LeftInverse (Di z.1) (D z.1) := (hData z.1 hz.1).1
    have hr : RightInverse (Di z.1) (D z.1) := (hData z.1 hz.1).2.1
    have hDiJ : J (Di z.1 v) = Di z.1 (J v) := by
      apply hl.injective
      rw [← hDJ, hr v, hr (J v)]
    change J (E (Di z.1 v)) = E (Di z.1 (J v))
    rw [hComm, hDiJ]
  have hEdge (d : Bool) (s : ℝ) (hs : (s, stripEdgeHeight d) ∈ U) : d = side := by
    have h : |stripEdgeHeight d - stripEdgeHeight side| < (1 / 2 : ℝ) := hs.2
    cases d <;> cases side <;> first | rfl | norm_num [stripEdgeHeight] at h
  have hMaps (d : Bool) (s : ℝ) (hs : (s, stripEdgeHeight d) ∈ U) :
      MapsTo (A (s, stripEdgeHeight d)) (P d s) (c.planes d s) ∧
        MapsTo (B (s, stripEdgeHeight d)) (c.planes d s) (P d s) := by
    have he := hEdge d s hs
    subst d
    have hData' := hData s hs.1
    have hDP : (P side s₀).map (D s).toLinearMap = P side s := by
      rw [← hb, hData'.2.2.2, huP s (hOI hs.1)]
    constructor
    · intro v hv
      obtain ⟨w, hw, hwv⟩ := hDP.symm ▸ hv
      change D s w = v at hwv
      change E (Di s v) ∈ c.planes side s₀
      rw [← hwv, hData'.1 w, ← hEP]
      exact ⟨w, hw, rfl⟩
    · intro v hv
      have hv' : v ∈ c.planes side s₀ := hv
      obtain ⟨w, hw, hwv⟩ := hEP.symm ▸ hv'
      change E w = v at hwv
      change D s (E.symm v) ∈ P side s
      rw [← hwv, E.symm_apply_apply, ← hDP]
      exact ⟨w, hw, rfl⟩
  obtain ⟨F, hF, hxF, _⟩ := exists_stripTransverseLocalFrame_of_coreRegion c P c.principal
    hU hx A B (hAs.mono inter_subset_left) (hBs.mono inter_subset_left)
    (fun z hz ↦ hInv z hz.1) (fun z hz ↦ hInt z hz.1)
    (fun s ↦ ⟨fun h ↦ (hMaps false s h).1, fun h ↦ (hMaps true s h).1⟩)
    (fun s ↦ ⟨fun h ↦ (hMaps false s h).2, fun h ↦ (hMaps true s h).2⟩) hκ
  exact ⟨F, hF, hxF⟩

/-- The fixed paired basis at the center can be chosen from any smooth local
spanning family of the actual Lagrangian edge planes. -/
theorem exists_constPrincipal_boundary_coreFrame_of_spanning
    (c : StripTransverseModel V) (P : PlaneField) (side : Bool) (s₀ : ℝ)
    {I : Set ℝ} (hI : IsOpen I) (hs₀ : s₀ ∈ I)
    (hL : ∀ s ∈ I, c.form.IsLagrangian (P side s))
    {ι : Type} [Fintype ι] (q : ℝ → ι → V)
    (hq : ∀ i, ContDiffOn ℝ ∞ (fun s ↦ q s i) I)
    (hqP : ∀ s ∈ I, Submodule.span ℝ (range (q s)) = P side s)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ F : StripTransverseLocalFrame P c.principal κ,
      F.model = c ∧ (s₀, if side then (1 : ℝ) else 0) ∈ F.region := by
  classical
  obtain ⟨b, hb, hPair⟩ := exists_lagrangian_paired_basis c.compatible (hL s₀ hs₀)
  let n := finrank ℝ (P side s₀)
  have he (i : Fin n) : b (Sum.inl i) ∈ Submodule.span ℝ (range (q s₀)) := by
    have hEq := hb.trans (hqP s₀ hs₀).symm
    exact Eq.mp (congrArg (fun L : Submodule ℝ V ↦ b (Sum.inl i) ∈ L) hEq)
      (Submodule.subset_span (mem_range_self i))
  choose a ha using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).mp (he i)
  let u : ℝ → Fin n → V := fun s i ↦ ∑ j, a i j • q s j
  have hu (i : Fin n) : ContDiffOn ℝ ∞ (fun s ↦ u s i) I := by
    apply ContDiffOn.sum
    intro j _
    exact contDiffOn_const.smul (hq j)
  have hu₀ (i : Fin n) : u s₀ i = b (Sum.inl i) := ha i
  let J := c.principal 0
  have hSq (v : V) : J (J v) = -v := c.complexStructure.apply_apply v
  have hPair' (i : Fin n) : J (b (Sum.inl i)) = b (Sum.inr i) := hPair i
  obtain ⟨O, hOI, hO, hsO, _, _, hData⟩ :=
    exists_local_stripPairedBoundaryFrame b J hSq hPair' hI hs₀ u hu hu₀
  have huP (s : ℝ) (hs : s ∈ O) : Submodule.span ℝ (range (u s)) = P side s := by
    have hle : Submodule.span ℝ (range (u s)) ≤ P side s := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply Submodule.sum_mem
      intro j _
      apply (P side s).smul_mem
      rw [← hqP s (hOI hs)]
      exact Submodule.subset_span (mem_range_self j)
    let D := stripPairedBoundaryFrame b J (u s)
    have hDmap : (P side s₀).map D.toLinearMap = Submodule.span ℝ (range (u s)) :=
      (congrArg (fun L : Submodule ℝ V ↦ L.map D.toLinearMap) hb).symm.trans
        (hData s hs).2.2.2
    have hDinj : Injective D.toLinearMap := (hData s hs).1.injective
    have hEq : finrank ℝ (P side s₀) = finrank ℝ (P side s) := by
      have h := (hL s₀ hs₀).two_mul_finrank.trans (hL s (hOI hs)).two_mul_finrank.symm
      omega
    have hRank : finrank ℝ (Submodule.span ℝ (range (u s))) = finrank ℝ (P side s₀) :=
      (congrArg (fun L : Submodule ℝ V ↦ finrank ℝ L) hDmap).symm.trans
        (Submodule.equivMapOfInjective D.toLinearMap hDinj (P side s₀)).finrank_eq.symm
    exact Submodule.eq_of_le_of_finrank_eq hle (hRank.trans hEq)
  exact exists_constPrincipal_boundary_coreFrame c P side s₀ (hL s₀ hs₀) b hb hPair'
    hO hsO u (fun i ↦ (hu i).mono hOI) hu₀ huP hκ

end JainFirst.Native.StripAnalysis
