module

public import JainFirst.Native.StripAnalysis.VariablePrincipalFredholm
import all JainFirst.Native.StripAnalysis.ConstantCoreFrames

/-! Boundary models use smoothness on the actual local body window;
no extension of the geometric principal field to the whole strip is required. -/

public noncomputable section

open Function MeasureTheory Module Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block
  (stripPairedBoundaryFrame exists_local_stripPairedBoundaryFrame
    exists_lagrangian_paired_basis exists_lagrangian_fibreEquiv_intertwining)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "edgeHeight" d => (ite (d = true) (1 : ℝ) 0)

/-- Normalize arbitrary smooth spanning vectors at the boundary point, then
obtain a local frame into the fixed transverse comparison pair. -/
theorem exists_variablePrincipal_boundary_coreFrame_of_spanning_form_on
    (c : StripTransverseModel V) (actualForm : SymplecticForm V) (P : PlaneField) (J : Point → AlmostComplexStructure V)
    (side : Bool) (s₀ : ℝ) {U : Set Point} (hU : IsOpen U)
    (hxU : (s₀, edgeHeight side) ∈ U)
    (hJ : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal J) (U ∩ Floer.closedStrip))
    {I : Set ℝ} (hI : IsOpen I) (hs₀ : s₀ ∈ I)
    (hcomp : actualForm.Compatible (J (s₀, edgeHeight side)))
    (hL : ∀ s ∈ I, actualForm.IsLagrangian (P side s))
    {ι : Type} [Fintype ι] (q : ℝ → ι → V)
    (hq : ∀ i, ContDiffOn ℝ ∞ (fun s ↦ q s i) I)
    (hqP : ∀ s ∈ I, Submodule.span ℝ (range (q s)) = P side s)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ F : StripTransverseLocalFrame P (stripAlmostComplexPrincipal J) κ,
      F.model = c ∧ (s₀, edgeHeight side) ∈ F.region := by
  classical
  let x := (s₀, edgeHeight side)
  let J₀ := stripAlmostComplexPrincipal J x
  obtain ⟨b, hb, hPair⟩ := exists_lagrangian_paired_basis hcomp (hL s₀ hs₀)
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
  have hSq (v : V) : J₀ (J₀ v) = -v := (J x).apply_apply v
  have hPair' (i : Fin n) : J₀ (b (Sum.inl i)) = b (Sum.inr i) := hPair i
  obtain ⟨O, hOI, hO, hsO, _, _, hData⟩ :=
    exists_local_stripPairedBoundaryFrame b J₀ hSq hPair' hI hs₀ u hu hu₀
  have huP (s : ℝ) (hs : s ∈ O) : Submodule.span ℝ (range (u s)) = P side s := by
    have hle : Submodule.span ℝ (range (u s)) ≤ P side s := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply Submodule.sum_mem
      intro j _
      apply (P side s).smul_mem
      rw [← hqP s (hOI hs)]
      exact Submodule.subset_span (mem_range_self j)
    let D := stripPairedBoundaryFrame b J₀ (u s)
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
  have hLP : c.form.IsLagrangian (c.planes side s₀) := by
    cases side
    · simpa using c.lowerLagrangian
    · simpa using c.upperLagrangian
  obtain ⟨E, hEP, hE⟩ := exists_lagrangian_fibreEquiv_intertwining
    hcomp c.compatible (hL s₀ hs₀) hLP
  exact exists_variablePrincipal_boundary_coreFrame c P (stripAlmostComplexPrincipal J) side s₀ hU
    hxU hJ (fun z _ ↦ ContinuousLinearMap.ext fun v ↦ (J z).apply_apply v)
    b hb hPair' hO hsO u (fun i ↦ (hu i).mono hOI) hu₀ huP E hE hEP hκ

end JainFirst.Native.StripAnalysis
