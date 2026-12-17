module

public import JainFirst.Native.StripAnalysis.CoreEnds
public import JainFirst.Native.StripAnalysis.VariableBoundaryFrame
import all JainFirst.Native.StripAnalysis.ConstantCoreFrames
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Fredholm assembly for an arbitrary compatible varying principal field

Every compact-core point compares with one fixed transverse model. The edge
construction uses real spanning vectors in the actual boundary planes and
the principal coefficient at the boundary point. The same selected weight
is used for both geometric ends and all compact-core patches.
-/

public noncomputable section

open Function MeasureTheory Module Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripCutoffCore stripConstantPrincipal
  stripPairedBoundaryFrame exists_local_stripPairedBoundaryFrame exists_lagrangian_paired_basis
  exists_lagrangian_fibreEquiv_intertwining)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => ((V × V × V) →L[ℝ] V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)
local notation "edgeHeight" d => (ite (d = true) (1 : ℝ) 0)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Read a pointwise almost complex structure as a native principal matrix. -/
@[expose] def stripAlmostComplexPrincipal (J : Point → AlmostComplexStructure V) : Point → Endomorphism :=
  fun z ↦ (J z).toLinearMap.toContinuousLinearMap

private theorem square_stripAlmostComplexPrincipal (J : Point → AlmostComplexStructure V) (z : Point) :
    stripAlmostComplexPrincipal J z * stripAlmostComplexPrincipal J z = -1 := by
  apply ContinuousLinearMap.ext
  intro v
  exact (J z).apply_apply v

/-- Normalize arbitrary smooth spanning vectors at the boundary point, then
obtain a local frame into the fixed transverse comparison pair. -/
theorem exists_variablePrincipal_boundary_coreFrame_of_spanning_form
    (c : StripTransverseModel V) (actualForm : SymplecticForm V) (P : PlaneField) (J : Point → AlmostComplexStructure V)
    (hJ : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal J) Floer.closedStrip)
    (side : Bool) (s₀ : ℝ) {I : Set ℝ} (hI : IsOpen I) (hs₀ : s₀ ∈ I)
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
  exact exists_variablePrincipal_boundary_coreFrame c P (stripAlmostComplexPrincipal J) side s₀ isOpen_univ
    (mem_univ _) (by simpa only [univ_inter] using hJ) (fun z _ ↦ square_stripAlmostComplexPrincipal J z)
    b hb hPair' hO hsO u (fun i ↦ (hu i).mono hOI) hu₀ huP E hE hEP hκ

/-- Core comparison for the special case where the actual form is the model form. -/
theorem exists_variablePrincipal_boundary_coreFrame_of_spanning
    (c : StripTransverseModel V) (P : PlaneField) (J : Point → AlmostComplexStructure V)
    (hJ : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal J) Floer.closedStrip)
    (side : Bool) (s₀ : ℝ) {I : Set ℝ} (hI : IsOpen I) (hs₀ : s₀ ∈ I)
    (hcomp : c.form.Compatible (J (s₀, edgeHeight side)))
    (hL : ∀ s ∈ I, c.form.IsLagrangian (P side s))
    {ι : Type} [Fintype ι] (q : ℝ → ι → V)
    (hq : ∀ i, ContDiffOn ℝ ∞ (fun s ↦ q s i) I)
    (hqP : ∀ s ∈ I, Submodule.span ℝ (range (q s)) = P side s)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ F : StripTransverseLocalFrame P (stripAlmostComplexPrincipal J) κ,
      F.model = c ∧ (s₀, edgeHeight side) ∈ F.region :=
  exists_variablePrincipal_boundary_coreFrame_of_spanning_form c c.form P J hJ side s₀ hI hs₀
    hcomp hL q hq hqP hκ

private theorem exists_variablePrincipal_coreFrames
    (c : StripTransverseModel V) (actualForm : SymplecticForm V) (L : Submodule ℝ V) (hL : actualForm.IsLagrangian L)
    (P : PlaneField) (J : Point → AlmostComplexStructure V)
    (hJ : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal J) Floer.closedStrip)
    (hc : ∀ z ∈ Floer.closedStrip, actualForm.Compatible (J z))
    (R : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hBoundary : ∀ (side : Bool) (s : ℝ), |s| ≤ R + 2 →
      ∃ (ι : Type) (_ : Fintype ι) (I : Set ℝ), IsOpen I ∧ s ∈ I ∧
        ∃ q : ℝ → ι → V,
          (∀ i, ContDiffOn ℝ ∞ (fun t ↦ q t i) I) ∧
          (∀ t ∈ I, actualForm.IsLagrangian (P side t)) ∧
          (∀ t ∈ I, Submodule.span ℝ (range (q t)) = P side t)) :
    ∀ z ∈ stripCutoffCore R, ∃ F : StripTransverseLocalFrame P (stripAlmostComplexPrincipal J) κ,
      F.model = c ∧ z ∈ F.region := by
  rintro ⟨s, t⟩ hz
  have hsc : s ∈ Icc (-R - 2) (R + 2) := hz.1
  have hs : |s| ≤ R + 2 := abs_le.mpr ⟨by linarith [hsc.1], hsc.2⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := hz.2
  by_cases hzero : t = 0
  · subst t
    obtain ⟨ι, hi, I, hI, hsI, q, hq, hLag, hSpan⟩ := hBoundary false s hs
    let _ : Fintype ι := hi
    exact exists_variablePrincipal_boundary_coreFrame_of_spanning_form c actualForm P J hJ false s hI hsI
      (hc (s, 0) ht) hLag q hq hSpan hκ
  by_cases hone : t = 1
  · subst t
    obtain ⟨ι, hi, I, hI, hsI, q, hq, hLag, hSpan⟩ := hBoundary true s hs
    let _ : Fintype ι := hi
    exact exists_variablePrincipal_boundary_coreFrame_of_spanning_form c actualForm P J hJ true s hI hsI
      (hc (s, 1) ht) hLag q hq hSpan hκ
  have hopen : (s, t) ∈ Floer.openStrip := ⟨ht.1.lt_of_ne (fun h ↦ hzero h.symm), ht.2.lt_of_ne hone⟩
  obtain ⟨E, _, hE⟩ := exists_lagrangian_fibreEquiv_intertwining
    (hc (s, t) ht) c.compatible hL c.lowerLagrangian
  exact exists_variablePrincipal_interior_coreFrame c P (stripAlmostComplexPrincipal J)
    (isOpen_Ioo.preimage continuous_snd) Subset.rfl hopen (hJ.mono inter_subset_right)
    (fun z _ ↦ square_stripAlmostComplexPrincipal J z) E hE hκ

/-- Fredholmness of the literal weighted strip operator for a smoothly
varying compatible principal field, at a weight fixed in advance. -/
theorem isFredholm_stripJetOperator_of_variablePrincipal_form_at_weight
    (δ : ℝ) (hδ : 0 ≤ δ) (c : StripTransverseModel V)
    (actualForm : SymplecticForm V) (L : Submodule ℝ V) (hL : actualForm.IsLagrangian L)
    (P : PlaneField) (J : Point → AlmostComplexStructure V) (S : Point → Endomorphism)
    (hJ : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal J) Floer.closedStrip)
    (hc : ∀ z ∈ Floer.closedStrip, actualForm.Compatible (J z))
    (M : Lp Symbol ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V, M z q = q.2.1 + stripAlmostComplexPrincipal J z q.2.2 + S z q.1)
    (hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖stripAlmostComplexPrincipal J z‖ ≤ L)
    (hS : ContinuousOn S Floer.openStrip) {κ : ℝ} (hκ : 0 < κ)
    (hSd : ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖S z‖ ≤ C * Real.exp (-κ * |z.1|))
    (R : ℝ) (hR : 0 ≤ R) (left right : StripTransverseLocalFrame P (stripAlmostComplexPrincipal J) κ)
    (hleft : {z : Point | z.1 < -R} ⊆ left.region)
    (hright : {z : Point | R < z.1} ⊆ right.region)
    (hCoreInv : (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible)
    (hLeftInv : (stripConstantPrincipal (left.model.principal 0) δ left.model.planes 4).IsInvertible)
    (hRightInv : (stripConstantPrincipal (right.model.principal 0) δ right.model.planes 4).IsInvertible)
    (hBoundary : ∀ (side : Bool) (s : ℝ), |s| ≤ R + 2 →
      ∃ (ι : Type) (_ : Fintype ι) (I : Set ℝ), IsOpen I ∧ s ∈ I ∧
        ∃ q : ℝ → ι → V,
          (∀ i, ContDiffOn ℝ ∞ (fun t ↦ q t i) I) ∧
          (∀ t ∈ I, actualForm.IsLagrangian (P side t)) ∧
          (∀ t ∈ I, Submodule.span ℝ (range (q t)) = P side t)) :
    (stripJetOperator δ P 4 M).IsFredholm := by
  apply isFredholm_stripJetOperator_of_core_and_ends_at_weight δ hδ P (stripAlmostComplexPrincipal J) S M hM
    (hJ.continuousOn.mono fun _ hz ↦ Ioo_subset_Icc_self hz)
    hS hJb κ hκ hSd R hR left right hleft hright hLeftInv hRightInv
  intro z hz
  obtain ⟨F, hModel, hF⟩ := exists_variablePrincipal_coreFrames c actualForm L hL P J hJ hc R hκ.le hBoundary z hz
  exact ⟨F, hF, hModel.symm ▸ hCoreInv⟩


/-- Fredholmness when the actual form is the reference model form. -/
theorem isFredholm_stripJetOperator_of_variablePrincipal_at_weight
    (δ : ℝ) (hδ : 0 ≤ δ) (c : StripTransverseModel V)
    (P : PlaneField) (J : Point → AlmostComplexStructure V) (S : Point → Endomorphism)
    (hJ : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal J) Floer.closedStrip)
    (hc : ∀ z ∈ Floer.closedStrip, c.form.Compatible (J z))
    (M : Lp Symbol ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V, M z q = q.2.1 + stripAlmostComplexPrincipal J z q.2.2 + S z q.1)
    (hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖stripAlmostComplexPrincipal J z‖ ≤ L)
    (hS : ContinuousOn S Floer.openStrip) {κ : ℝ} (hκ : 0 < κ)
    (hSd : ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖S z‖ ≤ C * Real.exp (-κ * |z.1|))
    (R : ℝ) (hR : 0 ≤ R) (left right : StripTransverseLocalFrame P (stripAlmostComplexPrincipal J) κ)
    (hleft : {z : Point | z.1 < -R} ⊆ left.region)
    (hright : {z : Point | R < z.1} ⊆ right.region)
    (hCoreInv : (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible)
    (hLeftInv : (stripConstantPrincipal (left.model.principal 0) δ left.model.planes 4).IsInvertible)
    (hRightInv : (stripConstantPrincipal (right.model.principal 0) δ right.model.planes 4).IsInvertible)
    (hBoundary : ∀ (side : Bool) (s : ℝ), |s| ≤ R + 2 →
      ∃ (ι : Type) (_ : Fintype ι) (I : Set ℝ), IsOpen I ∧ s ∈ I ∧
        ∃ q : ℝ → ι → V,
          (∀ i, ContDiffOn ℝ ∞ (fun t ↦ q t i) I) ∧
          (∀ t ∈ I, c.form.IsLagrangian (P side t)) ∧
          (∀ t ∈ I, Submodule.span ℝ (range (q t)) = P side t)) :
    (stripJetOperator δ P 4 M).IsFredholm :=
  isFredholm_stripJetOperator_of_variablePrincipal_form_at_weight δ hδ c c.form c.lowerPlane c.lowerLagrangian
    P J S hJ hc M hM hJb hS hκ hSd R hR left right hleft hright hCoreInv hLeftInv hRightInv hBoundary

end JainFirst.Native.StripAnalysis
