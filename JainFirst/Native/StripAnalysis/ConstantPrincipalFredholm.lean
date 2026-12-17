module

public import JainFirst.Native.StripAnalysis.CoreEnds
public import JainFirst.Native.StripAnalysis.ConstantCoreFrames

/-!
# Fredholm assembly in a constant-principal spatial trivialization

Only smooth local spanning vectors on the two actual trace planes are needed
on the compact section. The construction supplies all local inverse frames,
chooses the finite cover, and uses the arbitrary compatible end models.
-/

public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripCutoffCore stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => ((V × V × V) →L[ℝ] V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem exists_constPrincipal_coreFrames
    (c : StripTransverseModel V) (P : PlaneField) (R : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hBoundary : ∀ (side : Bool) (s : ℝ), |s| ≤ R + 2 →
      ∃ (ι : Type) (_ : Fintype ι) (I : Set ℝ), IsOpen I ∧ s ∈ I ∧
        ∃ q : ℝ → ι → V,
          (∀ i, ContDiffOn ℝ ∞ (fun t ↦ q t i) I) ∧
          (∀ t ∈ I, c.form.IsLagrangian (P side t)) ∧
          (∀ t ∈ I, Submodule.span ℝ (range (q t)) = P side t)) :
    ∀ z ∈ stripCutoffCore R, ∃ F : StripTransverseLocalFrame P c.principal κ,
      F.model = c ∧ z ∈ F.region := by
  rintro ⟨s, t⟩ hz
  have hsc : s ∈ Icc (-R - 2) (R + 2) := hz.1
  have hs : |s| ≤ R + 2 := abs_le.mpr ⟨by linarith [hsc.1], hsc.2⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := hz.2
  by_cases hzero : t = 0
  · subst t
    obtain ⟨ι, hi, I, hI, hsI, q, hq, hLag, hSpan⟩ := hBoundary false s hs
    let _ : Fintype ι := hi
    obtain ⟨F, hModel, hF⟩ := exists_constPrincipal_boundary_coreFrame_of_spanning
      c P false s hI hsI hLag q hq hSpan hκ
    exact ⟨F, hModel, hF⟩
  by_cases hone : t = 1
  · subst t
    obtain ⟨ι, hi, I, hI, hsI, q, hq, hLag, hSpan⟩ := hBoundary true s hs
    let _ : Fintype ι := hi
    obtain ⟨F, hModel, hF⟩ := exists_constPrincipal_boundary_coreFrame_of_spanning
      c P true s hI hsI hLag q hq hSpan hκ
    exact ⟨F, hModel, hF⟩
  have hopen : (s, t) ∈ Floer.openStrip := ⟨ht.1.lt_of_ne (fun h ↦ hzero h.symm), ht.2.lt_of_ne hone⟩
  obtain ⟨F, hModel, hF⟩ := exists_constPrincipal_interior_coreFrame c P hopen hκ
  exact ⟨F, hModel, hF⟩

/-- Local smooth spanning vectors for the actual Lagrangian trace planes and
two compatible end frames suffice to prove Fredholmness of the native strip
linearization in the spatial frame. -/
theorem exists_smallWeight_isFredholm_stripJetOperator_of_constPrincipal
    (c : StripTransverseModel V) (P : PlaneField) (S : Point → Endomorphism)
    (M : Lp Symbol ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V, M z q = q.2.1 + c.principal z q.2.2 + S z q.1)
    (hS : ContinuousOn S Floer.openStrip) {κ : ℝ} (hκ : 0 < κ)
    (hSd : ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖S z‖ ≤ C * Real.exp (-κ * |z.1|))
    (R : ℝ) (hR : 0 ≤ R)
    (left right : StripTransverseLocalFrame P c.principal κ)
    (hleft : {z : Point | z.1 < -R} ⊆ left.region)
    (hright : {z : Point | R < z.1} ⊆ right.region)
    (hBoundary : ∀ (side : Bool) (s : ℝ), |s| ≤ R + 2 →
      ∃ (ι : Type) (_ : Fintype ι) (I : Set ℝ), IsOpen I ∧ s ∈ I ∧
        ∃ q : ℝ → ι → V,
          (∀ i, ContDiffOn ℝ ∞ (fun t ↦ q t i) I) ∧
          (∀ t ∈ I, c.form.IsLagrangian (P side t)) ∧
          (∀ t ∈ I, Submodule.span ℝ (range (q t)) = P side t)) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ → δ < ε → (stripJetOperator δ P 4 M).IsFredholm := by
  have hJ : ContinuousOn c.principal Floer.openStrip := continuousOn_const
  have hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖c.principal z‖ ≤ L :=
    ⟨‖c.principal 0‖, norm_nonneg (c.principal 0), fun _ _ ↦ le_rfl⟩
  apply exists_smallWeight_isFredholm_stripJetOperator_of_core_and_ends P c.principal S M hM
    hJ hS hJb κ hκ hSd R hR left right hleft hright
  intro z hz
  obtain ⟨F, _, hF⟩ := exists_constPrincipal_coreFrames c P R hκ.le hBoundary z hz
  exact ⟨F, hF⟩

/-- The constant-principal criterion applies at a weight chosen for the two
end models and the model used for all compact-core patches. -/
theorem isFredholm_stripJetOperator_of_constPrincipal_at_weight
    (δ : ℝ) (hδ : 0 ≤ δ)
    (c : StripTransverseModel V) (P : PlaneField) (S : Point → Endomorphism)
    (M : Lp Symbol ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V, M z q = q.2.1 + c.principal z q.2.2 + S z q.1)
    (hS : ContinuousOn S Floer.openStrip) {κ : ℝ} (hκ : 0 < κ)
    (hSd : ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖S z‖ ≤ C * Real.exp (-κ * |z.1|))
    (R : ℝ) (hR : 0 ≤ R)
    (left right : StripTransverseLocalFrame P c.principal κ)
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
    (stripJetOperator δ P 4 M).IsFredholm := by
  have hJ : ContinuousOn c.principal Floer.openStrip := continuousOn_const
  have hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖c.principal z‖ ≤ L :=
    ⟨‖c.principal 0‖, norm_nonneg (c.principal 0), fun _ _ ↦ le_rfl⟩
  apply isFredholm_stripJetOperator_of_core_and_ends_at_weight δ hδ P c.principal S M hM
    hJ hS hJb κ hκ hSd R hR left right hleft hright hLeftInv hRightInv
  intro z hz
  obtain ⟨F, hModel, hF⟩ := exists_constPrincipal_coreFrames c P R hκ.le hBoundary z hz
  exact ⟨F, hF, hModel.symm ▸ hCoreInv⟩

end JainFirst.Native.StripAnalysis
