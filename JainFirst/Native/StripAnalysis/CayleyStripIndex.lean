module

public import JainFirst.Native.StripAnalysis.CayleyPrincipalIndex
public import JainFirst.Native.StripAnalysis.CompactPerturbation
import all JainFirst.Analysis.CompactCompatiblePrincipalPath
import all JainFirst.Native.StripAnalysis.PrincipalHomotopy
import all JainFirst.Native.BlockF2FibreTransport
import all JainFirst.Native.StripAnalysis.VariablePrincipalFredholm

/-!
# Decaying lower-order terms in the compatible principal index reduction

The compatible homotopy is constructed using the maintained Cayley chart.
Its norm continuity comes from the compactified coefficient family, and
its Fredholmness from the same geometric end models and moving-plane
frames. The conclusion concerns the actual integer Fredholm index.
-/

public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block (stripPrincipalJet stripConstantPrincipal stripConstantPrincipal_ae)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {V : Type} {K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace K] [CompactSpace K]

local notation "Point" => (ℝ × ℝ)
local notation "End" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => ((V × V × V) →L[ℝ] V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Removing the decaying zeroth-order term and deforming the principal part
gives the same index and Fredholmness of both operators on the fixed domain. -/
theorem fredholm_index_stripJet_of_compact_compatible_with_round_fredholm
    (δ : ℝ) (hδ : 0 ≤ δ) (c : StripTransverseModel V)
    (ω₀ : SymplecticForm V) (J₀ : AlmostComplexStructure V) (h₀ : ω₀.Compatible J₀)
    (L : Submodule ℝ V) (hL : ω₀.IsLagrangian L) (P : Planes)
    (J : C(K, AlmostComplexStructure V)) (hJ : ∀ k, ω₀.Compatible (J k))
    (q : C(Point, K))
    (hSmooth : ContDiffOn ℝ ∞ (fun z ↦ (J (q z)).toLinearMap.toContinuousLinearMap) Floer.closedStrip)
    (M : Lp Symbol ∞ μStrip) (a : Lp End ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ v : V × V × V,
      M z v = v.2.1 + (J (q z)).toLinearMap.toContinuousLinearMap v.2.2 + a z v.1)
    {κ : ℝ} (hκ : 0 < κ)
    {C : ℝ} (hC : 0 ≤ C) (hDecay : ∀ᵐ z ∂μStrip, ‖a z‖ ≤ C * Real.exp (-κ * |z.1|))
    (R : ℝ) (hR : 0 ≤ R)
    (left right : StripTransverseLocalFrame P (fun _ ↦ J₀.toLinearMap.toContinuousLinearMap) κ)
    (hleft : {z : Point | z.1 < -R} ⊆ left.region)
    (hright : {z : Point | R < z.1} ⊆ right.region)
    (hfixed : ∀ z ∈ (left.region ∪ right.region) ∩ Floer.closedStrip, J (q z) = J₀)
    (hCoreInv : (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible)
    (hLeftInv : (stripConstantPrincipal (left.model.principal 0) δ left.model.planes 4).IsInvertible)
    (hRightInv : (stripConstantPrincipal (right.model.principal 0) δ right.model.planes 4).IsInvertible)
    (hBoundary : ∀ (side : Bool) (s : ℝ), |s| ≤ R + 2 →
      ∃ (ι : Type) (_ : Fintype ι) (I : Set ℝ), IsOpen I ∧ s ∈ I ∧
        ∃ a : ℝ → ι → V,
          (∀ i, ContDiffOn ℝ ∞ (fun t ↦ a t i) I) ∧
          (∀ t ∈ I, ω₀.IsLagrangian (P side t)) ∧
          (∀ t ∈ I, Submodule.span ℝ (range (a t)) = P side t)) :
    (stripJetOperator δ P 4 M).IsFredholm ∧
      (stripJetOperator δ P 4 M).index =
        (stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap δ P 4).index ∧
      (stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap δ P 4).IsFredholm := by
  let H : End →L[ℝ] Symbol :=
    (ContinuousLinearMap.compL ℝ (V × V × V) V V).flip
      (ContinuousLinearMap.fst ℝ V (V × V))
  let A := H.compLpL ∞ μStrip a
  let N := M - A
  have hNae : ∀ᵐ z ∂μStrip, N z = M z - (a z).comp (ContinuousLinearMap.fst ℝ V (V × V)) := by
    filter_upwards [Lp.coeFn_sub M A, H.coeFn_compLpL a] with z hn ha
    change N z = M z - A z at hn
    rw [hn, ha]
    rfl
  have hN : ∀ᵐ z ∂μStrip, ∀ v : V × V × V,
      N z v = v.2.1 + (J (q z)).toLinearMap.toContinuousLinearMap v.2.2 := by
    filter_upwards [hNae, hM] with z hn hm
    intro v
    rw [hn]
    change M z v - a z v.1 = _
    rw [hm v]
    exact add_sub_cancel_right _ _
  have hRef := fredholm_index_stripPrincipal_of_compact_compatible_with_round_fredholm
    δ hδ c ω₀ J₀ h₀ L hL P J hJ q hSmooth N hN hκ R hR left right hleft hright hfixed hCoreInv hLeftInv hRightInv hBoundary
  have hDiff : ∀ᵐ z ∂μStrip, M z - N z =
      (a z).comp (ContinuousLinearMap.fst ℝ V (V × V)) := by
    filter_upwards [hNae] with z hz
    rw [hz]
    exact sub_sub_cancel _ _
  let : Fact ((1 : ℝ≥0∞) ≤ ((4 : NNReal) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hFull := fredholm_index_stripJetOperator_of_exp_decay δ hδ P
    (p := 4) (by norm_num) M N a hC hκ hDiff hDecay hRef.1
  exact ⟨hFull.1, hFull.2.trans hRef.2.1, hRef.2.2⟩

/-- Construct the compatible principal homotopy, then remove the actual decaying
zeroth-order term by compactness on the same weighted moving-plane domain. -/
theorem fredholm_index_stripJet_of_compact_compatible
    (δ : ℝ) (hδ : 0 ≤ δ) (c : StripTransverseModel V)
    (ω₀ : SymplecticForm V) (J₀ : AlmostComplexStructure V) (h₀ : ω₀.Compatible J₀)
    (L : Submodule ℝ V) (hL : ω₀.IsLagrangian L) (P : Planes)
    (J : C(K, AlmostComplexStructure V)) (hJ : ∀ k, ω₀.Compatible (J k))
    (q : C(Point, K))
    (hSmooth : ContDiffOn ℝ ∞ (fun z ↦ (J (q z)).toLinearMap.toContinuousLinearMap) Floer.closedStrip)
    (M : Lp Symbol ∞ μStrip) (a : Lp End ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ v : V × V × V,
      M z v = v.2.1 + (J (q z)).toLinearMap.toContinuousLinearMap v.2.2 + a z v.1)
    {κ : ℝ} (hκ : 0 < κ)
    {C : ℝ} (hC : 0 ≤ C) (hDecay : ∀ᵐ z ∂μStrip, ‖a z‖ ≤ C * Real.exp (-κ * |z.1|))
    (R : ℝ) (hR : 0 ≤ R)
    (left right : StripTransverseLocalFrame P (fun _ ↦ J₀.toLinearMap.toContinuousLinearMap) κ)
    (hleft : {z : Point | z.1 < -R} ⊆ left.region)
    (hright : {z : Point | R < z.1} ⊆ right.region)
    (hfixed : ∀ z ∈ (left.region ∪ right.region) ∩ Floer.closedStrip, J (q z) = J₀)
    (hCoreInv : (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible)
    (hLeftInv : (stripConstantPrincipal (left.model.principal 0) δ left.model.planes 4).IsInvertible)
    (hRightInv : (stripConstantPrincipal (right.model.principal 0) δ right.model.planes 4).IsInvertible)
    (hBoundary : ∀ (side : Bool) (s : ℝ), |s| ≤ R + 2 →
      ∃ (ι : Type) (_ : Fintype ι) (I : Set ℝ), IsOpen I ∧ s ∈ I ∧
        ∃ a : ℝ → ι → V,
          (∀ i, ContDiffOn ℝ ∞ (fun t ↦ a t i) I) ∧
          (∀ t ∈ I, ω₀.IsLagrangian (P side t)) ∧
          (∀ t ∈ I, Submodule.span ℝ (range (a t)) = P side t)) :
    (stripJetOperator δ P 4 M).IsFredholm ∧
      (stripJetOperator δ P 4 M).index =
        (stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap δ P 4).index := by
  have h := fredholm_index_stripJet_of_compact_compatible_with_round_fredholm
    δ hδ c ω₀ J₀ h₀ L hL P J hJ q hSmooth M a hM hκ hC hDecay R hR left right
    hleft hright hfixed hCoreInv hLeftInv hRightInv hBoundary
  exact ⟨h.1, h.2.1⟩

end JainFirst.Native.StripAnalysis
