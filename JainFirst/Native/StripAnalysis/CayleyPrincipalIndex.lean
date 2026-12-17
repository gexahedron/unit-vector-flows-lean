module

public import JainFirst.Analysis.CompactCompatiblePrincipalPath
public import JainFirst.Native.StripAnalysis.PrincipalHomotopy
import all JainFirst.Analysis.CompactCompatiblePrincipalPath
import all JainFirst.Native.StripAnalysis.PrincipalHomotopy
import all JainFirst.Native.BlockF2FibreTransport
import all JainFirst.Native.StripAnalysis.VariablePrincipalFredholm

/-!
# Reduction to the round principal operator on the same moving planes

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

/-- The compatible principal homotopy preserves the integer index and proves
Fredholmness of both endpoints on the same weighted moving-plane domain. -/
theorem fredholm_index_stripPrincipal_of_compact_compatible_with_round_fredholm
    (δ : ℝ) (hδ : 0 ≤ δ) (c : StripTransverseModel V)
    (ω₀ : SymplecticForm V) (J₀ : AlmostComplexStructure V) (h₀ : ω₀.Compatible J₀)
    (L : Submodule ℝ V) (hL : ω₀.IsLagrangian L) (P : Planes)
    (J : C(K, AlmostComplexStructure V)) (hJ : ∀ k, ω₀.Compatible (J k))
    (q : C(Point, K))
    (hSmooth : ContDiffOn ℝ ∞ (fun z ↦ (J (q z)).toLinearMap.toContinuousLinearMap) Floer.closedStrip)
    (M : Lp Symbol ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ v : V × V × V,
      M z v = v.2.1 + (J (q z)).toLinearMap.toContinuousLinearMap v.2.2)
    {κ : ℝ} (hκ : 0 < κ) (R : ℝ) (hR : 0 ≤ R)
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
  let JC : unitInterval → Point → AlmostComplexStructure V :=
    fun t z ↦ compactCompatiblePrincipalPath h₀ J hJ t (q z)
  have hJet : Continuous (stripPrincipalJet : End → Symbol) := by
    unfold stripPrincipalJet
    exact continuous_const.add (continuous_id.clm_comp continuous_const)
  let sym (t : unitInterval) : C(K, Symbol) :=
    ⟨fun k ↦ stripPrincipalJet (compactCompatiblePrincipalCoefficient h₀ J hJ t k),
      hJet.comp (compactCompatiblePrincipalCoefficient h₀ J hJ t).continuous⟩
  have hsym : Continuous sym := ContinuousMap.continuous_of_continuous_uncurry _
    (hJet.comp (continuous_compactCompatiblePrincipalPath h₀ J hJ))
  let coeff (t : unitInterval) : Point →ᵇ Symbol :=
    (BoundedContinuousFunction.mkOfCompact (sym t)).compContinuous q
  have hcoeff : Continuous coeff :=
    (BoundedContinuousFunction.continuous_compContinuous q).comp
      ((ContinuousMap.isometryEquivBoundedOfCompact K Symbol).continuous.comp hsym)
  let MC (t : unitInterval) := BoundedContinuousFunction.toLpTop μStrip ℝ (coeff t)
  have hMC : Continuous MC := (BoundedContinuousFunction.toLpTop μStrip ℝ).continuous.comp hcoeff
  have hMCae (t : unitInterval) : ∀ᵐ z ∂μStrip, ∀ v : V × V × V,
      MC t z v = v.2.1 + stripAlmostComplexPrincipal (JC t) z v.2.2 +
        (0 : Point → End) z v.1 := by
    filter_upwards [BoundedContinuousFunction.coeFn_toLpTop μStrip (𝕜 := ℝ) (coeff t)] with z hz
    intro v
    change MC t z = coeff t z at hz
    rw [hz]
    change v.2.1 + (compactCompatiblePrincipalPath h₀ J hJ t (q z)) v.2.2 =
      v.2.1 + (compactCompatiblePrincipalPath h₀ J hJ t (q z)) v.2.2 + 0
    exact (add_zero _).symm
  have hJC (t : unitInterval) :
      ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal (JC t)) Floer.closedStrip :=
    contDiffOn_compactCompatiblePrincipalPullback h₀ J hJ q hSmooth t
  have hBound (t : unitInterval) : ∃ B ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip,
      ‖stripAlmostComplexPrincipal (JC t) z‖ ≤ B := by
    let b := BoundedContinuousFunction.mkOfCompact
      (compactCompatiblePrincipalCoefficient h₀ J hJ t)
    exact ⟨‖b‖, norm_nonneg b, fun z _ ↦ b.norm_coe_le_norm (q z)⟩
  have hzero (z : Point) : JC 0 z = J₀ := compactCompatiblePrincipalPath_zero h₀ J hJ (q z)
  let left' := left.congrPrincipal (K := stripAlmostComplexPrincipal (JC 0))
    (fun z _ ↦ congrArg (fun A : AlmostComplexStructure V ↦ A.toLinearMap.toContinuousLinearMap)
      (hzero z))
  let right' := right.congrPrincipal (K := stripAlmostComplexPrincipal (JC 0))
    (fun z _ ↦ congrArg (fun A : AlmostComplexStructure V ↦ A.toLinearMap.toContinuousLinearMap)
      (hzero z))
  have hFixed (t : unitInterval) (z : Point)
      (hz : z ∈ (left'.region ∪ right'.region) ∩ Floer.closedStrip) : JC t z = JC 0 z :=
    (compactCompatiblePrincipalPath_eq_reference h₀ J hJ t (hfixed z hz)).trans (hzero z).symm
  have hIndex := fredholm_index_stripJetOperator_of_compatible_homotopy
    (0 : unitInterval) δ hδ c ω₀ L hL P JC (fun _ ↦ 0) MC hMC hMCae hJC
    (fun t z _ ↦ compactCompatiblePrincipalPath_compatible h₀ J hJ t (q z)) hBound
    (fun _ ↦ continuousOn_const) hκ
    (fun _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp⟩)
    R hR left' right' hleft hright hFixed hCoreInv hLeftInv hRightInv hBoundary
  have hOne : MC 1 = M := by
    apply Lp.ext
    filter_upwards [hMCae 1, hM] with z hpath hactual
    apply ContinuousLinearMap.ext
    intro v
    rw [hpath v, hactual v]
    simp only [Pi.zero_apply, zero_apply, add_zero]
    congr 1
    exact congrArg (fun A : AlmostComplexStructure V ↦ A v.2.2)
      (compactCompatiblePrincipalPath_one h₀ J hJ (q z))
  have hZero : stripJetOperator δ P 4 (MC 0) =
      stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap δ P 4 := by
    ext1 x
    apply Lp.ext
    filter_upwards [stripJetOperator_ae δ P 4 (MC 0) x, hMCae 0,
      stripConstantPrincipal_ae J₀.toLinearMap.toContinuousLinearMap δ P 4 x] with z hop hsym hconst
    rw [hop, hsym (x.val z), hconst]
    simp only [Pi.zero_apply, zero_apply, add_zero]
    congr 1
    exact congrArg (fun A : AlmostComplexStructure V ↦ A (x.val z).2.2) (hzero z)
  have hAtOne := hIndex (1 : unitInterval)
  have hAtZero := (hIndex (0 : unitInterval)).1
  rw [hOne, hZero] at hAtOne
  rw [hZero] at hAtZero
  exact ⟨hAtOne.1, hAtOne.2, hAtZero⟩

/-- A compact family of compatible principal matrices equal to the round
reference on the geometric ends has the same actual index as that
reference on the unchanged moving-plane domain. -/
theorem fredholm_index_stripPrincipal_of_compact_compatible
    (δ : ℝ) (hδ : 0 ≤ δ) (c : StripTransverseModel V)
    (ω₀ : SymplecticForm V) (J₀ : AlmostComplexStructure V) (h₀ : ω₀.Compatible J₀)
    (L : Submodule ℝ V) (hL : ω₀.IsLagrangian L) (P : Planes)
    (J : C(K, AlmostComplexStructure V)) (hJ : ∀ k, ω₀.Compatible (J k))
    (q : C(Point, K))
    (hSmooth : ContDiffOn ℝ ∞ (fun z ↦ (J (q z)).toLinearMap.toContinuousLinearMap) Floer.closedStrip)
    (M : Lp Symbol ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ v : V × V × V,
      M z v = v.2.1 + (J (q z)).toLinearMap.toContinuousLinearMap v.2.2)
    {κ : ℝ} (hκ : 0 < κ) (R : ℝ) (hR : 0 ≤ R)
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
  have h := fredholm_index_stripPrincipal_of_compact_compatible_with_round_fredholm
    δ hδ c ω₀ J₀ h₀ L hL P J hJ q hSmooth M hM hκ R hR left right
    hleft hright hfixed hCoreInv hLeftInv hRightInv hBoundary
  exact ⟨h.1, h.2.1⟩

end JainFirst.Native.StripAnalysis
