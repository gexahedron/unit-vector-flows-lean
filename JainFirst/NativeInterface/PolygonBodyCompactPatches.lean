module

public import JainFirst.NativeInterface.PolygonInteriorCompactCommutators
public import JainFirst.NativeInterface.PolygonBoundaryCompactCommutators
import all JainFirst.NativeInterface.Sobolev
import all JainFirst.NativeInterface.V2.Strips

/-! A single choice of the actual four local maps has both compact
commutators and both literal scalar patch compositions. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal

namespace JainFirst.NativeInterface.PolygonBodyLocalization

open Floer V2
open JainFirst.Native.StripAnalysis (stripCRJetCoefficient)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "End" V:max => (V →L[ℝ] V)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} {d : Domain n} {S : SobolevData}
  {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
  (F : Fin (n+1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
  {τ σ : ℂ → ℂ} {J Bc : ℂ → End V} (J₀ B₀ : End W)
  (D : PolygonW1p S d F p →L[ℝ] PolygonLp (V := V) S p)
  (M : StripW1p 0 Q p →L[ℝ] Lp W p μ)

local notation "Nrow" => (fun z ↦ nativeBodyJetRow
  (polygonPartnerCoordinates S d d τ σ z) (J z) (Bc z))
local notation "Mrow" => stripCRJetCoefficient J₀ B₀

/-- A compact translated body chart yields the four actual local
parametrix maps with the prescribed scalar product on the physical window. -/
theorem InteriorPatch.exists_compactParametrixMaps (P : InteriorPatch)
    (hp : 2 < p) (hS : S.Valid d) (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    (hJ : ContDiffOn ℝ ∞ J d.surface) (hJ₂ : ∀ z ∈ d.surface, J z * J z = -1)
    (hBc : ContDiffOn ℝ ∞ Bc d.surface) (hJ₀ : J₀ * J₀ = -1)
    (hD : ∀ x, (D x : ℂ → V) =ᵐ[S.measure] fun z ↦ Nrow z (x.val z))
    (hM : ∀ y, (M y : Point → W) =ᵐ[μ] fun q ↦ Mrow (y.val q))
    (A : Point → V →L[ℝ] W) (hA : ContDiff ℝ ∞ A) (hASupp : tsupport A ⊆ P.model)
    (hIntA : ∀ q ∈ P.model, ∀ v, J₀ (A q v) = A q (J (P.chart q) v))
    (B : Point → W →L[ℝ] V) (hB : ContDiff ℝ ∞ B) (hBSupp : tsupport B ⊆ P.model)
    (hIntB : ∀ z ∈ P.physical, ∀ v, J z (B (P.chart.symm z) v) = B (P.chart.symm z) (J₀ v))
    (η : Point → ℝ) (hη : ContDiff ℝ ∞ η) (hηSupp : tsupport η ⊆ P.model)
    (hGuard : ∀ q ∈ P.model, q ∈ tsupport A → η q = 1)
    (ρ : ℂ → ℝ)
    (hProd : ∀ z ∈ P.physical, ∀ v, B (P.chart.symm z) (A (P.chart.symm z) v) = ρ z • v) :
    ∃ (RX : PolygonW1p S d F p →L[ℝ] StripW1p 0 Q p)
      (LX : StripW1p 0 Q p →L[ℝ] PolygonW1p S d F p)
      (RY : PolygonLp (V := V) S p →L[ℝ] Lp W p μ)
      (LY : Lp W p μ →L[ℝ] PolygonLp (V := V) S p),
      IsCompactOperator (M.comp RX - RY.comp D) ∧ IsCompactOperator (D.comp LX - LY.comp M) ∧
      (∀ x, (fun z ↦ ((LX (RX x)).val z).1) =ᵐ[S.measure] (P.physical : Set ℂ).indicator
        (fun z ↦ ρ z • (x.val z).1)) ∧
      ∀ y, (LY (RY y) : ℂ → V) =ᵐ[S.measure]
        (P.physical : Set ℂ).indicator (fun z ↦ ρ z • y z) := by
  obtain ⟨RX,hRX⟩ := P.exists_readW1p (p := (p : ℝ≥0∞)) A hA hASupp hS F Q
  obtain ⟨LX,hLX⟩ := P.exists_writeW1p (p := (p : ℝ≥0∞)) B hB hBSupp hS F Q
  obtain ⟨RY,LY,hRY,hLY,hYComp⟩ := P.exists_targetReadWrite (p := (p : ℝ≥0∞)) hS
    (fun q ↦ bodyTargetReadFactor S J (P.chart q) 1 (A q))
    (fun z ↦ bodyTargetWriteFactor S J z 1 (B (P.chart.symm z)))
    (P.targetReadFactor_contDiffOn hS hJ hJ₂ A hA).continuousOn
    (P.targetWriteFactor_contDiffOn hS hJ B hB).continuousOn
  have hRead := P.isCompactOperator_read_commutator F Q J₀ B₀ D M hp hS hτ hσ hJ hJ₂ hBc hD hM
    A hA hIntA η hη hηSupp hGuard RX RY (P.readW1p_jetCoefficient_ae F Q A RX hRX) hRY
  have hWrite := P.isCompactOperator_write_commutator F Q J₀ B₀ D M hp hS hτ hσ hJ hJ₂ hBc hJ₀ hD hM
    B hB hIntB LX LY hLX hLY
  refine ⟨RX,LX,RY,LY,hRead,hWrite,?_,?_⟩
  · intro x
    filter_upwards [P.write_read_value_ae hS F Q A B RX LX hRX hLX x] with z hz
    by_cases hzW : z ∈ (P.physical : Set ℂ)
    · simpa only [indicator_of_mem hzW,hProd z hzW] using hz
    · simpa only [indicator_of_notMem hzW] using hz
  · intro y
    filter_upwards [hYComp y] with z hz
    by_cases hzW : z ∈ (P.physical : Set ℂ)
    · have hzS := P.physicalClosure_subset_surface d (P.physical_subset_closure hzW)
      rw [indicator_of_mem hzW,P.chart.apply_symm_apply] at hz
      rw [indicator_of_mem hzW]
      exact hz.trans
        (bodyTargetFactors_comp_apply hS hzS (hJ₂ z hzS) (c := 1) one_ne_zero _ _ (hProd z hzW) (y z))
    · simpa only [indicator_of_notMem hzW] using hz

/-- On the boundary the same four maps also preserve the actual chosen
lower trace in each direction. Their upper model edge lies outside support. -/
theorem BoundaryPatch.exists_compactParametrixMaps {i : Fin (n+1)} (P : BoundaryPatch d i)
    (hp : 2 < p) (hS : S.Valid d) (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    (hJ : ContDiffOn ℝ ∞ J d.surface) (hJ₂ : ∀ z ∈ d.surface, J z * J z = -1)
    (hBc : ContDiffOn ℝ ∞ Bc d.surface) (hJ₀ : J₀ * J₀ = -1)
    (hD : ∀ x, (D x : ℂ → V) =ᵐ[S.measure] fun z ↦ Nrow z (x.val z))
    (hM : ∀ y, (M y : Point → W) =ᵐ[μ] fun q ↦ Mrow (y.val q))
    (A : Point → V →L[ℝ] W) (hA : ContDiffOn ℝ ∞ A closedStrip)
    (hASupp : tsupport A ⊆ P.modelWindow)
    (hIntA : ∀ q ∈ P.modelSurface, ∀ v, J₀ (A q v) = A q (J (P.chart q) v))
    (hTraceA : ∀ s, (s,0) ∈ P.modelWindow →
      MapsTo (A (s,0)) (F i (P.chart (s,0))) (Q false s))
    (B : Point → W →L[ℝ] V) (hB : ContDiffOn ℝ ∞ B closedStrip)
    (hBSupp : tsupport B ⊆ P.modelWindow)
    (hIntB : ∀ q ∈ P.modelSurface, ∀ v, J (P.chart q) (B q v) = B q (J₀ v))
    (hTraceB : ∀ s, (s,0) ∈ P.modelWindow →
      MapsTo (B (s,0)) (Q false s) (F i (P.chart (s,0))))
    (η : Point → ℝ) (hη : ContDiff ℝ ∞ η) (hηSupp : tsupport η ⊆ P.modelWindow)
    (hGuard : ∀ q ∈ P.modelInterior, q ∈ tsupport A → η q = 1)
    (ρ : ℂ → ℝ) (hProd : ∀ z ∈ P.physicalInterior, ∀ v, B (P.inverse z) (A (P.inverse z) v) = ρ z • v) :
    ∃ (RX : PolygonW1p S d F p →L[ℝ] StripW1p 0 Q p)
      (LX : StripW1p 0 Q p →L[ℝ] PolygonW1p S d F p)
      (RY : PolygonLp (V := V) S p →L[ℝ] Lp W p μ)
      (LY : Lp W p μ →L[ℝ] PolygonLp (V := V) S p),
      IsCompactOperator (M.comp RX - RY.comp D) ∧ IsCompactOperator (D.comp LX - LY.comp M) ∧
      (∀ x, (fun z ↦ ((LX (RX x)).val z).1) =ᵐ[S.measure]
        P.physicalInterior.indicator (fun z ↦ ρ z • (x.val z).1)) ∧
      ∀ y, (LY (RY y) : ℂ → V) =ᵐ[S.measure]
        P.physicalInterior.indicator (fun z ↦ ρ z • y z) := by
  obtain ⟨RX,hRX⟩ := P.exists_readW1p (p := (p : ℝ≥0∞)) A hA hASupp hS F Q hTraceA
  obtain ⟨LX,hLX⟩ := P.exists_writeW1p (p := (p : ℝ≥0∞)) B hB hBSupp hS F Q hTraceB
  obtain ⟨RY,LY,hRY,hLY,hYComp⟩ := P.exists_targetReadWrite (p := (p : ℝ≥0∞)) hS
    (fun q ↦ bodyTargetReadFactor S J (P.chart q) (P.chartDilation q) (A q))
    (fun z ↦ bodyTargetWriteFactor S J z (P.chartDilation (P.inverse z)) (B (P.inverse z)))
    (P.targetReadFactor_contDiffOn hS hJ hJ₂ A hA).continuousOn
    (P.targetWriteFactor_contDiffOn hS hJ B hB).continuousOn
  have hRead := P.isCompactOperator_read_commutator F Q J₀ B₀ D M hp hS hτ hσ hJ hJ₂ hBc hD hM
    A hA hIntA η hη hηSupp hGuard RX RY hRX hRY
  have hWrite := P.isCompactOperator_write_commutator F Q J₀ B₀ D M hp hS hτ hσ hJ hJ₂ hBc hJ₀ hD hM
    B hB hIntB LX LY hLX hLY
  refine ⟨RX,LX,RY,LY,hRead,hWrite,?_,?_⟩
  · intro x
    filter_upwards [P.write_read_value_ae hS F Q A B RX LX hRX hLX x] with z hz
    by_cases hzW : z ∈ P.physicalInterior
    · simpa only [indicator_of_mem hzW,hProd z hzW] using hz
    · simpa only [indicator_of_notMem hzW] using hz
  · intro y
    filter_upwards [hYComp y] with z hz
    by_cases hzW : z ∈ P.physicalInterior
    · have hzS := DiscBoundaryExpansion.openDisc_subset_surface d hzW.2
      have hC := P.chart_inverse hzS
      have hDil := P.chartDilation_ne_zero (P.inverse_mapsTo_interior hzW).1
      rw [indicator_of_mem hzW,hC] at hz
      rw [indicator_of_mem hzW]
      exact hz.trans (bodyTargetFactors_comp_apply hS hzS (hJ₂ z hzS) hDil _ _ (hProd z hzW) (y z))
    · simpa only [indicator_of_notMem hzW] using hz

end JainFirst.NativeInterface.PolygonBodyLocalization
