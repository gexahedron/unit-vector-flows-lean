module

public import JainFirst.NativeInterface.PolygonBodyCompactCommutator
public import JainFirst.NativeInterface.PolygonBodyGuardedValues
public import JainFirst.NativeInterface.PolygonBodyRowRegularity
import all JainFirst.NativeInterface.PolygonBoundaryBodyJets
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.NativeInterface.Sobolev
import all JainFirst.NativeInterface.V2.Strips

/-! Compact errors for the actual labelled one-side strip comparison. -/

public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal

namespace JainFirst.NativeInterface.PolygonBodyLocalization.BoundaryPatch

open Floer V2
open JainFirst.Native.StripAnalysis (stripCRJetCoefficient)
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "End" V:max => (V →L[ℝ] V)
local notation "Jet" V:max => (V × V × V)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {n : ℕ} {d : Domain n} {i : Fin (n+1)} {S : SobolevData} (P : BoundaryPatch d i)
  {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
  (F : Fin (n+1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
  {τ σ : ℂ → ℂ} {J Bc : ℂ → End V} (J₀ B₀ : End W)
  (D : PolygonW1p S d F p →L[ℝ] PolygonLp (V := V) S p)
  (M : StripW1p 0 Q p →L[ℝ] Lp W p μ)

local notation "Nrow" => (fun z ↦ nativeBodyJetRow
  (polygonPartnerCoordinates S d d τ σ z) (J z) (Bc z))
local notation "Mrow" => stripCRJetCoefficient J₀ B₀

variable [FiniteDimensional ℝ V]

/-- The exact one-side read intertwines the original native operator
with the strip model up to compact value error. -/
theorem isCompactOperator_read_commutator (hp : 2 < p) (hS : S.Valid d)
    (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    (hJ : ContDiffOn ℝ ∞ J d.surface) (hJ₂ : ∀ z ∈ d.surface, J z * J z = -1)
    (hBc : ContDiffOn ℝ ∞ Bc d.surface)
    (hD : ∀ x, (D x : ℂ → V) =ᵐ[S.measure] fun z ↦ Nrow z (x.val z))
    (hM : ∀ y, (M y : Point → W) =ᵐ[μ] fun q ↦ Mrow (y.val q))
    (A : Point → V →L[ℝ] W) (hA : ContDiffOn ℝ ∞ A closedStrip)
    (hInt : ∀ q ∈ P.modelSurface, ∀ v, J₀ (A q v) = A q (J (P.chart q) v))
    (η : Point → ℝ) (hη : ContDiff ℝ ∞ η) (hSuppη : tsupport η ⊆ P.modelWindow)
    (hηA : ∀ q ∈ P.modelInterior, q ∈ tsupport A → η q = 1)
    (R : PolygonW1p S d F p →L[ℝ] StripW1p 0 Q p)
    (T : PolygonLp (V := V) S p →L[ℝ] Lp W p μ)
    (hR : ∀ x, ((R x).val : Point → Jet W) =ᵐ[μ] P.modelInterior.indicator
      (fun q ↦ P.readJetCoefficient (S := S) A q (x.val (P.chart q))))
    (hT : ∀ v, (T v : Point → W) =ᵐ[μ] P.modelInterior.indicator
      (fun q ↦ bodyTargetReadFactor S J (P.chart q) (P.chartDilation q) (A q) (v (P.chart q)))) :
    IsCompactOperator (M.comp R - T.comp D) := by
  let C := fun q ↦ bodyReadValueError S J (P.chart q) (P.chartDilation q) (A q)
    (fderivWithin ℝ A closedStrip q (1,0)) (fderivWithin ℝ A closedStrip q (0,1)) J₀ B₀ (Bc (P.chart q))
  have hA' := (hA.fderivWithin (m := ∞) uniqueDiffOn_closedStrip (by simp)).mono
    (inter_subset_right : P.modelCompact ⊆ closedStrip)
  have hC : ContinuousOn C P.modelCompact := (contDiffOn_bodyReadValueError hS hJ hJ₂ hBc
    (P.chart_and_derivative_contDiffOn).1 P.chart_mapsTo_compactSurface P.chartDilation_contDiffOn
    (hA.mono inter_subset_right) (hA'.clm_apply contDiffOn_const) (hA'.clm_apply contDiffOn_const) J₀ B₀).continuousOn
  have hGuard (q : Point) (hq : q ∈ P.modelInterior) (hCq : C q ≠ 0) : η q = 1 := by
    apply hηA q hq
    by_contra hn
    have h0 := image_eq_zero_of_notMem_tsupport hn
    have hd := fderiv_of_notMem_tsupport ℝ hn
    exact hCq (by simpa only [C,h0,fderivWithin_of_mem_nhds (stripClosed_mem_nhds hq.2),hd,zero_apply]
      using bodyReadValueError_zero S J (P.chart q) (P.chartDilation q) J₀ B₀ (Bc (P.chart q)))
  obtain ⟨L,hL,hVal⟩ := P.exists_compactReadValue hp hS F η hη hSuppη C hC hGuard
  obtain ⟨c,_,hBound⟩ := P.exists_readMeasureBound hS
  have hQ : QuasiMeasurePreserving P.chart ((μ).restrict P.modelInterior) S.measure :=
    ⟨P.chart_measurable.aemeasurable,Measure.absolutelyContinuous_of_le_smul hBound⟩
  refine isCompactOperator_localizedJetCommutator P.isOpen_modelInterior.measurableSet P.chart hQ
    D M R T (fun x z ↦ x.val z) (fun y q ↦ y.val q) Nrow (fun _ ↦ Mrow)
    (P.readJetCoefficient (S := S) A)
    (fun q ↦ bodyTargetReadFactor S J (P.chart q) (P.chartDilation q) (A q))
    hD hM hR hT C ?_ L hL hVal
  intro q hq v
  have hq' := P.modelInterior_subset_surface hq
  have h := P.readJetCoefficient_row hS hτ hσ hq' (hJ₂ _ (P.chart_mapsTo_surface hq')) A J₀ B₀
    (Bc (P.chart q)) (hInt q hq') v
  change _ - _ = C q v.1
  rw [h]
  exact add_sub_cancel_left _ _

variable [FiniteDimensional ℝ W]

/-- The reverse actual one-side map has the compact lower-order
commutator on the original polygon target measure. -/
theorem isCompactOperator_write_commutator (hp : 2 < p) (hS : S.Valid d)
    (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    (hJ : ContDiffOn ℝ ∞ J d.surface) (hJ₂ : ∀ z ∈ d.surface, J z * J z = -1)
    (hBc : ContDiffOn ℝ ∞ Bc d.surface) (hJ₀ : J₀ * J₀ = -1)
    (hD : ∀ x, (D x : ℂ → V) =ᵐ[S.measure] fun z ↦ Nrow z (x.val z))
    (hM : ∀ y, (M y : Point → W) =ᵐ[μ] fun q ↦ Mrow (y.val q))
    (B : Point → W →L[ℝ] V) (hB : ContDiffOn ℝ ∞ B closedStrip)
    (hInt : ∀ q ∈ P.modelSurface, ∀ v, J (P.chart q) (B q v) = B q (J₀ v))
    (L : StripW1p 0 Q p →L[ℝ] PolygonW1p S d F p)
    (T : Lp W p μ →L[ℝ] PolygonLp (V := V) S p)
    (hL : ∀ x, ((L x).val : ℂ → Jet V) =ᵐ[S.measure] P.physicalInterior.indicator
      (fun z ↦ P.writeJetCoefficient (S := S) B z (x.val (P.inverse z))))
    (hT : ∀ v, (T v : ℂ → V) =ᵐ[S.measure] P.physicalInterior.indicator
      (fun z ↦ bodyTargetWriteFactor S J z (P.chartDilation (P.inverse z)) (B (P.inverse z)) (v (P.inverse z)))) :
    IsCompactOperator (D.comp L - T.comp M) := by
  let Wjet := P.writeJetCoefficient (S := S) B
  let Y := fun z ↦ bodyTargetWriteFactor S J z (P.chartDilation (P.inverse z)) (B (P.inverse z))
  let C := fun z ↦ ((Nrow z).comp (Wjet z) - (Y z).comp Mrow).comp bodyJetValueInclusion
  have hY : ContinuousOn Y P.physicalCompact := (P.targetWriteFactor_contDiffOn hS hJ B hB).continuousOn
  have hN := (contDiffOn_nativeBodyJetRow_center hS hτ hσ hJ hBc).continuousOn.mono
    P.physicalCompact_subset_surface
  have hC : ContinuousOn C P.physicalCompact :=
    ((hN.clm_comp (P.writeJetCoefficient_contDiffOn hS B hB).continuousOn).sub
      (hY.clm_comp continuousOn_const)).clm_comp continuousOn_const
  obtain ⟨R,hR,hVal⟩ := P.exists_compactWriteValue hp hS Q C hC
  obtain ⟨c,_,hBound⟩ := P.exists_writeMeasureBound hS
  have hQ : QuasiMeasurePreserving P.inverse (S.measure.restrict P.physicalInterior) μ :=
    ⟨P.inverse_measurable.aemeasurable,Measure.absolutelyContinuous_of_le_smul hBound⟩
  refine isCompactOperator_localizedJetCommutator P.isOpen_physicalInterior.measurableSet P.inverse hQ
    M D L T (fun x q ↦ x.val q) (fun y z ↦ y.val z) (fun _ ↦ Mrow) Nrow Wjet Y
    hM hD hL hT C ?_ R hR hVal
  intro z hz v
  have hq := P.modelInterior_subset_surface (P.inverse_mapsTo_interior hz)
  have he := P.chart_inverse (DiscBoundaryExpansion.openDisc_subset_surface d hz.2)
  have h := P.writeJetCoefficient_row_difference hS hτ hσ hq
    (hJ₂ _ (P.chart_mapsTo_surface hq)) B hJ₀ B₀ (Bc z) (hInt _ hq) v
  simpa only [C,Y,Wjet,he,ContinuousLinearMap.comp_apply,sub_apply] using h

end JainFirst.NativeInterface.PolygonBodyLocalization.BoundaryPatch
