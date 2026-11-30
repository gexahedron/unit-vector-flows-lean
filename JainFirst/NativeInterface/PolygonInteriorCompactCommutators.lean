module

public import JainFirst.NativeInterface.PolygonBodyCompactCommutator
public import JainFirst.NativeInterface.PolygonBodyGuardedValues
public import JainFirst.NativeInterface.PolygonBodyRowRegularity
import all JainFirst.NativeInterface.Sobolev
import all JainFirst.NativeInterface.V2.Strips

/-! Both compact parametrix errors on a genuine translated interior
body window of the original polygon. -/

public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal

namespace JainFirst.NativeInterface.PolygonBodyLocalization.InteriorPatch

open Floer V2
open JainFirst.Native.StripAnalysis (stripCRJetCoefficient)
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "End" V:max => (V →L[ℝ] V)
local notation "Jet" V:max => (V × V × V)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {n : ℕ} {d : Domain n} {S : SobolevData} (P : InteriorPatch)
  {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- The same interior read in indicator form for the exact row proof. -/
theorem readW1p_jetCoefficient_ae
    (F : Fin (n+1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (A : Point → V →L[ℝ] W) (R : PolygonW1p S d F p →L[ℝ] StripW1p 0 Q p)
    (hR : ∀ x, ((R x).val : Point → Jet W) =ᵐ[μ] fun q ↦ stripFibreJetField A q
      (P.model.indicator (fun r ↦ modelAxes
        (polygonEuclideanJetCoefficient S (P.chart r) (x.val (P.chart r)))) q))
    (x : PolygonW1p S d F p) :
    ((R x).val : Point → Jet W) =ᵐ[μ] P.model.indicator
      (fun q ↦ P.readJetCoefficient (S := S) A q (x.val (P.chart q))) := by
  refine (hR x).trans ?_
  apply Eventually.of_forall
  intro q
  by_cases hq : q ∈ P.model
  · simp only [indicator_of_mem hq,readJetCoefficient,ContinuousLinearMap.comp_apply]
  · simp only [indicator_of_notMem hq,map_zero]

variable (F : Fin (n+1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
  {τ σ : ℂ → ℂ} {J Bc : ℂ → End V} (J₀ B₀ : End W)
  (D : PolygonW1p S d F p →L[ℝ] PolygonLp (V := V) S p)
  (M : StripW1p 0 Q p →L[ℝ] Lp W p μ)

local notation "Nrow" => (fun z ↦ nativeBodyJetRow
  (polygonPartnerCoordinates S d d τ σ z) (J z) (Bc z))
local notation "Mrow" => stripCRJetCoefficient J₀ B₀

variable [FiniteDimensional ℝ V]

/-- Reading from the original polygon and then applying the model has
compact error against reading its actual native equation. -/
theorem isCompactOperator_read_commutator (hp : 2 < p) (hS : S.Valid d)
    (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    (hJ : ContDiffOn ℝ ∞ J d.surface) (hJ₂ : ∀ z ∈ d.surface, J z * J z = -1)
    (hBc : ContDiffOn ℝ ∞ Bc d.surface)
    (hD : ∀ x, (D x : ℂ → V) =ᵐ[S.measure] fun z ↦ Nrow z (x.val z))
    (hM : ∀ y, (M y : Point → W) =ᵐ[μ] fun q ↦ Mrow (y.val q))
    (A : Point → V →L[ℝ] W) (hA : ContDiff ℝ ∞ A)
    (hInt : ∀ q ∈ P.model, ∀ v, J₀ (A q v) = A q (J (P.chart q) v))
    (η : Point → ℝ) (hη : ContDiff ℝ ∞ η) (hSuppη : tsupport η ⊆ P.model)
    (hηA : ∀ q ∈ P.model, q ∈ tsupport A → η q = 1)
    (R : PolygonW1p S d F p →L[ℝ] StripW1p 0 Q p)
    (T : PolygonLp (V := V) S p →L[ℝ] Lp W p μ)
    (hR : ∀ x, ((R x).val : Point → Jet W) =ᵐ[μ] P.model.indicator
      (fun q ↦ P.readJetCoefficient (S := S) A q (x.val (P.chart q))))
    (hT : ∀ v, (T v : Point → W) =ᵐ[μ] P.model.indicator
      (fun q ↦ bodyTargetReadFactor S J (P.chart q) 1 (A q) (v (P.chart q)))) :
    IsCompactOperator (M.comp R - T.comp D) := by
  let K := P.chart.symm '' P.physicalClosure
  let C := fun q ↦ bodyReadValueError S J (P.chart q) 1 (A q)
    (fderiv ℝ A q (1,0)) (fderiv ℝ A q (0,1)) J₀ B₀ (Bc (P.chart q))
  have hG : MapsTo P.chart K d.surface := by
    rintro _ ⟨z,hz,rfl⟩
    rw [P.chart.apply_symm_apply]
    exact P.physicalClosure_subset_surface d hz
  have hA' : ContDiffOn ℝ ∞ (fderiv ℝ A) K :=
    ((hA.contDiffOn : ContDiffOn ℝ ∞ A univ).fderiv_of_isOpen isOpen_univ (by simp)).mono (subset_univ K)
  have hC : ContinuousOn C K := (contDiffOn_bodyReadValueError hS hJ hJ₂ hBc
    P.chart_contDiff.contDiffOn hG contDiffOn_const hA.contDiffOn
    (hA'.clm_apply contDiffOn_const) (hA'.clm_apply contDiffOn_const) J₀ B₀).continuousOn
  have hGuard (q : Point) (hq : q ∈ P.model) (hCq : C q ≠ 0) : η q = 1 := by
    apply hηA q hq
    by_contra hq
    have h0 := image_eq_zero_of_notMem_tsupport hq
    have hd := fderiv_of_notMem_tsupport ℝ hq
    exact hCq (by simpa only [C,h0,hd,zero_apply] using bodyReadValueError_zero S J (P.chart q) 1 J₀ B₀ (Bc (P.chart q)))
  obtain ⟨L,hL,hVal⟩ := P.exists_compactReadValue hp hS F η hη hSuppη C hC hGuard
  obtain ⟨c,_,hBound⟩ := exists_polygonCompact_measureLower hS P.isCompact_physicalClosure
    (P.physicalClosure_subset_surface d) P.physical_subset_closure P.physical_subset_openDisc
  have hQ : QuasiMeasurePreserving P.chart ((μ).restrict P.model) S.measure := by
    refine ⟨P.chart.continuous.measurable.aemeasurable,?_⟩
    rw [P.chart_measurePreserving_model.map_eq]
    exact Measure.absolutelyContinuous_of_le_smul hBound
  refine isCompactOperator_localizedJetCommutator P.isOpen_model.measurableSet P.chart hQ
    D M R T (fun x z ↦ x.val z) (fun y q ↦ y.val q) Nrow (fun _ ↦ Mrow)
    (P.readJetCoefficient (S := S) A) (fun q ↦ bodyTargetReadFactor S J (P.chart q) 1 (A q))
    hD hM hR hT C ?_ L hL hVal
  intro q hq v
  have hz : P.chart q ∈ d.surface := P.physicalClosure_subset_surface d (P.physical_subset_closure hq)
  have h := P.readJetCoefficient_row hS hτ hσ hq (hJ₂ _ hz) A J₀ B₀ (Bc (P.chart q)) (hInt q hq) v
  change _ - _ = C q v.1
  rw [h]
  exact add_sub_cancel_left _ _

variable [FiniteDimensional ℝ W]

/-- Inserting the weight-zero model gives a compact error against
inserting its actual equation coefficient. -/
theorem isCompactOperator_write_commutator (hp : 2 < p) (hS : S.Valid d)
    (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    (hJ : ContDiffOn ℝ ∞ J d.surface) (hJ₂ : ∀ z ∈ d.surface, J z * J z = -1)
    (hBc : ContDiffOn ℝ ∞ Bc d.surface) (hJ₀ : J₀ * J₀ = -1)
    (hD : ∀ x, (D x : ℂ → V) =ᵐ[S.measure] fun z ↦ Nrow z (x.val z))
    (hM : ∀ y, (M y : Point → W) =ᵐ[μ] fun q ↦ Mrow (y.val q))
    (B : Point → W →L[ℝ] V) (hB : ContDiff ℝ ∞ B)
    (hInt : ∀ z ∈ P.physical, ∀ v, J z (B (P.chart.symm z) v) = B (P.chart.symm z) (J₀ v))
    (L : StripW1p 0 Q p →L[ℝ] PolygonW1p S d F p)
    (T : Lp W p μ →L[ℝ] PolygonLp (V := V) S p)
    (hL : ∀ x, ((L x).val : ℂ → Jet V) =ᵐ[S.measure] (P.physical : Set ℂ).indicator
      (fun z ↦ weightedFromModel S z
        (stripFibreJetField B (P.chart.symm z) (x.val (P.chart.symm z)))))
    (hT : ∀ v, (T v : ℂ → V) =ᵐ[S.measure] (P.physical : Set ℂ).indicator
      (fun z ↦ bodyTargetWriteFactor S J z 1 (B (P.chart.symm z)) (v (P.chart.symm z)))) :
    IsCompactOperator (D.comp L - T.comp M) := by
  let Wjet := fun z ↦ (weightedFromModel (V := V) S z).comp (stripFibreJetField B (P.chart.symm z))
  let Y := fun z ↦ bodyTargetWriteFactor S J z 1 (B (P.chart.symm z))
  let C := fun z ↦ ((Nrow z).comp (Wjet z) - (Y z).comp Mrow).comp bodyJetValueInclusion
  have hY : ContinuousOn Y P.physicalClosure := (P.targetWriteFactor_contDiffOn hS hJ B hB).continuousOn
  have hN := (contDiffOn_nativeBodyJetRow_center hS hτ hσ hJ hBc).continuousOn.mono
    (P.physicalClosure_subset_surface d)
  have hC : ContinuousOn C P.physicalClosure :=
    ((hN.clm_comp (P.writeJetCoefficient_continuousOn hS B hB)).sub
      (hY.clm_comp continuousOn_const)).clm_comp continuousOn_const
  obtain ⟨R,hR,hVal⟩ := P.exists_compactWriteValue hp hS Q C hC
  obtain ⟨c,_,hBound⟩ := P.exists_writeMeasureBound hS
  have hQ : QuasiMeasurePreserving P.chart.symm (S.measure.restrict (P.physical : Set ℂ)) μ :=
    ⟨P.chart.symm.continuous.measurable.aemeasurable,Measure.absolutelyContinuous_of_le_smul hBound⟩
  refine isCompactOperator_localizedJetCommutator P.physical.isOpen.measurableSet P.chart.symm hQ
    M D L T (fun x q ↦ x.val q) (fun y z ↦ y.val z) (fun _ ↦ Mrow) Nrow Wjet Y
    hM hD hL hT C ?_ R hR hVal
  intro z hz v
  have hzS := P.physicalClosure_subset_surface d (P.physical_subset_closure hz)
  exact P.writeJetCoefficient_row_difference hS hτ hσ hz (hJ₂ _ hzS) B hJ₀ B₀ (Bc z) (hInt z hz) v

end JainFirst.NativeInterface.PolygonBodyLocalization.InteriorPatch
