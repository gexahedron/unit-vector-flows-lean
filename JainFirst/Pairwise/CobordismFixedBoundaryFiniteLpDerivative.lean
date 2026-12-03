module

public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteResidual
public import JainFirst.Pairwise.CobordismFixedBoundarySupportedVariation
public import JainFirst.Pairwise.CobordismFixedBoundarySupportedWindow
public import JainFirst.Native.SpatialRelativeSection
import all JainFirst.Floer.StripCore
import all JainFirst.NativeInterface.V2.Strips

/-!
# The genuine finite parameter derivative of the original weighted section

A finite set of actual compatible fields gives a single jointly smooth
finite-parameter equation at the original state centre. The whole
parameter derivative in `L⁴` has the literal action of the finite field
sum, with the original frame and original growing weight. No selected
paper support or generic regularity is asserted.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "dt" => ((0, 1) : Point)
local instance finiteLpFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

variable {n : ℕ}

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)
local notation "Field" => Cₛ^∞⟮ModelWithCorners.prod (𝓘(ℝ)) I; E →L[ℝ] E,
  fun q : ℝ × M ↦ verticalTangentBundle I M 𝓘(ℝ) ℝ q →L[ℝ]
    verticalTangentBundle I M 𝓘(ℝ) ℝ q⟯

local instance finiteLpFiniteMaps : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
local instance finiteLpFeaturesAddGroup : NormedAddCommGroup Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance finiteLpFeaturesSpace : NormedSpace ℝ Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance finiteLpJetsAddGroup : NormedAddCommGroup Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance finiteLpJetsSpace : NormedSpace ℝ Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance finiteLpFiniteFeaturesMap : FiniteDimensional ℝ (Point →L[ℝ] Features) := ContinuousLinearMap.finiteDimensional
local instance finiteLpProperJets : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance finiteLpProperModel : ProperSpace E := FiniteDimensional.proper ℝ E

/-- The actual fixed-boundary weighted section at the unmodified state
centre has a single jointly smooth finite parameter family and exactly
its measured finite field-sum derivative. The common support is supplied
and must be disjoint from both complete time-target chord graphs. -/
theorem exists_cobordismFixedBoundary_supportedFinite_weightedDerivative
    (hform : form.IsNondegenerate) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (Y : Fin n → Field) {K : Set (ℝ × M)} (hK : IsClosed K) (hYK : ∀ j, (Y j).tsupport ⊆ K)
    (hY : ∀ j (q : ℝ × M), (Y j q).toLinearMap ∈
      (hform.symplecticFormAt q.2).compatibleTangentSpace (A.complexStructure.almostComplexStructureAt q))
    (hEnd : ∀ (out : Bool) (t : ChordInterval),
      ((t : ℝ), (if out then output else input).val t) ∉ K) :
    ∃ B : (Fin n → ℝ) → StripData form, (∀ a, (B a).hamiltonian = A.hamiltonian) ∧
      JointStripComplexSmooth (fun a ↦ (B a).complexStructure) ∧
      (∀ a q, (a = 0 ∨ q ∉ K) →
        (B a).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q) ∧
      ∃ (P : (Fin n → ℝ) → StripLp (E := E) 4) (L : (Fin n → ℝ) →L[ℝ] StripLp (E := E) 4),
        P 0 = C.sectionMap 0 ∧ ContDiff ℝ ∞ P ∧ HasFDerivAt P L 0 ∧
        (∀ a, P a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
          (F.frame (stripParameter z.1, chordParameter z.2)).symm (stripResidual (B a) u.map z)) ∧
        ∀ a, L a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
          (F.frame (stripParameter z.1, chordParameter z.2)).symm
            (cobordismFixedBoundary_finiteDirection Y (z.2, stripMap u.map z) a
              (show E from mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z dt)) := by
  obtain ⟨R, _, hR⟩ := exists_cobordismFixedBoundary_supportedWindow_of_endFaces u hK hEnd
  let read (z : Point) : TangentSpace I (stripMap u.map z) →L[ℝ] E :=
    (F.frame (stripParameter z.1, chordParameter z.2)).symm.toContinuousLinearMap
  have hRead (z : Point) (v : TangentSpace I (stripMap u.map z)) :
      read z v = (F.frame (stripParameter z.1, chordParameter z.2)).symm v :=
    congrFun (ContinuousLinearEquiv.coe_coe (F.frame (stripParameter z.1, chordParameter z.2)).symm) v
  obtain ⟨B, hBH, hBs, hFix, hVel⟩ :=
    exists_cobordismFixedBoundary_supportedFiniteCompatibleVariation hform A Y hYK hY
  let G := C.supportedFinitePrincipal B
  let D := C.supportedFiniteZerothResidual B
  obtain ⟨hG, hD⟩ := C.supportedFiniteCoefficients_smooth B hBs
  let P (a : (Fin n → ℝ)) : StripLp (E := E) 4 :=
    C.S.spatialRelativeSection (Z := Jets) C.background C.U C.U_open 0 G D hG hD R (0, a)
  have hPSmooth : ContDiff ℝ ∞ P := by
    apply contDiffOn_univ.mp
    have hS := C.S.spatialRelativeSection_contDiffOn (Z := Jets) C.background C.U C.U_open
      0 G D hG hD R C.background_mem
    exact hS.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun a _ ↦ ⟨C.S.zero_mem_region, mem_univ a⟩)
  have hZeroB (a : (Fin n → ℝ)) (t : ℝ) (x : M) : (B a).hamiltonian (t, x) = 0 := by
    rw [hBH a]
    exact hZero t x
  have hRef (z : Point) (hz : z ∈ closedStrip) : D (0, C.background z, 0) = 0 := by
    change C.supportedFiniteZerothResidual B (0, C.background z, 0) = 0
    rw [C.supportedFiniteZerothResidual_reference B (fun q ↦ hFix 0 q (Or.inl rfl)), C.zerothResidual_eq]
    exact C.baseResidual_zero z hz
  have hPhys (a : (Fin n → ℝ)) {z : Point} (hz : z ∈ openStrip) :
      D (a, C.background z, 0) = read z (stripResidual (B a) u.map z) :=
    CobordismFixedBoundarySpatialSectionData.supportedFiniteZerothResidual_eq_physical u C B a (hZeroB a) hz
  have hFrozen (z : Point) (hz : z ∈ openStrip) (ht : R ≤ |z.1|) (a : (Fin n → ℝ)) :
      D (a, C.background z, 0) = D (0, C.background z, 0) := by
    rw [hPhys a hz, hPhys 0 hz]
    have hq := hR z (Ioo_subset_Icc_self hz) ht
    have he := (hFix a (z.2, stripMap u.map z) (Or.inr hq)).trans
      (hFix 0 (z.2, stripMap u.map z) (Or.inl rfl)).symm
    have ht' : stripTimeDerivative (B a) u.map z = stripTimeDerivative (B 0) u.map z := by
      simp only [stripTimeDerivative, hBH]
    unfold stripResidual
    rw [he, ht']
  obtain ⟨L, hL, hLval⟩ := C.S.spatialRelativeSection_parameter_at_center_uncut (Z := Jets)
    C.background C.U C.U_open 0 G D hG hD R C.background_mem hFrozen
  refine ⟨B, hBH, hBs, hFix, P, L, ?_, hPSmooth, hL, ?_, ?_⟩
  · have h := C.S.spatialRelativeSection_reference (Z := Jets) C.background C.U C.U_open 0 G D hG hD R
      C.background_mem 0 C.S.zero_mem_region
    change P 0 = _ at h
    rw [h, SpatialStripTube.spatialSection_zero, CobordismFixedBoundarySpatialSectionData.sectionMap,
      SpatialStripTube.spatialSection_zero]
  · intro a
    have hjet : (((0 : StripW1p δ planes 4)).val : Point → E × E × E) =ᵐ[ν] stripJet δ (fun _ ↦ (0 : E)) := by
      exact (Lp.coeFn_zero (E × E × E) 4 ν).trans
        (Eventually.of_forall fun z ↦ by simp [stripJet]; rfl)
    have ha := C.S.spatialRelativeSection_smoothCore (Z := Jets) C.background C.U C.U_open 0 G D hG hD R
      C.background_mem hRef (fun _ ↦ (0 : E)) 0 C.S.zero_mem_region a contDiffOn_const hjet
      (fun z hz ht ↦ hFrozen z hz ht a)
    filter_upwards [ha, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hzO
    change P a z = _ at hz
    simp only [fderivWithin_const_apply, zero_apply, map_zero, zero_add, hPhys a hzO] at hz
    exact hz.trans (congrArg (fun v : E ↦ Real.exp (δ * |z.1|) • v) (hRead z _))
  · intro a
    filter_upwards [hLval a, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hzO
    let q : ℝ × M := (z.2, stripMap u.map z)
    let v : E := mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z dt
    let s : E := mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z (1, 0)
    let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E v
    let readE : E →L[ℝ] E := read z
    let L₀ := readE.comp (ev.comp (cobordismFixedBoundary_finiteDirection Y q))
    have hp : HasFDerivAt (fun b : (Fin n → ℝ) ↦ D (b, C.background z, 0)) L₀ 0 := by
      refine (readE.hasFDerivAt.comp 0 ((ev.hasFDerivAt.comp 0 (hVel q)).const_add s)).congr_of_eventuallyEq
        (Eventually.of_forall fun b ↦ ?_)
      have ht : stripTimeDerivative (B b) u.map z = v := by
        rw [stripTimeDerivative, show (fun x ↦ (B b).hamiltonian (z.2, x)) = fun _ ↦ 0 from
          funext (hZeroB b z.2), SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero]
      refine (hPhys b hzO).trans ?_
      unfold stripResidual
      exact congrArg (fun d : TangentSpace I q.2 ↦ read z
        ((show TangentSpace I q.2 from s) + (B b).complexStructure.tangentEndomorphism q d)) ht
    rw [hz, hp.fderiv]
    exact congrArg (fun w : E ↦ Real.exp (δ * |z.1|) • w) (hRead z _)

end JainFirst.Pairwise
