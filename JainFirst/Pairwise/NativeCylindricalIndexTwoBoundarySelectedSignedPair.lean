module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardSelectedCollar
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPreglue
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryIndexCarrierTopology
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectionMiddleKernel
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryDirectionalPhysicalExterior
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryDirectionalFramedPayload
public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
import all JainFirst.Pairwise.NativeCylindricalSpliceMiddleDarbouxInverse
import all JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndWeights
import all JainFirst.Native.BlockF2WeightGauge

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! The selected original stationary symbols give the same physical pair
collars, without requesting extra middle or exterior inverses. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 CoefficientAssembly
open JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined
open JainFirst.Native.StripAnalysis JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices PhaseObservations
open JainFirst.NativePairedCompletedZero
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.Gluing JainFirst.Native.Slice.Block
open JainFirst.Pairwise.GraphTrace
open JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 180000

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => (CobordismFixedBoundaryAmbient (D → UnitSphere))
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))

local instance indexTwoBoundaryOriginalSignedFacesExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

local notation "Fibre" => ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
  (D → EuclideanSpace ℝ (Fin 2)))
local notation "Jet" => (Fibre × Fibre × Fibre)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "Symbol" => (Lp (Jet →L[ℝ] Fibre) ∞ ν)
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))
local notation "mid" => (stripTransportMidpoint)
local notation "side" b:max => (ite (b = true) chordFinish chordStart)

/-- The retained physical timed and core inverses at the complete original
chords, for signed weights in the original admissible interval. -/
def SelectedCylindricalSignedPhysicalEnds (δ : ℝ) : Prop :=
  ∀ c : HamiltonianChord A L₀ L₁,
    ∃ (p : N₀) (q : N₁), j₀ p = c.val chordStart ∧ j₁ q = c.val chordStart ∧
      let P := cobordismFixedBoundary_physicalEndpointPlanes (I₀ := I₀) (I₁ := I₁)
        (I := Iₘ D) j₀ j₁ p q
      ∃ N : Symbol,
        (∀ᵐ z ∂ν, ∀ v : Jet, N z v = v.2.1 +
          (cobordismFixedBoundary_physicalEndpointComplex A (c.val chordStart) z.2).toLinearMap.toContinuousLinearMap v.2.2) ∧
        ∀ a : ℝ, |a| ≤ δ →
          (stripJetOperator a P 4 N).IsInvertible ∧
          (stripConstantPrincipal
            (cobordismFixedBoundary_physicalEndpointComplex A (c.val chordStart) 0).toLinearMap.toContinuousLinearMap
            a P 4).IsInvertible

/-- Derive the two-sided middle inverse and both exterior directional
inverses from the same signed physical cap, then take the actual
selected closed collar. -/
theorem exists_selected_closedCollar_of_signedPhysicalEnds
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection)
    {K : Set (Xₘ D)} (hK : IsCompact K)
    (hWindow : ∀ {i o : HamiltonianChord A L₀ L₁} (z : Strip A i o), range z.map ⊆ K)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hηr : η ≤ r)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    (hLag₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ (j₀ : N₀ → Xₘ D))
    (hLag₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ (j₁ : N₁ → Xₘ D))
    (hTrans : ∀ (c : HamiltonianChord A L₀ L₁) (p : N₀) (q : N₁),
      j₀ p = c.val chordStart → j₁ q = c.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p).range (mfderiv I₁ (Iₘ D) j₁ q).range)
    (hSigned : SelectedCylindricalSignedPhysicalEnds D j₀ j₁ (A := A) (L₀ := L₀) (L₁ := L₁) δ)
    {input middle output : HamiltonianChord A L₀ L₁} (hEnds : input ≠ output)
    (u : Strip A middle output) (v : Strip A input middle)
    (huN : u.Nonstationary) (hvN : v.Nonstationary)
    (huOne : levelIndex D j₀ j₁ hRange₀ hRange₁ selection u = 1)
    (hvOne : levelIndex D j₀ j₁ hRange₀ hRange₁ selection v = 1) :
    ∃ (L : ℝ) (O : Set (Floer.StripModuli input output)) (e : Ioi L ≃ₜ O) (ho : IsOpen O),
      O ⊆ selectedCylindricalIndexQuotient D j₀ j₁ hRange₀ hRange₁ selection input output 2 ∧
      ∀ q : ℕ → Floer.StripModuli input output,
        (let κ := cylindricalOnePairFaceCollars e ho
         Tendsto (κ.inl ∘ q) atTop (𝓝 (κ.inr ()))) ↔ CylindricalNativeBrokenLimit q u v := by
  classical
  let : CompleteSpace Fibre := FiniteDimensional.completeSpace ℝ Fibre
  obtain ⟨χ,Pχ,hχ,hχ₀,hχL,hχR,_,_⟩ := exists_actual_cylindrical_boundary_pregluing D
    j₀ j₁ hRange₀ hRange₁ hZero hLag₀ hLag₁ hTrans input middle output u v
  let x := middle.val chordStart
  have eId : TangentSpace (Iₘ D) x ≃L[ℝ] Fibre := ContinuousLinearEquiv.refl ℝ Fibre
  obtain ⟨ψ,hx,L,_,hψ₀,_,hPlane⟩ := exists_normalized_partialChart χ hχ hχ₀ eId
  let B (d : Bool) : Submodule ℝ Fibre :=
    if d then Pχ.map L.toLinearMap else (JainFirst.boundaryPlane _).map L.toLinearMap
  have hB (d : Bool) :
      ψ.toOpenPartialHomeomorph.IsImage (if d then range j₁ else range j₀) (B d) := by
    cases d
    · simpa only [B,Bool.false_eq_true,ite_false,hRange₀] using hPlane _ _ hχL
    · simpa only [B,ite_eq_left,hRange₁] using hPlane _ _ hχR
  obtain ⟨x₀,x₁,hx₀,hx₁,N,hN,hInv⟩ := hSigned middle
  let P := cobordismFixedBoundary_physicalEndpointPlanes (I₀ := I₀) (I₁ := I₁)
    (I := Iₘ D) j₀ j₁ x₀ x₁
  let e : Fibre ≃L[ℝ] Fibre := partialChartFrame ψ x hx
  have hAt₀ : j₀ x₀ ∈ ψ.source := hx₀ ▸ hx
  have hAt₁ : j₁ x₁ ∈ ψ.source := hx₁ ▸ hx
  have hEq₀ : partialChartFrame ψ (j₀ x₀) hAt₀ = e := by
    apply ContinuousLinearEquiv.ext
    funext z
    change (partialChartFrame ψ (j₀ x₀) hAt₀).toContinuousLinearMap z = e.toContinuousLinearMap z
    exact (DFunLike.congr_fun (partialChartFrame_toContinuousLinearMap ψ _ hAt₀) z).trans
      ((congrArg (fun y : Xₘ D ↦ mfderiv (Iₘ D) 𝓘(ℝ,Fibre) ψ y z) hx₀).trans
        (DFunLike.congr_fun (partialChartFrame_toContinuousLinearMap ψ x hx) z).symm)
  have hEq₁ : partialChartFrame ψ (j₁ x₁) hAt₁ = e := by
    apply ContinuousLinearEquiv.ext
    funext z
    change (partialChartFrame ψ (j₁ x₁) hAt₁).toContinuousLinearMap z = e.toContinuousLinearMap z
    exact (DFunLike.congr_fun (partialChartFrame_toContinuousLinearMap ψ _ hAt₁) z).trans
      ((congrArg (fun y : Xₘ D ↦ mfderiv (Iₘ D) 𝓘(ℝ,Fibre) ψ y z) hx₁).trans
        (DFunLike.congr_fun (partialChartFrame_toContinuousLinearMap ψ x hx) z).symm)
  have hTrace (d : Bool) : B d = (P d 0).map e.toLinearMap := by
    cases d
    · have h := adaptedChart_frame_tangent hLag₀.isSmoothEmbedding hAt₀ (hB false)
      rw [hEq₀] at h
      exact h.symm
    · have h := adaptedChart_frame_tangent hLag₁.isSmoothEmbedding hAt₁ (hB true)
      rw [hEq₁] at h
      exact h.symm
  have hN' : ∀ᵐ z ∂ν, ∀ q : Jet, N z q = q.2.1 + familyEndWeightModel A x z.2 q.2.2 := by
    simpa only [familyEndWeightModel,LinearMap.coe_toContinuousLinearMap',x] using hN
  have hInvN := (hInv δ (by rw [abs_of_nonneg hReg.1.le])).1
  let N' := cobordismFixedBoundary_endWeightSymbolTransport e N
  let midSym : Symbol := stripSmoothWeightSpliceSymbol N' δ
  have hTransport : ∀ᵐ z ∂ν, ∀ q : Jet,
      N' z q = q.2.1 + cobordismFixedBoundary_endComplex A ψ (z.2,0) q.2.2 := by
    filter_upwards [hN,cobordismFixedBoundary_endWeightSymbolTransport_ae e N] with z hPhys hMap
    intro q
    have h := hMap (e.symm q.1,e.symm q.2.1,e.symm q.2.2)
    change N' z (e (e.symm q.1),e (e.symm q.2.1),e (e.symm q.2.2)) =
      e (N z (e.symm q.1,e.symm q.2.1,e.symm q.2.2)) at h
    simp only [e.apply_symm_apply] at h
    have hJ := darbouxEndComplex_apply_partialChartFrame A x ψ hx hψ₀ z.2 (e.symm q.2.2)
    change cobordismFixedBoundary_endComplex A ψ (z.2,0) (e (e.symm q.2.2)) =
      e (cobordismFixedBoundary_physicalEndpointComplex A x z.2 (e.symm q.2.2)) at hJ
    rw [e.apply_symm_apply] at hJ
    rw [h,hPhys,map_add,e.apply_symm_apply]
    change q.2.1 + e ((cobordismFixedBoundary_physicalEndpointComplex A x z.2).toLinearMap
      (e.symm q.2.2)) = _
    exact congrArg (fun y : Fibre ↦ q.2.1 + y) hJ.symm
  have hMiddle : ∀ᵐ z ∂ν, ∀ q : Jet, midSym z q = q.2.1 +
      cobordismFixedBoundary_endComplex A ψ (z.2,0) q.2.2-stripWeightLogDerivative δ z.1 • q.1 := by
    filter_upwards [stripSmoothWeightSpliceSymbol_ae N' δ,hTransport] with z hm hN q
    rw [hm,hN]
  have hMidInv : (stripJetOperator 0 (fun d _ ↦ B d) 4 midSym).IsInvertible :=
    cylindricalSpliceMiddle_isInvertible A x ψ hx hψ₀ (fun d ↦ P d 0) B hTrace δ N
      hN' hInvN midSym hMiddle
  have hDirectional {i o : HamiltonianChord A L₀ L₁} (w : Strip A i o)
      (C : CobordismFixedBoundarySpatialSectionData A (family D j₀ j₁ hRange₀ hRange₁ selection w).tube δ
        (cobordismFixedBoundaryTracePlanes j₀ j₁ w.map (family D j₀ j₁ hRange₀ hRange₁ selection w).frame.frame
          (lower_mem_range D j₀ hRange₀ w) (upper_mem_range D j₁ hRange₁ w)))
      (hC : Surjective C.linearization) (d : ℝ) (hd : |d| ≤ δ) :
      let Pw := cobordismFixedBoundaryTracePlanes j₀ j₁ w.map
        (family D j₀ j₁ hRange₀ hRange₁ selection w).frame.frame
        (lower_mem_range D j₀ hRange₀ w) (upper_mem_range D j₁ hRange₁ w)
      (stripJetOperator 0 Pw 4 (stripDirectionalSymbol C.centreSymbol d)).IsFredholm ∧
        ∃ Q : StripLp (E := Fibre) 4 →L[ℝ] StripW1p 0 Pw 4,
          (stripJetOperator 0 Pw 4 (stripDirectionalSymbol C.centreSymbol d)).comp Q =
            ContinuousLinearMap.id ℝ _ := by
    let W := family D j₀ j₁ hRange₀ hRange₁ selection w
    let c (b : Bool) : HamiltonianChord A L₀ L₁ := if b then i else o
    have hc (b : Bool) (t : ChordInterval) : w.map (side b,t) = (c b).val chordStart := by
      cases b
      · exact (w.atOutput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero o t)
      · exact (w.atInput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero i t)
    have hFace (b : Bool) (t : ChordInterval) : w.map (side b,t) = w.map (side b,mid) :=
      (hc b t).trans (hc b mid).symm
    choose p q hp hq S hS hSInv using fun b : Bool ↦ hSigned (c b)
    have hp' (b : Bool) : j₀ (p b) = w.map (side b,mid) :=
      (hp b).trans (hc b mid).symm
    have hq' (b : Bool) : j₁ (q b) = w.map (side b,mid) :=
      (hq b).trans (hc b mid).symm
    have hTr (b : Bool) : Disjoint (mfderiv I₀ (Iₘ D) j₀ (p b)).range
        (mfderiv I₁ (Iₘ D) j₁ (q b)).range :=
      (hTrans (c b) (p b) (q b) (hp b) (hq b)).disjoint
    have hModel (b : Bool) :=
      signedPhysicalEndWeights_in_same_frame (A := A) (j₀ := j₀) (j₁ := j₁)
        W.frame b (p b) (q b) (S b) d
        (by simpa only [hc b mid] using hS b)
        (fun a ha ↦ by simpa only [hc b mid] using hSInv b a (ha.trans hd))
    exact cylindrical_actualSection_directional_rightInverse
      (lower_mem_range D j₀ hRange₀ w) (upper_mem_range D j₁ hRange₁ w) C d hd
      (hω D).isNondegenerate W.profile.area hLag₀ hLag₁
      w.smooth W.profile.rate_pos hFace W.profile.readout W.profile.matrix
      p q hp' hq' hTr hModel hC
  obtain ⟨L',g,hNon,_,hInv,O,e',ho,he,_,hConv⟩ :=
    exists_selected_original_cylindrical_indexTwo_closedCollar D j₀ j₁ hRange₀ hRange₁ selection
      hEI hMass hK hWindow hFinite hC₀ hC₁ hZero hηr hReg hEnds hTrans
      u v huN hvN huOne hvOne hDirectional ψ hx hψ₀ B hB midSym hMiddle hMidInv
      (hω D).isNondegenerate hLag₀ hLag₁
      (hLag₀.isLagrangianMap.two_mul_finrank (hLag₀.isImmersion.mfderiv_injective (by simp) x₀))
      (hLag₁.isLagrangianMap.two_mul_finrank (hLag₁.isImmersion.mfderiv_injective (by simp) x₁))
  refine ⟨L',O,e',ho,?_,hConv⟩
  intro q hq
  let l := e'.symm ⟨q,hq⟩
  have heq : (e' l).val = q := congrArg Subtype.val (e'.apply_symm_apply ⟨q,hq⟩)
  exact ⟨g l,hNon l,(hInv l).1,(he l).symm.trans heq⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_closedCollar_of_signedPhysicalEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_closedCollar_of_signedPhysicalEnds
