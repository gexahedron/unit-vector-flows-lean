module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryDirectionalParametrix
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryDirectionalStationary
public import JainFirst.Pairwise.CobordismFixedBoundaryMeasuredWeightFredholm
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndSplice
public import JainFirst.Native.StripAnalysis.StripDirectionalParametrix
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndFrame
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndReference
import all JainFirst.Pairwise.CobordismFixedBoundaryMeasuredWeightFredholm
import all JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.StripAnalysis.VariablePrincipalFredholm
import all JainFirst.Native.BlockF2TwoTailCover
import all JainFirst.Native.BlockF2WeightGauge
import all JainFirst.Native.BlockF2FibreTransport

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-!
The actual timed stationary limiting operators give both directional end
models at the original absolute weight. Scalar shifting preserves every
actual fibre commutator and all moving boundary planes.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis Native.Slice.Block

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "Point" => (ℝ × ℝ)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Jet" V:max => (V × V × V)
local notation "Symbol" V:max => (Jet V →L[ℝ] V)
local notation "PlaneField" V:max => (Bool → ℝ → Submodule ℝ V)
local instance directionalPhysicalExteriorFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section PhysicalExterior

local notation "Square" => (ChordInterval × ChordInterval)
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => (stripTransportMidpoint)
local notation "tail" b:max => (ite (b = true) (atTop : Filter ℝ) atBot)

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix} {δ : ℝ}


local notation "ExteriorJet" => (E × E × E)
local notation "Symbol" => (ExteriorJet →L[ℝ] E)

/-- The selected original completed exterior section has a bounded
directional inverse on its literal moving trace domain. The full timed
end limits and core references come at the signed selected shift. The
positive original native weight appears only in the actual section and
its already retained onto proof; neither is reselected. -/
theorem cylindrical_actualSection_directional_rightInverse
    (h₀ : ∀ s, u (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u (s,chordFinish) ∈ range j₁)
    (C : CobordismFixedBoundarySpatialSectionData A T δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁))
    (a : ℝ) (ha : |a| ≤ δ)
    (hσ : form.IsNondegenerate)
    (hCommon : ∀ q v w, form.eval₂ (u q) (F.frame q v) (F.frame q w) = form.eval₂ (u (mid,mid)) v w)
    (hL₀ : hσ.IsLagrangianEmbedding I₀ j₀) (hL₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) Floer.closedStrip) {r : ℝ} (hr : 0 < r)
    (hFace : ∀ b t, u (side b,t) = u (side b,mid))
    (hRead : ∀ b, CobordismFixedBoundaryEndReadoutJets I (stripMap u) (u (side b,mid)) (!b) r)
    (hF : ∀ b, CobordismFixedBoundaryMatrixProfile F.matrix b (fun s ↦ Real.exp (-r * |s|)))
    (p : Bool → N₀) (q : Bool → N₁)
    (hp : ∀ b, j₀ (p b) = u (side b,mid)) (hq : ∀ b, j₁ (q b) = u (side b,mid))
    (hTrans : ∀ b, Disjoint (mfderiv I₀ I j₀ (p b)).range (mfderiv I₁ I j₁ (q b)).range)
    (hModel : ∀ d : Bool,
      let Q := cobordismFixedBoundary_framedEndpointPlanes (I₀ := I₀) (I₁ := I₁) F d j₀ j₁ (p d) (q d)
      let J (t : ℝ) := (cobordismFixedBoundary_timeEndComplex A F d t).toLinearMap.toContinuousLinearMap
      ∃ B : Lp Symbol ∞ ν, (∀ᵐ z ∂ν, ∀ v : ExteriorJet, B z v = v.2.1 + J z.2 v.2.2) ∧
        (stripJetOperator |a| Q 4 B).IsInvertible ∧
        (stripJetOperator (-|a|) Q 4 B).IsInvertible ∧
        (stripConstantPrincipal (J 0) |a| Q 4).IsInvertible ∧
        (stripConstantPrincipal (J 0) (-|a|) Q 4).IsInvertible)
    (hOnto : Surjective C.linearization) :
    let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁
    (stripJetOperator 0 P 4 (stripDirectionalSymbol C.centreSymbol a)).IsFredholm ∧
    ∃ Q : StripLp (E := E) 4 →L[ℝ] StripW1p 0 P 4,
      (stripJetOperator 0 P 4 (stripDirectionalSymbol C.centreSymbol a)).comp Q =
        ContinuousLinearMap.id ℝ _ := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁
  let Q₀ (b : Bool) := (mfderiv I₀ I j₀ (p b)).range.map (F.frame (side b,mid)).symm.toLinearEquiv.toLinearMap
  let Q₁ (b : Bool) := (mfderiv I₁ I j₁ (q b)).range.map (F.frame (side b,mid)).symm.toLinearEquiv.toLinearMap
  let Q (d b : Bool) (_ : ℝ) := if b = true then Q₁ d else Q₀ d
  have hQF (d : Bool) :
      cobordismFixedBoundary_framedEndpointPlanes (I₀ := I₀) (I₁ := I₁) F d j₀ j₁ (p d) (q d) = Q d := by
    funext b s
    cases b <;> rfl
  let J := cobordismFixedBoundary_physicalComplex A F
  let Jp := stripAlmostComplexPrincipal J
  let J₀ (b : Bool) (z : Point) := C.principal (cobordismFixedBoundary_limitBackground i u F b z.2, 0)
  let S (z : Point) := fderiv ℝ (fun x : E ↦ C.zerothResidual (C.background z, x)) 0
  let actualForm := hσ.symplecticFormAt (u (mid,mid))
  obtain ⟨hComp, hJ, hExact⟩ := cobordismFixedBoundary_actualCommonPrincipal C hσ hCommon hu
  have hJpExact (z : Point) (hz : z ∈ Floer.closedStrip) : C.principal (C.background z, 0) = Jp z := hExact z hz
  have hLag (b : Bool) (s : ℝ) : actualForm.IsLagrangian (P b s) := by
    cases b
    · exact cobordismFixedBoundary_commonTracePlane_isLagrangian hσ F hCommon j₀ hL₀
        (stripParameter s,chordStart) (h₀ (stripParameter s)).choose (h₀ (stripParameter s)).choose_spec
    · exact cobordismFixedBoundary_commonTracePlane_isLagrangian hσ F hCommon j₁ hL₁
        (stripParameter s,chordFinish) (h₁ (stripParameter s)).choose (h₁ (stripParameter s)).choose_spec
  obtain ⟨ProjZero, Λ₀, hProjZero, hP₀, hQ₀, hRate₀⟩ :=
    exists_cobordismFixedBoundary_traceProjection_exp_limit i j₀ u F chordStart h₀ hu hr hFace hRead hF
  obtain ⟨ProjOne, Λ₁, hProjOne, hP₁, hQ₁, hRate₁⟩ :=
    exists_cobordismFixedBoundary_traceProjection_exp_limit i j₁ u F chordFinish h₁ hu hr hFace hRead hF
  let Proj (b : Bool) : ℝ → (E →L[ℝ] E) := if b then ProjOne else ProjZero
  let Λ (d b : Bool) : (E →L[ℝ] E) := if b then Λ₁ d else Λ₀ d
  have hProj (b : Bool) : ContDiff ℝ ∞ (Proj b) := by cases b <;> first | exact hProjZero | exact hProjOne
  have hP (b : Bool) (s : ℝ) : (Proj b s).range = P b s ∧ ∀ v ∈ P b s, Proj b s v = v := by
    cases b
    · exact hP₀ s _ (h₀ (stripParameter s)).choose_spec
    · exact hP₁ s _ (h₁ (stripParameter s)).choose_spec
  have hQ (d b : Bool) (s : ℝ) : (Λ d b).range = Q d b s ∧ ∀ v ∈ Q d b s, Λ d b v = v := by
    cases b
    · have hp' := (hp d).trans (hFace d chordStart).symm
      simpa only [Λ, Q, Bool.false_eq_true, ite_false, Q₀, fixedBoundary_measuredWeight_map_inverse_eq_comap,
        cobordismFixedBoundary_endFrame_eq d (hFace d) (hF d).1 chordStart] using hQ₀ d (p d) hp'
    · have hq' := (hq d).trans (hFace d chordFinish).symm
      simpa only [Λ, Q, ite_true, Q₁, fixedBoundary_measuredWeight_map_inverse_eq_comap,
        cobordismFixedBoundary_endFrame_eq d (hFace d) (hF d).1 chordFinish] using hQ₁ d (q d) hq'
  have hPi (b : Bool) (s : ℝ) (v : E) : Proj b s (Proj b s v) = Proj b s v := by
    apply (hP b s).2
    rw [← (hP b s).1]
    exact ⟨v, rfl⟩
  have hQi (d b : Bool) (v : E) : Λ d b (Λ d b v) = Λ d b v := by
    apply (hQ d b 0).2
    rw [← (hQ d b 0).1]
    exact ⟨v, rfl⟩
  have hDecay (d b : Bool) : ∃ K > (0 : ℝ), ∀ᶠ s in tail d,
      ‖Proj b s - Λ d b‖ + ‖deriv (Proj b) s‖ ≤ K * Real.exp (-r * |s|) := by
    cases b
    · exact hRate₀ d
    · exact hRate₁ d
  obtain ⟨⟨B, hB, hBd⟩, hS, hSd⟩ := exists_cobordismFixedBoundary_globalCoefficientBounds C hu hr hFace hRead hF
  have hJb : ∃ B ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖Jp z‖ ≤ B :=
    ⟨B, hB, fun z hz ↦ by
      rw [← hJpExact z (Ioo_subset_Icc_self hz)]
      exact hBd z hz⟩
  have hJc : ContinuousOn Jp openStrip := hJ.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hEnds (d : Bool) : ∃ H : CylindricalDirectionalTimeEndFrame d a r P Jp, H.planes = Q d := by
    obtain ⟨hJ₀c, hJ₀b⟩ := cobordismFixedBoundary_endPrincipal_continuous_bounded C d (hFace d) (hF d).1
    obtain ⟨B', _, hE⟩ := exists_cobordismFixedBoundary_actualCoefficients_exp_limit C hu d hr
      (hFace d) (hRead d) (hF d)
    have hCoeff (η : ℝ) (hη : 0 < η) : ∀ᶠ s in tail d, ∀ t ∈ Ioo (0 : ℝ) 1,
        ‖Jp (s,t) - J₀ d (s,t)‖ ≤ η := by
      have hT := (cobordismFixedBoundary_exponentialMatrixRate_tendsto hr d).const_mul B'
      rw [mul_zero] at hT
      filter_upwards [hE, hT.eventually (Iic_mem_nhds hη)] with s hs hηs
      intro t ht
      change ‖Jp (s,t) - C.principal (cobordismFixedBoundary_limitBackground i u F d t, 0)‖ ≤ η
      rw [← hJpExact (s,t) (Ioo_subset_Icc_self ht)]
      have hN := (fderiv ℝ (fun x : E ↦ C.zerothResidual (C.background (s,t), x)) 0).opNorm_nonneg
      exact ((le_add_of_nonneg_right hN).trans (hs t ht)).trans hηs
    obtain ⟨M, hM, hInvPlus, hInvMinus, _, _⟩ := hModel d
    have hM' : ∀ᵐ z ∂ν, ∀ v : ExteriorJet, M z v = v.2.1 + J₀ d z v.2.2 := by
      filter_upwards [hM, Floer.openStrip_ae] with z hz hzo
      intro v
      change M z v = v.2.1 + C.principal (cobordismFixedBoundary_limitBackground i u F d z.2, 0) v.2.2
      rw [← cobordismFixedBoundary_timeEndComplex_eq_limitPrincipal C d (hFace d) (hF d).1 z.2
        (Ioo_subset_Icc_self hzo)]
      exact hz v
    rw [hQF d] at hInvPlus hInvMinus
    have hInv : (stripJetOperator 0 (Q d) 4 (stripDirectionalSymbol M a)).IsInvertible :=
      timedStationaryDirectionalStrip_isInvertible 4 (fun b ↦ Q d b 0) M
        (fun t ↦ (cobordismFixedBoundary_timeEndComplex A F d t).toLinearMap.toContinuousLinearMap)
        a hM (by norm_num) hInvPlus hInvMinus
    exact exists_cylindrical_directional_timeEndFrame d a hr P (Q d) Jp (J₀ d) Proj (Λ d)
      (fun b s ↦ (hP b s).1) (fun b s ↦ (hQ d b s).1) hPi (hQi d) hProj (hDecay d)
      hJc hJ₀c hJb hJ₀b hCoeff M hM' hInv
  choose H _ using hEnds
  let Jm := cobordismFixedBoundary_timeEndComplex A F false 0
  let modelForm := cobordismFixedBoundary_timeEndForm hσ F false
  have hJm : modelForm.Compatible Jm := cobordismFixedBoundary_timeEndComplex_compatible hσ A F false 0
  obtain ⟨hQ₀L, hQ₁L, hQT⟩ := cobordismFixedBoundary_timeEndPlanes_lagrangian_disjoint hσ F false
    hL₀ hL₁ (hp false) (hq false) (hTrans false)
  let c : StripTransverseModel E := ⟨modelForm, Jm, Q₀ false, Q₁ false, hJm, hQ₀L, hQ₁L, hQT⟩
  obtain ⟨_, _, _, _, hCorePlus, hCoreMinus⟩ := hModel false
  rw [hQF false] at hCorePlus hCoreMinus
  have hExactSymbol : ∀ᵐ z ∂ν, ∀ v : ExteriorJet,
      C.centreSymbol z v = v.2.1 + Jp z v.2.2 + S z v.1 := by
    filter_upwards [C.centreSymbol_ae, Floer.openStrip_ae] with z hz hzo
    intro v
    rw [hz, hExact z (Ioo_subset_Icc_self hzo)]
  have hFred : (stripJetOperator 0 P 4 (stripDirectionalSymbol C.centreSymbol a)).IsFredholm :=
    cylindrical_directional_isFredholm_of_frames a c actualForm (P false 0) (hLag false 0)
      P J S hJ (fun z _ ↦ hComp z) hLag Proj hProj (fun b s ↦ (hP b s).1)
      C.centreSymbol hExactSymbol hJb hS hr hSd H hCorePlus hCoreMinus
  have hLong : ∀ᵐ z ∂ν, ∀ v : E, C.centreSymbol z (0, v, 0) = v := by
    filter_upwards [hExactSymbol] with z hz v
    simp only [hz, map_zero, add_zero]
  rw [C.linearization_eq_centreSymbol] at hOnto
  exact ⟨hFred, exists_stripDirectional_rightInverse δ a ha P 4 (by norm_num)
    C.centreSymbol hLong hFred hOnto⟩

end PhysicalExterior

end JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds

/-- info: 'JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds.cylindrical_actualSection_directional_rightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds.cylindrical_actualSection_directional_rightInverse
