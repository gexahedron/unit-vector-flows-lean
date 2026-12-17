module

public import JainFirst.Pairwise.CobordismFixedBoundaryCommonPrincipal
public import JainFirst.Pairwise.CobordismFixedBoundaryGlobalCoefficients
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndGlobal
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndFredholmWeights
import all JainFirst.Native.BlockF2CompatibleStripInverse

public import JainFirst.Pairwise.CobordismFixedBoundaryFramedEndWeights

/-!
# The actual weighted derivative at a measured allowable weight

The exact physical endpoint inverse window suffices for the existing
weighted core-and-two-tail parametrix. No smallness bound obtained from
a strip-specific unweighted inverse enters this proof. The actual
nonlinear centre, principal, potential and curved traces are retained.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 Native.StripAnalysis
open Floer.V4 (stripTransportMidpoint)
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7100000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
local notation "mid" => stripTransportMidpoint
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem fixedBoundary_measuredWeight_map_inverse_eq_comap {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Submodule ℝ V) (e : V ≃L[ℝ] V) :
    L.map e.symm.toLinearEquiv.toLinearMap = L.comap e.toContinuousLinearMap.toLinearMap := by
  ext v
  change (∃ w ∈ L, e.symm w = v) ↔ e v ∈ L
  constructor
  · rintro ⟨w, hw, he⟩
    rwa [← he, e.apply_symm_apply]
  · intro hv
    exact ⟨e v, hv, e.symm_apply_apply v⟩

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

local notation "Endo" => (E →L[ℝ] E)

local notation "Jet" => (E × E × E)
local notation "Symbol" => (Jet →L[ℝ] E)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)

/-- At the same chosen weight as the genuine end and constant reference
inverses, the exact completed derivative symbol is Fredholm on the
original moving trace planes. -/
theorem cobordismFixedBoundary_actualNativeFredholm_atMeasuredWeight
    (h₀ : ∀ s, u (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u (s,chordFinish) ∈ range j₁)
    (C : CobordismFixedBoundarySpatialSectionData A T δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁))
    (η : ℝ) (hη : 0 ≤ η)
    (hσ : form.IsNondegenerate)
    (hCommon : ∀ q v w, form.eval₂ (u q) (F.frame q v) (F.frame q w) = form.eval₂ (u (mid,mid)) v w)
    (hL₀ : hσ.IsLagrangianEmbedding I₀ j₀) (hL₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip) {r : ℝ} (hr : 0 < r)
    (hFace : ∀ b t, u (side b,t) = u (side b,mid))
    (hRead : ∀ b, CobordismFixedBoundaryEndReadoutJets I (stripMap u) (u (side b,mid)) (!b) r)
    (hF : ∀ b, CobordismFixedBoundaryMatrixProfile F.matrix b (fun s ↦ Real.exp (-r * |s|)))
    (p : Bool → N₀) (q : Bool → N₁)
    (hp : ∀ b, j₀ (p b) = u (side b,mid)) (hq : ∀ b, j₁ (q b) = u (side b,mid))
    (hTrans : ∀ b, Disjoint (mfderiv I₀ I j₀ (p b)).range (mfderiv I₁ I j₁ (q b)).range)
    (hModel : ∀ d : Bool,
      let Q := cobordismFixedBoundary_framedEndpointPlanes (I₀ := I₀) (I₁ := I₁) F d j₀ j₁ (p d) (q d)
      let J (t : ℝ) := (cobordismFixedBoundary_timeEndComplex A F d t).toLinearMap.toContinuousLinearMap
      ∃ B : Lp Symbol ∞ ν, (∀ᵐ z ∂ν, ∀ v : Jet, B z v = v.2.1 + J z.2 v.2.2) ∧
        (stripJetOperator η Q 4 B).IsInvertible ∧ (stripConstantPrincipal (J 0) η Q 4).IsInvertible) :
    (stripJetOperator η (cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁) 4 C.centreSymbol).IsFredholm := by
  classical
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
  have hJpExact (z : Point) (hz : z ∈ closedStrip) : C.principal (C.background z, 0) = Jp z := hExact z hz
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
  let Proj (b : Bool) : ℝ → Endo := if b then ProjOne else ProjZero
  let Λ (d b : Bool) : Endo := if b then Λ₁ d else Λ₀ d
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
  have hEnds (d : Bool) : ∃ H : CobordismFixedBoundaryTimeEndFrame d η r P Jp, H.planes = Q d := by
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
    obtain ⟨M, hM, hInv, _⟩ := hModel d
    have hM' : ∀ᵐ z ∂ν, ∀ v : Jet, M z v = v.2.1 + J₀ d z v.2.2 := by
      filter_upwards [hM, Floer.openStrip_ae] with z hz hzo
      intro v
      change M z v = v.2.1 + C.principal (cobordismFixedBoundary_limitBackground i u F d z.2, 0) v.2.2
      rw [← cobordismFixedBoundary_timeEndComplex_eq_limitPrincipal C d (hFace d) (hF d).1 z.2
        (Ioo_subset_Icc_self hzo)]
      exact hz v
    rw [hQF d] at hInv
    exact exists_cobordismFixedBoundary_timeEndFrame d η hr P (Q d) Jp (J₀ d) Proj (Λ d)
      (fun b s ↦ (hP b s).1) (fun b s ↦ (hQ d b s).1) hPi (hQi d) hProj (hDecay d)
      hJc hJ₀c hJb hJ₀b hCoeff M hM' hInv
  choose H _ using hEnds
  let Jm := cobordismFixedBoundary_timeEndComplex A F false 0
  let modelForm := cobordismFixedBoundary_timeEndForm hσ F false
  have hJm : modelForm.Compatible Jm := cobordismFixedBoundary_timeEndComplex_compatible hσ A F false 0
  obtain ⟨hQ₀L, hQ₁L, hQT⟩ := cobordismFixedBoundary_timeEndPlanes_lagrangian_disjoint hσ F false
    hL₀ hL₁ (hp false) (hq false) (hTrans false)
  let c : StripTransverseModel E := ⟨modelForm, Jm, Q₀ false, Q₁ false, hJm, hQ₀L, hQ₁L, hQT⟩
  obtain ⟨_, _, _, hCore⟩ := hModel false
  have hCoreInv : (stripConstantPrincipal (c.principal 0) η c.planes 4).IsInvertible := by
    rw [hQF false] at hCore
    exact hCore
  apply cobordismFixedBoundary_timeEnd_isFredholm_of_frames η hη c actualForm (P false 0) (hLag false 0)
    P J S hJ (fun z _ ↦ hComp z) hLag Proj hProj (fun b s ↦ (hP b s).1) C.centreSymbol ?_
    hJb hS hr hSd H hCoreInv
  filter_upwards [C.centreSymbol_ae, Floer.openStrip_ae] with z hz hzo
  intro v
  rw [hz, hExact z (Ioo_subset_Icc_self hzo)]

end JainFirst.Pairwise
