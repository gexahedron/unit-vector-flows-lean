module

public import JainFirst.Pairwise.CobordismFixedBoundaryCommonPrincipal
public import JainFirst.Pairwise.CobordismFixedBoundaryGlobalCoefficients
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndGlobal
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndFredholmWeights
public import JainFirst.Pairwise.CobordismFixedBoundaryCompactPrincipal
public import JainFirst.Pairwise.CobordismFixedBoundaryCompactHomotopy

/-!
# Index comparison of the actual weighted fixed-boundary derivative

Every source trace plane and both exact limiting tangent planes are read
in the single physical centre frame. The actual compactified compatible
principal is compared to any fixed compatible reference on that common
form, retaining the exact section coefficient throughout the theorem.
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

private theorem fixedBoundary_index_map_inverse_eq_comap {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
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

/-- The exact nonlinear section's derivative symbol has the same normalized
Fredholm index as a compatible constant principal on its very same real
trace domain, for all sufficiently small weights including zero. -/
theorem exists_cobordismFixedBoundary_actualNative_index_eq_constant
    (h₀ : ∀ s, u (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u (s,chordFinish) ∈ range j₁)
    (C : CobordismFixedBoundarySpatialSectionData A T δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁))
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
    (Jstar : AlmostComplexStructure E) (hStar : (hσ.symplecticFormAt (u (mid,mid))).Compatible Jstar) :
    let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁
    let J₀ := Jstar.toLinearMap.toContinuousLinearMap
    ∃ ε > (0 : ℝ), ∀ η : ℝ, |η| < ε →
      (stripJetOperator η P 4 C.centreSymbol).IsFredholm ∧ (stripConstantPrincipal J₀ η P 4).IsFredholm ∧
      (stripJetOperator η P 4 C.centreSymbol).index = (stripConstantPrincipal J₀ η P 4).index := by
  classical
  let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁
  let Q₀ (b : Bool) := (mfderiv I₀ I j₀ (p b)).range.map (F.frame (side b,mid)).symm.toLinearEquiv.toLinearMap
  let Q₁ (b : Bool) := (mfderiv I₁ I j₁ (q b)).range.map (F.frame (side b,mid)).symm.toLinearEquiv.toLinearMap
  let Q (d b : Bool) := if b = true then Q₁ d else Q₀ d
  let J := cobordismFixedBoundary_physicalComplex A F
  let S (z : Point) := fderiv ℝ (fun x : E ↦ C.zerothResidual (C.background z, x)) 0
  let actualForm : SymplecticForm E := hσ.symplecticFormAt (u (mid,mid))
  obtain ⟨_, hJ, hExact⟩ := cobordismFixedBoundary_actualCommonPrincipal C hσ hCommon hu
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
  have hQ (d b : Bool) : (Λ d b).range = Q d b ∧ ∀ v ∈ Q d b, Λ d b v = v := by
    cases b
    · have hp' := (hp d).trans (hFace d chordStart).symm
      simpa only [Λ, Q, Bool.false_eq_true, ite_false, Q₀, fixedBoundary_index_map_inverse_eq_comap,
        cobordismFixedBoundary_endFrame_eq d (hFace d) (hF d).1 chordStart] using hQ₀ d (p d) hp'
    · have hq' := (hq d).trans (hFace d chordFinish).symm
      simpa only [Λ, Q, ite_true, Q₁, fixedBoundary_index_map_inverse_eq_comap,
        cobordismFixedBoundary_endFrame_eq d (hFace d) (hF d).1 chordFinish] using hQ₁ d (q d) hq'
  have hPi (b : Bool) (s : ℝ) (v : E) : Proj b s (Proj b s v) = Proj b s v := by
    apply (hP b s).2
    rw [← (hP b s).1]
    exact ⟨v, rfl⟩
  have hQi (d b : Bool) (v : E) : Λ d b (Λ d b v) = Λ d b v := by
    apply (hQ d b).2
    rw [← (hQ d b).1]
    exact ⟨v, rfl⟩
  have hDecay (d b : Bool) : ∃ K > (0 : ℝ), ∀ᶠ s in tail d,
      ‖Proj b s - Λ d b‖ + ‖deriv (Proj b) s‖ ≤ K * Real.exp (-r * |s|) := by
    cases b
    · exact hRate₀ d
    · exact hRate₁ d
  have hQLag (d b : Bool) : actualForm.IsLagrangian (Q d b) := by
    obtain ⟨hl, hu', _⟩ := cobordismFixedBoundary_timeEndPlanes_lagrangian_disjoint hσ F d
      hL₀ hL₁ (hp d) (hq d) (hTrans d)
    have he : cobordismFixedBoundary_timeEndForm hσ F d = actualForm :=
      cobordismFixedBoundary_transportedForm_eq_common hσ F hCommon (side d,mid)
    rw [he] at hl hu'
    cases b
    · exact hl
    · exact hu'
  have hQTrans (d : Bool) : Disjoint (Q d false) (Q d true) :=
    (cobordismFixedBoundary_timeEndPlanes_lagrangian_disjoint hσ F d
      hL₀ hL₁ (hp d) (hq d) (hTrans d)).2.2
  obtain ⟨hJC, hComp⟩ := cobordismFixedBoundary_compactComplex_continuous_compatible C hσ hCommon
  let JC : C(Square, AlmostComplexStructure E) := ⟨cobordismFixedBoundary_compactComplex A F, hJC⟩
  have hReadJ (z : Point) (hz : z ∈ closedStrip) :
      (JC (stripParameter z.1, chordParameter z.2)).toLinearMap.toContinuousLinearMap =
        stripAlmostComplexPrincipal J z := by
    have ht : (chordParameter z.2).val = z.2 := congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
    let q := (stripParameter z.1,chordParameter z.2)
    change (((A.complexStructure.freezeSmooth q.2.val).almostComplexStructureAt (u q)).transport
      (F.frame q).symm.toLinearEquiv).toLinearMap.toContinuousLinearMap =
      (((A.complexStructure.freezeSmooth z.2).almostComplexStructureAt (u q)).transport
        (F.frame q).symm.toLinearEquiv).toLinearMap.toContinuousLinearMap
    rw [show q.2.val = z.2 from ht]
  have hJS : ContDiffOn ℝ ∞
      (fun z : Point ↦ (JC (stripParameter z.1,chordParameter z.2)).toLinearMap.toContinuousLinearMap) closedStrip :=
    hJ.congr hReadJ
  obtain ⟨_, hS, hSd⟩ := exists_cobordismFixedBoundary_globalCoefficientBounds C hu hr hFace hRead hF
  have hME : ∀ᵐ z ∂volume.restrict openStrip, ∀ v : E × E × E,
      C.centreSymbol z v = v.2.1 + (JC (stripParameter z.1,chordParameter z.2)).toLinearMap.toContinuousLinearMap v.2.2 + S z v.1 := by
    filter_upwards [C.centreSymbol_ae, Floer.openStrip_ae] with z hz hzo
    intro v
    rw [hz, hExact z (Ioo_subset_Icc_self hzo), hReadJ z (Ioo_subset_Icc_self hzo)]
  obtain ⟨hF₀, hJ₀, hIndex⟩ := cobordismFixedBoundary_index_eq_constant_of_compactHomotopy (V := E) actualForm Jstar hStar
    JC hComp P Q hLag hQLag hQTrans Proj Λ hProj (fun b s ↦ (hP b s).1) (fun d b ↦ (hQ d b).1)
    hPi hQi hr hDecay hJS S hS hSd C.centreSymbol hME
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact exists_cobordismFixedBoundary_smallWeight_index_eq_constant P C.centreSymbol
    Jstar.toLinearMap.toContinuousLinearMap
    (C.centreSymbol_ae.mono (fun _ hz v ↦ by simp [hz])) hF₀ hJ₀ hIndex

end JainFirst.Pairwise
