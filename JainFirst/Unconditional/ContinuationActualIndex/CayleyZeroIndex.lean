module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactifiedFredholm
public import JainFirst.Analysis.CompactCompatiblePrincipalPath
public import JainFirst.Native.StripAnalysis.PrincipalHomotopy
import all JainFirst.Native.StripAnalysis.CayleyPrincipalIndex
import all JainFirst.Native.StripAnalysis.VariablePrincipalFredholm

/-! The normalized continuation moving-plane index is unchanged by the
compatible contraction of its compactified principal. Both genuinely
time-dependent end paths change in this contraction, but only at the
already justified zero-index comparison weight, where their unchanged
transverse planes give exact end inverses. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Analysis Native.StripAnalysis Native.Slice.Block NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "Endo" => V →L[ℝ] V
local notation "Jet" => V × V × V
local notation "Symbol" => Jet →L[ℝ] V
local notation "Planes" => Bool → ℝ → Submodule ℝ V

/-- In the normalized zero-weight comparison of the actual continuation
section the full time-dependent principal can be contracted to any fixed
compatible reference on the same moving trace planes. Both true end
operators remain invertible throughout, and the entire index is retained. -/
theorem normalizedCompactifiedPrincipal_index_eq_constant
    (σ : SymplecticForm V) (J : C(Square, AlmostComplexStructure V))
    (hComp : ∀ q, σ.Compatible (J q))
    (J₀ : AlmostComplexStructure V) (h₀ : σ.Compatible J₀)
    (P : Planes) (hLag : ∀ b s, σ.IsLagrangian (P b s))
    (Proj : Bool → ℝ → Endo) (Q : Bool → Bool → Submodule ℝ V)
    (ProjEnd : Bool → Bool → Endo)
    (hP : ∀ b s, (Proj b s).range = P b s)
    (hQ : ∀ d b, (ProjEnd d b).range = Q d b)
    (hPi : ∀ b s v, Proj b s (Proj b s v) = Proj b s v)
    (hQi : ∀ d b v, ProjEnd d b (ProjEnd d b v) = ProjEnd d b v)
    (hProj : ∀ b, ContDiff ℝ ∞ (Proj b))
    (hQLag : ∀ d b, σ.IsLagrangian (Q d b))
    (hQTrans : ∀ d, Disjoint (Q d false) (Q d true))
    {r : ℝ} (hr : 0 < r)
    (hRate : ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
      ‖Proj b s - ProjEnd d b‖ + ‖deriv (Proj b) s‖ ≤ C * Real.exp (-r * |s|))
    (M : Lp Symbol ∞ ν)
    (hJs : ContDiffOn ℝ ∞
      (stripAlmostComplexPrincipal (fun z : Point ↦ J (stripParameter z.1,chordParameter z.2)))
      closedStrip)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 +
      (J (stripParameter z.1,chordParameter z.2)).toLinearMap.toContinuousLinearMap q.2.2) :
    (stripJetOperator 0 P 4 M).IsFredholm ∧
      (stripJetOperator 0 P 4 M).index =
        (stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap 0 P 4).index ∧
      (stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap 0 P 4).IsFredholm := by
  let q := continuationIndexCompactifiedPoint
  let JC (b : unitInterval) : C(Square, AlmostComplexStructure V) :=
    ⟨compactCompatiblePrincipalPath h₀ J hComp b,
      AlmostComplexStructure.isEmbedding_toContinuousLinearMap.continuous_iff.2
        (compactCompatiblePrincipalCoefficient h₀ J hComp b).continuous⟩
  have hJet : Continuous (stripPrincipalJet : Endo → Symbol) := by
    unfold stripPrincipalJet
    exact continuous_const.add (continuous_id.clm_comp continuous_const)
  let sym (b : unitInterval) : C(Square, Symbol) :=
    ⟨fun k ↦ stripPrincipalJet (compactCompatiblePrincipalCoefficient h₀ J hComp b k),
      hJet.comp (compactCompatiblePrincipalCoefficient h₀ J hComp b).continuous⟩
  have hSym : Continuous sym := ContinuousMap.continuous_of_continuous_uncurry _
    (hJet.comp (continuous_compactCompatiblePrincipalPath h₀ J hComp))
  let B (b : unitInterval) : Point →ᵇ Symbol :=
    (BoundedContinuousFunction.mkOfCompact (sym b)).compContinuous q
  have hB : Continuous B :=
    (BoundedContinuousFunction.continuous_compContinuous q).comp
      ((ContinuousMap.isometryEquivBoundedOfCompact Square Symbol).continuous.comp hSym)
  let MC (b : unitInterval) := BoundedContinuousFunction.toLpTop ν ℝ (B b)
  have hMC : Continuous MC := (BoundedContinuousFunction.toLpTop ν ℝ).continuous.comp hB
  have hMCae (b : unitInterval) : ∀ᵐ z ∂ν, ∀ v : Jet,
      MC b z v = v.2.1 + stripAlmostComplexPrincipal (JC b ∘ q) z v.2.2 := by
    filter_upwards [BoundedContinuousFunction.coeFn_toLpTop ν (𝕜 := ℝ) (B b)] with z hz
    intro v
    change MC b z = B b z at hz
    rw [hz]
    rfl
  have hPath (b : unitInterval) :
      ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal (JC b ∘ q)) closedStrip :=
    contDiffOn_compactCompatiblePrincipalPullback h₀ J hComp q hJs b
  have hFred (b : unitInterval) : (stripJetOperator 0 P 4 (MC b)).IsFredholm := by
    have hM' : ∀ᵐ z ∂ν, ∀ v : Jet, MC b z v =
        v.2.1 + stripAlmostComplexPrincipal (JC b ∘ q) z v.2.2 + (0 : Point → Endo) z v.1 := by
      simpa only [Pi.zero_apply, zero_apply, add_zero] using hMCae b
    exact normalizedCompactifiedStrip_isFredholm_zero σ (JC b)
      (compactCompatiblePrincipalPath_compatible h₀ J hComp b)
      P hLag Proj Q ProjEnd hP hQ hPi hQi hProj hQLag hQTrans hr hRate
      0 continuousOn_const ⟨0,le_rfl,fun _ _ ↦ by simp⟩ (MC b) (hPath b) hM'
  let : CompleteSpace (StripW1p 0 P 4) := Submodule.topologicalClosure.completeSpace _
  have hCont : Continuous (fun b : unitInterval ↦ stripJetOperator 0 P 4 (MC b)) :=
    (continuous_stripJetOperator 0 P 4).comp hMC
  have hIndex := hCont.index_eq_of_preconnectedSpace hFred (1 : unitInterval) (0 : unitInterval)
  have hOne : MC 1 = M := by
    apply Lp.ext
    filter_upwards [hMCae 1, hM] with z hpath hactual
    apply ContinuousLinearMap.ext
    intro w
    rw [hpath w, hactual w]
    congr 1
    exact congrArg (fun A : AlmostComplexStructure V ↦ A w.2.2)
      (compactCompatiblePrincipalPath_one h₀ J hComp (q z))
  have hZero : stripJetOperator 0 P 4 (MC 0) =
      stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap 0 P 4 := by
    ext1 x
    apply Lp.ext
    filter_upwards [stripJetOperator_ae 0 P 4 (MC 0) x, hMCae 0,
      stripConstantPrincipal_ae J₀.toLinearMap.toContinuousLinearMap 0 P 4 x] with z hop hsym hconst
    rw [hop, hsym (x.val z), hconst]
    congr 1
    exact congrArg (fun A : AlmostComplexStructure V ↦ A (x.val z).2.2)
      (compactCompatiblePrincipalPath_zero h₀ J hComp (q z))
  have hF₀ := hFred (0 : unitInterval)
  have hF₁ := hFred (1 : unitInterval)
  rw [hOne, hZero] at hIndex
  rw [hZero] at hF₀
  rw [hOne] at hF₁
  exact ⟨hF₁,hIndex,hF₀⟩

end JainFirst.Unconditional.ContinuationActualIndex

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.normalizedCompactifiedPrincipal_index_eq_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.normalizedCompactifiedPrincipal_index_eq_constant
