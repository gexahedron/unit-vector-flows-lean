module

public import JainFirst.Unconditional.ContinuationActualIndex.CayleyZeroIndex
public import JainFirst.Unconditional.ContinuationActualIndex.OriginalGaugeDefect
import all JainFirst.Native.StripAnalysis.CayleyPrincipalIndex
import all JainFirst.Native.StripAnalysis.VariablePrincipalFredholm

/-! The native actual-index handoff: contract the exactly normalized
principal and transport back through the original trace-preserving
noncomplex shear. Its discarded term is the proved derivative defect,
not the original zeroth coefficient. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer NativeInterface.V2 Native.StripAnalysis Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 5100000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (V →L[ℝ] V)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Jet" => V × V × V
local notation "Symbol" => Jet →L[ℝ] V
local notation "Width" => Icc (0 : ℝ) 1
local notation "Inside" => Ioo (0 : ℝ) 1
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The actual geometric raw coefficient has the Fredholm index of the
same normalized constant model used for the capping calculation at
comparison weight zero. Both related native completed spaces are literal. -/
theorem actualZeroWeight_index_of_gaugedCompactifiedPrincipal
    (σ : SymplecticForm V) (J : C(Square, AlmostComplexStructure V))
    (hComp : ∀ q, σ.Compatible (J q))
    (J₀ : AlmostComplexStructure V) (h₀ : σ.Compatible J₀)
    (P Q : Planes) (hLag : ∀ b s, σ.IsLagrangian (Q b s))
    (Proj : Bool → ℝ → Endo) (LIM : Bool → Bool → Submodule ℝ V)
    (ProjEnd : Bool → Bool → Endo)
    (hP : ∀ b s, (Proj b s).range = Q b s)
    (hQ : ∀ d b, (ProjEnd d b).range = LIM d b)
    (hPi : ∀ b s v, Proj b s (Proj b s v) = Proj b s v)
    (hQi : ∀ d b v, ProjEnd d b (ProjEnd d b v) = ProjEnd d b v)
    (hProj : ∀ b, ContDiff ℝ ∞ (Proj b))
    (hQLag : ∀ d b, σ.IsLagrangian (LIM d b))
    (hQTrans : ∀ d, Disjoint (LIM d false) (LIM d true))
    {r : ℝ} (hr : 0 < r)
    (hRate : ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
      ‖Proj b s - ProjEnd d b‖ + ‖deriv (Proj b) s‖ ≤ C * Real.exp (-r * |s|))
    (A : StripFibreMap Q P) (B : StripFibreMap P Q)
    (hBA : ∀ z x, B.toFun z (A.toFun z x) = x)
    (hAB : ∀ z x, A.toFun z (B.toFun z x) = x)
    (hJs : ContDiffOn ℝ ∞
      (stripAlmostComplexPrincipal (fun z : Point ↦ J (stripParameter z.1,chordParameter z.2))) closedStrip)
    (Jp S : Point → Endo)
    (hJp : ContinuousOn Jp closedStrip) (hS : ContinuousOn S closedStrip)
    (hJphysical : ∀ z ∈ openStrip, ∀ x,
      Jp z (A.toFun z x) = A.toFun z ((J (stripParameter z.1,chordParameter z.2)) x))
    (E JEnd SEnd : Bool → ℝ → Endo) (hE : ∀ b, ContDiff ℝ 1 (E b))
    (hPlateau : ∀ b, ∀ᶠ s in tail b, ∀ t ∈ Width, A.toFun (s,t) = E b t)
    (hCancel : ∀ b, ∀ t ∈ Inside, ∀ x, JEnd b t (deriv (E b) t x) + SEnd b t (E b t x) = 0)
    (hCoeffRate : ∀ b, ∃ C ≥ (0 : ℝ), ∀ᶠ s in tail b, ∀ t ∈ Width,
      ‖Jp (s,t) - JEnd b t‖ + ‖S (s,t) - SEnd b t‖ ≤ C * Real.exp (-r * |s|))
    (M : Lp Symbol ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + Jp z q.2.2 + S z q.1) :
    (stripJetOperator 0 P 4 M).IsFredholm ∧
      (stripJetOperator 0 P 4 M).index =
        (stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap 0 Q 4).index ∧
      (stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap 0 Q 4).IsFredholm := by
  let q := continuationIndexCompactifiedPoint
  let j : C(Square,Endo) := ⟨fun z ↦ (J z).toLinearMap.toContinuousLinearMap,
    AlmostComplexStructure.isEmbedding_toContinuousLinearMap.continuous.comp J.continuous⟩
  have hc : Continuous (stripPrincipalJet : Endo → Symbol) := by
    unfold stripPrincipalJet
    exact continuous_const.add (continuous_id.clm_comp continuous_const)
  let g : C(Square, Symbol) := ⟨fun z ↦ stripPrincipalJet (j z),hc.comp j.continuous⟩
  let b := (BoundedContinuousFunction.mkOfCompact g).compContinuous q
  let N := BoundedContinuousFunction.toLpTop ν ℝ b
  have hN : ∀ᵐ z ∂ν, ∀ x : Jet, N z x = x.2.1 + j (q z) x.2.2 := by
    filter_upwards [BoundedContinuousFunction.coeFn_toLpTop ν (𝕜 := ℝ) b] with z hz x
    change N z = b z at hz
    rw [hz]
    rfl
  obtain ⟨hF,hIdx,hF₀⟩ := normalizedCompactifiedPrincipal_index_eq_constant σ J hComp J₀ h₀
    Q hLag Proj LIM ProjEnd hP hQ hPi hQi hProj hQLag hQTrans hr hRate N hJs hN
  obtain ⟨C,hC,hR,hRd⟩ := exists_originalGauge_defect_expBound A.toFun Jp S A.smooth hJp hS
    (fun p ↦ E (!p)) (fun p ↦ JEnd (!p)) (fun p ↦ SEnd (!p)) (fun p ↦ hE (!p))
    (fun p ↦ by cases p; exact hPlateau true; exact hPlateau false)
    (fun p t ht x ↦ hCancel (!p) t ht x) hr
    (fun p ↦ by cases p; exact hCoeffRate true; exact hCoeffRate false)
  have hJe : ∀ᵐ z ∂ν, ∀ v, Jp z (A.toFun z v) = A.toFun z (j (q z) v) := by
    filter_upwards [stripOpen_ae] with z hz v
    exact hJphysical z hz v
  have hN' : ∀ᵐ z ∂ν, ∀ x : Jet, N z x = x.2.1 + j (q z) x.2.2 + (0 : Point → Endo) z x.1 := by
    simpa only [Pi.zero_apply,zero_apply,add_zero] using hN
  have h := fredholm_index_stripJetOperator_of_fibreGauge (p := 4)
    0 le_rfl Q P (by norm_num) A B (Eventually.of_forall hBA) (Eventually.of_forall hAB)
    (j ∘ q) Jp 0 S N M hN' hM hJe hR hC hr hRd hF
  exact ⟨h.1,h.2.trans hIdx,hF₀⟩

end JainFirst.Unconditional.ContinuationActualIndex

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.actualZeroWeight_index_of_gaugedCompactifiedPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.actualZeroWeight_index_of_gaugedCompactifiedPrincipal
