module

public import JainFirst.Unconditional.ContinuationActualIndex.CayleyZeroIndex
import all JainFirst.Native.StripAnalysis.VariablePrincipalFredholm

/-! Re-reference only the internal zero-weight constant comparison,
keeping its fixed actual normalized trace and both signed ends. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer NativeInterface.V2 Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal stripConstantPrincipal_ae)
open JainFirst.Unconditional.ContinuationActualIndex

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Square" => ChordInterval × ChordInterval

section ConstantReference

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot
local notation "EE" => (E →L[ℝ] E)
local notation "Jet" => E × E × E
local notation "Symbol" => (Jet →L[ℝ] E)
set_option quotPrecheck false in
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

/-- Re-reference the already-zero normalized operator, with its same
finite and signed trace projectors. This never changes an original
weight or inserts a round principal into the original operator. -/
theorem constantPrincipal_index_eq_of_compatibleNormalizedTrace
    (σ : SymplecticForm E) (J₀ Jr : AlmostComplexStructure E)
    (h₀ : σ.Compatible J₀) (hrnd : σ.Compatible Jr)
    (P : Bool → ℝ → Submodule ℝ E) (Q : Bool → Bool → Submodule ℝ E)
    (hP : ∀ b s, σ.IsLagrangian (P b s)) (hQ : ∀ d b, σ.IsLagrangian (Q d b))
    (hTrans : ∀ d, Disjoint (Q d false) (Q d true))
    (Y : Bool → ℝ → EE) (YE : Bool → Bool → EE)
    (hY : ∀ b s, (Y b s).range = P b s)
    (hYE : ∀ d b, (YE d b).range = Q d b)
    (hYi : ∀ b s w, Y b s (Y b s w) = Y b s w)
    (hYEi : ∀ d b w, YE d b (YE d b w) = YE d b w)
    (hYs : ∀ b, ContDiff ℝ ∞ (Y b))
    {r : ℝ} (hr : 0 < r)
    (hRate : ∀ d b, ∃ B > (0 : ℝ), ∀ᶠ s in tail d,
      ‖Y b s - YE d b‖ + ‖deriv (Y b) s‖ ≤ B * Real.exp (-r * |s|)) :
    let L₀ := stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap 0 P 4
    let Lr := stripConstantPrincipal Jr.toLinearMap.toContinuousLinearMap 0 P 4
    L₀.IsFredholm ∧ Lr.IsFredholm ∧ L₀.index = Lr.index := by
  intro L₀ Lr
  let J : C(Square,AlmostComplexStructure E) := ContinuousMap.const _ J₀
  let m : Symbol :=
    ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E×E))) +
      (J₀.toLinearMap.toContinuousLinearMap.comp
        ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E×E))))
  let mB : Point →ᵇ Symbol := BoundedContinuousFunction.const Point m
  let M : Lp Symbol ∞ μ := BoundedContinuousFunction.toLpTop μ ℝ mB
  have hM : ∀ᵐ z ∂μ, ∀ w : Jet, M z w = w.2.1 + J₀.toLinearMap.toContinuousLinearMap w.2.2 := by
    filter_upwards [BoundedContinuousFunction.coeFn_toLpTop μ (𝕜 := ℝ) mB] with z hz
    intro w
    change M z = mB z at hz
    rw [hz]
    rfl
  have hJs : ContDiffOn ℝ ∞
      (stripAlmostComplexPrincipal (fun z : Point ↦ J (stripParameter z.1,chordParameter z.2))) Floer.closedStrip := by
    have he : stripAlmostComplexPrincipal (fun z : Point ↦ J (stripParameter z.1,chordParameter z.2)) =
        (fun _ : Point ↦ J₀.toLinearMap.toContinuousLinearMap) := by
      funext z
      rfl
    rw [he]
    exact contDiff_const.contDiffOn
  have hm : stripJetOperator 0 P 4 M = L₀ := by
    ext1 f
    apply Lp.ext
    filter_upwards [stripJetOperator_ae 0 P 4 M f,hM,
      stripConstantPrincipal_ae J₀.toLinearMap.toContinuousLinearMap 0 P 4 f] with z ha hb hc
    exact (ha.trans (hb (f.val z))).trans hc.symm
  obtain ⟨hF,hI,hFr⟩ := normalizedCompactifiedPrincipal_index_eq_constant σ J (fun _ ↦ h₀)
    Jr hrnd P hP Y Q YE hY hYE hYi hYEi hYs hQ hTrans hr hRate M hJs hM
  rw [hm] at hF hI
  exact ⟨hF,hFr,hI⟩

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.constantPrincipal_index_eq_of_compatibleNormalizedTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constantPrincipal_index_eq_of_compatibleNormalizedTrace

end ConstantReference

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
