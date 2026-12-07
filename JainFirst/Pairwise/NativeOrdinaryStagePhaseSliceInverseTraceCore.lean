module

public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Compact core boundary values for the same weighted strip completion.
This is used to prove an actual two-way trace relation at the base strip:
no regularity of off-plane boundary directions of the product frame is
required. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open NativeInterface.V2 Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => ℝ × ℝ
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "edge" side:max => (if side then (1 : ℝ) else 0)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every value of the allowed plane is representable by a literal
compact core test at the chosen boundary point, when the moving plane
has smooth spanning fields. -/
theorem exists_stripWeightedCoreBoundaryValue
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ E)
    {side : Bool} (s : ℝ) (x : E)
    (g : ℝ → E) (hg : ContDiff ℝ ∞ g) (hPg : ∀ t, g t ∈ P side t)
    (hgs : g s = x) :
    ∃ (ξ : Point → E) (v : StripW1p δ P 4),
      ContDiffOn ℝ ∞ ξ Floer.closedStrip ∧ HasCompactSupport ξ ∧
      (∀ t, ξ (t,0) ∈ P false t ∧ ξ (t,1) ∈ P true t) ∧
      (v.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ ∧
      ξ (s,edge side) = x := by
  let z : Point := (s,edge side)
  let f : ContDiffBump z := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let ξ : Point → E := fun w ↦ f w • g w.1
  have hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip :=
    (f.contDiff.smul (hg.comp contDiff_fst)).contDiffOn
  have hSupp : HasCompactSupport ξ := f.hasCompactSupport.smul_right
  have hf (t : ℝ) : f (t,edge (!side)) = 0 := by
    apply f.zero_of_le_dist
    change 1/2 ≤ dist (t,edge (!side)) (s,edge side)
    rw [Prod.dist_eq]
    refine le_trans ?_ (le_max_right _ _)
    cases side <;> norm_num [Real.dist_eq]
  have hP (t : ℝ) : ξ (t,0) ∈ P false t ∧ ξ (t,1) ∈ P true t := by
    cases side
    · have hft : f (t,1) = 0 := hf t
      refine ⟨(P false t).smul_mem _ (hPg t),?_⟩
      simp only [ξ,hft,zero_smul,Submodule.zero_mem]
    · have hft : f (t,0) = 0 := hf t
      refine ⟨?_,(P true t).smul_mem _ (hPg t)⟩
      simp only [ξ,hft,zero_smul,Submodule.zero_mem]
  obtain ⟨v,hv,_⟩ := mem_stripW1p_of_hasCompactSupport δ P hξ hSupp hP
  refine ⟨ξ,v,hξ,hSupp,hP,hv,?_⟩
  change f z • g s = x
  rw [ContDiffBump.one_of_mem_closedBall f (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1/4)),
    one_smul,hgs]

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- Forward preservation of every allowed trace vector and equality of
the actual allowed-plane dimensions imply reverse preservation under
the inverse fibre identification. -/
theorem reverse_mapsTo_trace_of_finrank_eq
    (e : E ≃L[ℝ] H) (P : Submodule ℝ E) (Q : Submodule ℝ H)
    (hDim : Module.finrank ℝ P = Module.finrank ℝ Q)
    (hForward : MapsTo e (P : Set E) (Q : Set H)) :
    MapsTo e.symm (Q : Set H) (P : Set E) := by
  have he : P.map e.toLinearEquiv.toLinearMap = Q := by
    have hle : P.map e.toLinearEquiv.toLinearMap ≤ Q := by
      rintro y ⟨x,hx,rfl⟩
      exact hForward hx
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [LinearEquiv.finrank_map_eq,hDim]
  intro y hy
  rw [← he] at hy
  obtain ⟨x,hx,hxy⟩ := hy
  have hx' : e.symm y = x := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact hxy.symm
  rw [hx']
  exact hx

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_stripWeightedCoreBoundaryValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_stripWeightedCoreBoundaryValue
