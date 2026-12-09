module

public import JainFirst.NativeInterface.V2.Gluing
import all JainFirst.NativeInterface.V2.Gluing
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.NativeInterface.Boundary

/-! Assemble both halves of the original native end-gluing interface
using the same collar and the same actual Sobolev frame. No auxiliary
frame, topology, or replacement native lift is chosen. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer NativeInterface NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 180000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

section Frames

variable {n : ℕ} (d : Domain n) (S : SobolevData) {f : ℂ → M}
  (F : BundleFrame (I := I) f)

omit [IsManifold I ∞ M] in
/-- The actual first-jet comparison of a frame with itself, on the same
native source Sobolev data, is the identity on all three jets. -/
theorem sameFrame_jetComparison (w : ℂ) (v : E × E × E) :
    let A := fun q ↦ (F q).toContinuousLinearMap.comp (F q).symm.toContinuousLinearMap
    ContDiffOn ℝ ∞ A d.surface ∧ frameJetChange d S A w v = v := by
  let A := fun q ↦ (F q).toContinuousLinearMap.comp (F q).symm.toContinuousLinearMap
  have hA : A = fun _ : ℂ ↦ ContinuousLinearMap.id ℝ E := by
    funext q
    ext y
    exact (F q).apply_symm_apply y
  change ContDiffOn ℝ ∞ A d.surface ∧ frameJetChange d S A w v = v
  rw [hA]
  exact ⟨contDiffOn_const,by simp [frameJetChange,fderivWithin_const_apply]⟩

end Frames

section Glue

variable {n : ℕ} {X : Fin (n+1) → O}
  {x : ∀ i : Fin n,D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))}
  {B : NativeInterface.RelativeClass L} (b : FullBuilding D J)

local notation "C" => D.Configurations X x z
local notation "P" => D.OneDimensionalPolygons X x z B
local notation "Par" ε:max => Ioo (0 : ℝ) ε

/-- Exact assembly from the original configuration-level covering property,
the two literal native/quotient parameter criteria, and one checked actual
Sobolev frame. Both halves of the acceptance use the same chart and lifts. -/
theorem nativeEndGluingAcceptance_of_sameFrame
    {ε : ℝ} (hε : 0 < ε) {U : Set P} (hU : IsOpen U)
    (e : Par ε ≃ₜ U) (native : Par ε → C)
    (branes : O → BraneData I M) (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ gap : ℝ)
    (S : Par ε → SobolevData)
    (F : ∀ t,BundleFrame (I := I) (native t).val.2.solution.toFun)
    (planes : Par ε → Fin (n+1) → ℂ → Submodule ℝ E)
    (hPoint : ∀ t,moduliPoint D X x z (native t) = (e t).val.val.val)
    (hSob : ∀ t,SobolevRealization (D.polygonData n X (native t).val.1) (S t) δ gap p
      (branes ∘ Floer.FloerGeometry.sideLabels X) (native t).val.2.solution.toFun
      (F t) (planes t))
    (hCover : ∀ seq,FullConverges D J X x z seq b →
      ∀ᶠ i in atTop, ∃ t : Par ε,
        moduliPoint D X x z (native t) = moduliPoint D X x z (seq i))
    (hClass : ∀ t,D.moduliClass X x z (e t).val.val.val = b.class D J)
    (hParameterQuot : ∀ a : ℕ → Par ε,
      Tendsto (fun i ↦ (a i).val) atTop (𝓝 0) ↔
        oneDimConverges D J X x z B (fun i ↦ (e (a i)).val) b)
    (hParameterNative : ∀ a : ℕ → Par ε,
      Tendsto (fun i ↦ (a i).val) atTop (𝓝 0) ↔
        FullConverges D J X x z (native ∘ a) b) :
    NativeEndGluingAcceptance D J X x z B branes p δ gap b := by
  have hCoverQuot : ∀ seq,oneDimConverges D J X x z B seq b →
      ∀ᶠ i in atTop,seq i ∈ U := by
    rintro seq ⟨u,hu,hConv⟩
    filter_upwards [hCover u hConv] with i hi
    obtain ⟨t,ht⟩ := hi
    have hEq : (e t).val = seq i := by
      apply Subtype.ext
      apply Subtype.ext
      exact (hPoint t).symm.trans (ht.trans (hu i))
    exact hEq ▸ (e t).property
  have hCovered : ∀ seq,FullConverges D J X x z seq b →
      ∀ᶠ i in atTop,moduliPoint D X x z (seq i) ∈ (fun u : P ↦ u.val.val) '' U := by
    intro seq hSeq
    filter_upwards [hCover seq hSeq] with i ⟨t,ht⟩
    exact ⟨(e t).val,(e t).property,(hPoint t).symm.trans ht⟩
  refine ⟨⟨ε,U,hε,hU,hCoverQuot,e,hClass,hParameterQuot⟩,
    ε,U,hε,hU,e,native,S,F,F,planes,planes,hPoint,
    fun t ↦ ⟨hSob t,hSob t⟩,hCovered,hParameterNative,1,zero_lt_one,?_⟩
  intro t w _ v
  obtain ⟨hSmooth,hIdentity⟩ := sameFrame_jetComparison (native t).val.1 (S t) (F t) w v
  exact ⟨hSmooth,by simpa only [hIdentity,one_mul] using (le_rfl : ‖v‖ ≤ ‖v‖),
    by simpa only [hIdentity,one_mul] using (le_rfl : ‖v‖ ≤ ‖v‖)⟩

end Glue

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.nativeEndGluingAcceptance_of_sameFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.nativeEndGluingAcceptance_of_sameFrame
