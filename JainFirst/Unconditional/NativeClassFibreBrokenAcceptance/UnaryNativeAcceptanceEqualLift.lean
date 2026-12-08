module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.UnaryNativeAcceptance
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.UnaryNativeSobolevRead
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
  {D : Floer.FloerGeometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

variable {X : Fin 2 → O}
  {x : ∀ i : Fin 1,D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last 1))}
  {B : NativeInterface.RelativeClass L} (b : FullBuilding D J)

local notation "C" => D.Configurations X x z
local notation "P" => D.OneDimensionalPolygons X x z B
local notation "Par" ε:max => Ioo (0 : ℝ) ε
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Exact assembly from the original configuration-level covering property,
the two literal native/quotient parameter criteria, and one checked actual
Sobolev frame. Both halves of the acceptance use the same chart and lifts. -/
theorem unaryNativeEndGluingAcceptance_of_equalReadLift
    {ε : ℝ} (hε : 0 < ε) {U : Set P} (hU : IsOpen U)
    (e : Par ε ≃ₜ U) (native original : Par ε → C) (hLift : original = native)
    (branes : O → BraneData I M) (δ gap : ℝ)
    (sourceBranes : Fin 2 → BraneData I M)
    (hBranes : sourceBranes = branes ∘ Floer.FloerGeometry.sideLabels X)
    (S : Par ε → SobolevData)
    (F : ∀ t,BundleFrame (I := I) (original t).val.2.solution.toFun)
    (planes : Par ε → Fin 2 → ℂ → Submodule ℝ E)
    (hPoint : ∀ t,moduliPoint D X x z (native t) = (e t).val.val.val)
    (hSob : ∀ t,SobolevRealization ((unaryMarkedData D X (original t).val.1).1) (S t) δ gap 4
      sourceBranes (original t).val.2.solution.toFun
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
    NativeEndGluingAcceptance D J X x z B branes 4 δ gap b := by
  subst original
  subst sourceBranes
  exact unaryNativeEndGluingAcceptance_of_sameReadFrame b hε hU e native branes δ gap
    S F planes hPoint hSob hCover hClass hParameterQuot hParameterNative

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.unaryNativeEndGluingAcceptance_of_equalReadLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.unaryNativeEndGluingAcceptance_of_equalReadLift
