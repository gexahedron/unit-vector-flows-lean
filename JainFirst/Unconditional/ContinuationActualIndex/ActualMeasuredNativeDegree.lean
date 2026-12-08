module
public import JainFirst.Pairwise.MixedStageCobordismRelativeEuclideanPhase

/-! The restored degree reads the *composite* exact native trace map.
Only coordinate functoriality is used here; the actual splice and
both of its physically normalized states are supplied by their own
certificates. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped unitInterval

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

variable {E V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The real coordinate map underlying the very same complex readout.
Its source and target need not be the same model. -/
def measuredReadoutRealEquiv (a : V ≃L[ℂ] W) : V ≃L[ℝ] W where
  toLinearEquiv := a.toLinearEquiv.restrictScalars ℝ
  continuous_toFun := a.continuous
  continuous_invFun := a.symm.continuous

/-- A real plane transported through the measured model and then the
original complex coordinate map is transported by their literal
composition, with the same reference and no new endpoint data. -/
private theorem submodule_map_measuredComplexReadout
    (e : E ≃L[ℝ] V) (a : V ≃L[ℂ] W) (P : Submodule ℝ E) :
    (P.map e.toLinearMap).map (a.toLinearMap.restrictScalars ℝ) =
      P.map (e.trans (measuredReadoutRealEquiv a)).toLinearMap :=
  (Submodule.map_comp e.toLinearMap (a.toLinearMap.restrictScalars ℝ) P).symm

variable [FiniteDimensional ℂ W]

theorem actualMeasuredRawTrace_loop_degree_eq {K : Submodule ℝ V} {L : Submodule ℝ W}
    (hK : IsComplexRealForm K) (hL : IsComplexRealForm L) (a b : V ≃L[ℂ] W)
    (e f : E ≃L[ℝ] V)
    (P Q : Bool → ℝ → Submodule ℝ E)
    (A B : Bool → ChordInterval → V ≃L[ℂ] V)
    (hA : ∀ j s, K.map ((A j (stripParameter s)).toLinearMap.restrictScalars ℝ) =
      (P j s).map e.toLinearMap)
    (hB : ∀ j s, K.map ((B j (stripParameter s)).toLinearMap.restrictScalars ℝ) =
      (Q j s).map f.toLinearMap)
    (analytic native : Path (1 : Circle) 1)
    (hAnalytic : ∀ s, analytic s = relativeComplexFramePhase A B s)
    (hNative : ∀ (s : ℝ) (E F : Bool → W ≃L[ℂ] W),
      (∀ j, L.map ((E j).toLinearMap.restrictScalars ℝ) =
        (P j s).map (e.trans (measuredReadoutRealEquiv a)).toLinearMap) →
      (∀ j, L.map ((F j).toLinearMap.restrictScalars ℝ) =
        (Q j s).map (f.trans (measuredReadoutRealEquiv b)).toLinearMap) →
      native (stripParameter s) =
        relativeComplexFramePhase (fun j _ ↦ E j) (fun j _ ↦ F j) (stripParameter s)) :
    Circle.degree analytic = Circle.degree native := by
  refine mixedStageCobordismRelativeDegree_eq_of_measuredReadouts
    hK hL a b (fun j s ↦ (P j s).map e.toLinearMap) (fun j s ↦ (Q j s).map f.toLinearMap)
    A B hA hB analytic native hAnalytic ?_
  intro s E F hE hF
  exact hNative s E F
    (fun j ↦ (hE j).trans (submodule_map_measuredComplexReadout e a (P j s)))
    (fun j ↦ (hF j).trans (submodule_map_measuredComplexReadout f b (Q j s)))

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualMeasuredRawTrace_loop_degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualMeasuredRawTrace_loop_degree_eq

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
