module

public import JainFirst.Pairwise.MixedStageCobordismRelativeBoundaryLoop
public import JainFirst.Native.StripAnalysis.StripComplexModelChange
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.Native.StripAnalysis.StripComplexFrameWinding

/-!
# The same signed phase in two independently normalized Euclidean frames

Each physical strip may have a different fixed complex model change to the
native determinant coordinates. The two constant changes of real reference
cancel on their own lower-minus-upper phase factors. The exact physical
closed loop therefore has the same degree as the analytic round-model
boundary loop whenever it reads the actual trace planes.
-/

public noncomputable section

open Function Set TauCeti
open scoped unitInterval

namespace JainFirst.Pairwise

open Floer Native.StripAnalysis
open Native.Slice.Block (denseRange_stripParameter)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- Independently changing the two fixed real forms cancels from the signed
phase even when the two complex model identifications are different. -/
theorem exists_mixedStageCobordismRelativeReadoutBases
    {L : Submodule ℝ V} {R : Submodule ℝ W}
    (hL : IsComplexRealForm L) (hR : IsComplexRealForm R)
    (a b : V ≃L[ℂ] W) (A B : Bool → I → V ≃L[ℂ] V) :
    ∃ (E F : Bool → I → W ≃L[ℂ] W),
      (∀ j s, R.map ((E j s).toLinearMap.restrictScalars ℝ) =
        (L.map ((A j s).toLinearMap.restrictScalars ℝ)).map (a.toLinearMap.restrictScalars ℝ)) ∧
      (∀ j s, R.map ((F j s).toLinearMap.restrictScalars ℝ) =
        (L.map ((B j s).toLinearMap.restrictScalars ℝ)).map (b.toLinearMap.restrictScalars ℝ)) ∧
      ∀ s, relativeComplexFramePhase E F s = relativeComplexFramePhase A B s := by
  obtain ⟨Qa, hQa⟩ := hR.exists_linearEquiv_map_eq (isComplexRealForm_map_modelEquiv a hL)
  obtain ⟨Qb, hQb⟩ := hR.exists_linearEquiv_map_eq (isComplexRealForm_map_modelEquiv b hL)
  let ca := Qa.toContinuousLinearEquiv
  let cb := Qb.toContinuousLinearEquiv
  have ha : R.map (ca.toLinearMap.restrictScalars ℝ) = L.map (a.toLinearMap.restrictScalars ℝ) := hQa
  have hb : R.map (cb.toLinearMap.restrictScalars ℝ) = L.map (b.toLinearMap.restrictScalars ℝ) := hQb
  let E (j : Bool) (s : I) := ca.trans (complexFrameConjugate a (A j s))
  let F (j : Bool) (s : I) := cb.trans (complexFrameConjugate b (B j s))
  refine ⟨E,F,?_,?_,?_⟩
  · intro j s
    exact (complexFramePlane_trans R ca (complexFrameConjugate a (A j s))).trans
      ((congrArg (fun P : Submodule ℝ W ↦ P.map
        ((complexFrameConjugate a (A j s)).toLinearMap.restrictScalars ℝ)) ha).trans
        (complexFrameConjugate_plane a (A j s) L))
  · intro j s
    exact (complexFramePlane_trans R cb (complexFrameConjugate b (B j s))).trans
      ((congrArg (fun P : Submodule ℝ W ↦ P.map
        ((complexFrameConjugate b (B j s)).toLinearMap.restrictScalars ℝ)) hb).trans
        (complexFrameConjugate_plane b (B j s) L))
  · intro s
    simp only [E, F, relativeComplexFramePhase, complexFrameSquaredPhase_trans,
      complexFrameSquaredPhase_conjugate, _root_.mul_inv_rev]
    let x := complexFrameSquaredPhase ca
    let y := complexFrameSquaredPhase cb
    let a₀ := complexFrameSquaredPhase (A false s)
    let a₁ := complexFrameSquaredPhase (A true s)
    let b₀ := complexFrameSquaredPhase (B false s)
    let b₁ := complexFrameSquaredPhase (B true s)
    change x * a₀ * (a₁⁻¹ * x⁻¹) * (b₀⁻¹ * y⁻¹) * (y * b₁) = a₀ * a₁⁻¹ * b₀⁻¹ * b₁
    calc
      _ = (x * x⁻¹) * (y⁻¹ * y) * (a₀ * a₁⁻¹ * b₀⁻¹ * b₁) := by ac_rfl
      _ = _ := by simp

/-- Two based loops give the same degree whenever the analytic loop spans
the measured planes and the native loop reads those plane phases in the
two independent exact model coordinates. Equality is checked on the
physical finite strip and extended by continuity. -/
theorem mixedStageCobordismRelativeDegree_eq_of_measuredReadouts
    {L : Submodule ℝ V} {R : Submodule ℝ W}
    (hL : IsComplexRealForm L) (hR : IsComplexRealForm R)
    (a b : V ≃L[ℂ] W) (P Q : Bool → ℝ → Submodule ℝ V)
    (A B : Bool → I → V ≃L[ℂ] V)
    (hA : ∀ j s, L.map ((A j (stripParameter s)).toLinearMap.restrictScalars ℝ) = P j s)
    (hB : ∀ j s, L.map ((B j (stripParameter s)).toLinearMap.restrictScalars ℝ) = Q j s)
    (analytic native : Path (1 : Circle) 1)
    (hAnalytic : ∀ s, analytic s = relativeComplexFramePhase A B s)
    (hNative : ∀ (s : ℝ) (E F : Bool → W ≃L[ℂ] W),
      (∀ j, R.map ((E j).toLinearMap.restrictScalars ℝ) =
        (P j s).map (a.toLinearMap.restrictScalars ℝ)) →
      (∀ j, R.map ((F j).toLinearMap.restrictScalars ℝ) =
        (Q j s).map (b.toLinearMap.restrictScalars ℝ)) →
      native (stripParameter s) =
        relativeComplexFramePhase (fun j _ ↦ E j) (fun j _ ↦ F j) (stripParameter s)) :
    Circle.degree analytic = Circle.degree native := by
  obtain ⟨E,F,hE,hF,hPhase⟩ := exists_mixedStageCobordismRelativeReadoutBases hL hR a b A B
  apply circleDegree_eq_of_dense_parameters stripParameter denseRange_stripParameter
  intro s
  rw [hAnalytic]
  refine (hPhase (stripParameter s)).symm.trans ?_
  exact (hNative s (fun j ↦ E j (stripParameter s)) (fun j ↦ F j (stripParameter s))
    (fun j ↦ (hE j (stripParameter s)).trans (congrArg
      (fun X : Submodule ℝ V ↦ X.map (a.toLinearMap.restrictScalars ℝ)) (hA j s)))
    (fun j ↦ (hF j (stripParameter s)).trans (congrArg
      (fun X : Submodule ℝ V ↦ X.map (b.toLinearMap.restrictScalars ℝ)) (hB j s)))).symm

end JainFirst.Pairwise
