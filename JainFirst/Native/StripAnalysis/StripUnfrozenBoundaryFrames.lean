module

public import JainFirst.Native.StripAnalysis.StripPlateauCompactification
public import JainFirst.Native.StripAnalysis.StripComplexFrameWinding
public import JainFirst.Native.StripAnalysis.StripUnitaryPairAxialIndex
import all JainFirst.Floer.Strip
import all TauCeti.LinearAlgebra.TotallyReal.Euclidean

/-!
# Actual unfrozen boundary frames on the native compactification

A plateau unitary frame of the frozen planes and the actual complex freezing
gauge determine a continuous complex frame of the original planes. The inverse
gauge extends over the whole square and is the identity on both end faces.
-/

@[expose] public noncomputable section

open Complex Function Matrix Matrix.UnitaryGroup Set TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology unitInterval

namespace JainFirst.Native.StripAnalysis

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Pt" => ℝ × ℝ
local notation "edge" b:max => (if b then (1 : I) else 0)

/-- A unitary matrix, read as the same actual complex frame. -/
abbrev stripUnitaryComplexFrame {n : ℕ} (A : U n) : H n ≃L[ℂ] H n :=
  (UnitaryGroup.toLinearIsometryEquiv A).toContinuousLinearEquiv

/-- Its complex squared phase is its ordinary squared determinant. -/
theorem complexFrameSquaredPhase_stripUnitary {n : ℕ} (A : U n) :
    complexFrameSquaredPhase (stripUnitaryComplexFrame A) = detCircle A ^ 2 := by
  have h : (stripUnitaryComplexFrame A).normalizedDet = detCircle A := by
    apply Circle.ext
    rw [ContinuousLinearEquiv.coe_normalizedDet, coe_detCircle]
    change LinearMap.det (UnitaryGroup.toLinearIsometryEquiv A).toLinearIsometry.toLinearMap /
      (‖LinearMap.det (UnitaryGroup.toLinearIsometryEquiv A).toLinearIsometry.toLinearMap‖ : ℂ) = _
    rw [UnitaryGroup.det_toLinearIsometryEquiv]
    have hn : ‖(A : Mat n).det‖ = 1 := CStarRing.norm_of_mem_unitary (det_of_mem_unitary A.property)
    simp [hn]
  exact congrArg (fun z : Circle ↦ z ^ 2) h

/-- The frame spans precisely the original matrix's real-image plane. -/
theorem realSubspace_map_stripUnitaryComplexFrame {n : ℕ} (A : U n) :
    (realSubspace (Fin n)).map
      ((stripUnitaryComplexFrame A).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      (A : Mat n).realImage := by
  unfold Matrix.realImage
  congr 1
  apply LinearMap.ext
  intro x
  simp [stripUnitaryComplexFrame, UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanCLM_apply, toLpLin_apply]

/-- A continuously varying complex equivalence has continuously varying
inverse, in the operator norm. -/
theorem continuous_stripComplexFrame_symm {V X : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] [TopologicalSpace X]
    (G : X → V ≃L[ℂ] V) (hG : Continuous fun q ↦ (G q : V →L[ℂ] V)) :
    Continuous fun q ↦ ((G q).symm : V →L[ℂ] V) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  have h : ContinuousAt (fun q : X ↦ (G q : V →L[ℂ] V).inverse) q :=
    (contDiffAt_map_inverse (𝕜 := ℂ) (n := ∞) (G q)).continuousAt.comp
      (f := fun q : X ↦ (G q : V →L[ℂ] V)) (x := q) (hG.continuousAt (x := q))
  simpa only [ContinuousLinearMap.inverse_equiv] using h

/-- Undo the actual freezing gauge in the actual plateau frames. The resulting
complex frames extend over the native compactified axis and span the original
moving boundary planes, without any further choice of real basis. -/
theorem exists_unfrozen_stripBoundaryFrames {n : ℕ}
    (P : Bool → ℝ → Submodule ℝ (H n))
    (A : Pt → H n →L[ℝ] H n) (hA : Continuous A)
    (hInv : ∀ z, (A z).IsInvertible)
    (hJ : ∀ z x, A z (Complex.I • x) = Complex.I • A z x)
    {κ N : ℝ} (hκ : 0 < κ)
    (hNear : ∀ z ∈ closedStrip, ‖A z - 1‖ ≤ N * Real.exp (-κ * |z.1|))
    (F : Bool → ℝ → U n) (hF : ∀ b, Continuous (F b))
    (hFP : ∀ b s, (F b s : Mat n).realImage =
      (P b s).map (A (s, if b then 1 else 0)).toLinearMap)
    (W : Bool → Bool → U n) (R : ℝ)
    (hTail : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → F b s = W b d) :
    ∃ (G : I × I → H n ≃L[ℂ] H n) (B : Bool → C(I, U n))
      (E : Bool → I → H n ≃L[ℂ] H n),
      Continuous (fun q ↦ (G q : H n →L[ℂ] H n)) ∧
      (∀ s : ℝ, ∀ t : I, ∀ x, G (stripParameter s, t) x = A (s, (t : ℝ)) x) ∧
      (∀ t, G (0, t) = ContinuousLinearEquiv.refl ℂ (H n)) ∧
      (∀ t, G (1, t) = ContinuousLinearEquiv.refl ℂ (H n)) ∧
      (∀ b s, B b (stripParameter s) = F b s) ∧
      (∀ b, B b 0 = W b false) ∧ (∀ b, B b 1 = W b true) ∧
      (∀ b t, E b t = (stripUnitaryComplexFrame (B b t)).trans (G (t, edge b)).symm) ∧
      (∀ b, Continuous fun t ↦ (E b t : H n →L[ℂ] H n)) ∧
      (∀ b s, (realSubspace (Fin n)).map
        ((E b (stripParameter s)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P b s) ∧
      (∀ b, E b 0 = stripUnitaryComplexFrame (W b false)) ∧
      (∀ b, E b 1 = stripUnitaryComplexFrame (W b true)) := by
  obtain ⟨G, hG, hGs, hGL, hGR⟩ := exists_stripComplexGaugeCompactification A hA.continuousOn
    (fun z _ ↦ hInv z) (fun z _ ↦ hJ z) hκ hNear
  classical
  choose B hBs hBL hBR using fun b : Bool ↦ exists_stripPlateauCompactification
    (F b) (hF b) (W b false) (W b true) R (hTail b false) (hTail b true)
  let E (b : Bool) (t : I) := (stripUnitaryComplexFrame (B b t)).trans (G (t, edge b)).symm
  have hGi : Continuous fun q ↦ ((G q).symm : H n →L[ℂ] H n) :=
    continuous_stripComplexFrame_symm G hG
  have hEc (b : Bool) : Continuous fun t ↦ (E b t : H n →L[ℂ] H n) :=
    (hGi.comp (continuous_id.prodMk continuous_const)).clm_comp
      (UnitaryGroup.continuous_toLinearIsometryEquiv.comp (B b).continuous)
  have hGs' (b : Bool) (s : ℝ) (x : H n) :
      G (stripParameter s, edge b) x = A (s, if b then 1 else 0) x := by
    cases b
    · exact hGs s 0 x
    · exact hGs s 1 x
  refine ⟨G, B, E, hG, hGs, hGL, hGR, hBs, hBL, hBR, fun _ _ ↦ rfl, hEc, ?_, ?_, ?_⟩
  · intro b s
    rw [show E b (stripParameter s) =
      (stripUnitaryComplexFrame (B b (stripParameter s))).trans (G (stripParameter s, edge b)).symm from rfl,
      complexFramePlane_trans, realSubspace_map_stripUnitaryComplexFrame, hBs, hFP,
      ← Submodule.map_comp]
    have hId :
        ((G (stripParameter s, edge b)).symm.toLinearEquiv.toLinearMap.restrictScalars ℝ).comp
          (A (s, if b then 1 else 0)).toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro x
      change (G (stripParameter s, edge b)).symm (A (s, if b then 1 else 0) x) = x
      rw [← hGs' b s x, ContinuousLinearEquiv.symm_apply_apply]
    rw [hId, Submodule.map_id]
  · intro b
    change (stripUnitaryComplexFrame (B b chordStart)).trans (G (chordStart, edge b)).symm = _
    rw [hBL, hGL]
    rfl
  · intro b
    change (stripUnitaryComplexFrame (B b chordFinish)).trans (G (chordFinish, edge b)).symm = _
    rw [hBR, hGR]
    rfl

/-- A common axial change of ambient complex frame cancels exactly between
its lower and upper boundary phases. -/
theorem relativeComplexFramePhase_left_axialFrame {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A B : Bool → I → V ≃L[ℂ] V) (C : I → V ≃L[ℂ] V) :
    relativeComplexFramePhase (fun b t ↦ (A b t).trans (C t)) B =
      relativeComplexFramePhase A B := by
  funext t
  simp [relativeComplexFramePhase, complexFrameSquaredPhase_trans,
    mul_comm, mul_left_comm, mul_assoc]

end JainFirst.Native.StripAnalysis
