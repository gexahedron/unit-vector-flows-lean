module

public import JainFirst.Native.StripAnalysis.StripUnitaryEndPathExtension
public import TauCeti.Geometry.Symplectic.AlmostComplex.Frame
public import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import all TauCeti.Geometry.Symplectic.AlmostComplex.Topology

/-!
# Canonical symplectic complex coordinates for the actual variable structure

The inverse square root of the actual compatible metric gives a coordinate
readout of any variable compatible structure in a fixed Euclidean complex
fibre. Its dependence on the structure is continuous and smooth. In particular
one does not need to replace the variable structure by the round one or
assume that a complex frame has already been extended through the strip.
-/

public noncomputable section

open Complex Filter Function InnerProductSpace Matrix Matrix.UnitaryGroup TauCeti
open scoped ContDiff Matrix.Norms.Elementwise RealInnerProductSpace Topology unitInterval

namespace JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Square" => I × I

local instance canonicalComplexRealInnerProduct (n : ℕ) : InnerProductSpace ℝ (H n) :=
  InnerProductSpace.rclikeToReal ℂ (H n)

/-- The canonical actual-to-standard complex coordinate readout. Its inverse
is the positive inverse-square-root metric transport of the actual structure. -/
def stripCanonicalCompatibleCoordinates {n : ℕ} (form : SymplecticForm (H n))
    (J : AlmostComplexStructure (H n)) (h : form.Compatible J) : H n ≃L[ℝ] H n :=
  h.unitaryFrameEquiv.symm

private theorem euclidean_compatible_metric {n : ℕ} (form : SymplecticForm (H n))
    (hσ : ∀ x y, (inner ℂ x y).im = form x y) (x y : H n) :
    form x (AlmostComplexStructure.ofComplexModule (H n) y) = ⟪x, y⟫ := by
  change form x (AlmostComplexStructure.ofComplexModule (H n) y) = (inner ℂ x y).re
  rw [← hσ, AlmostComplexStructure.ofComplexModule_apply, inner_smul_right, Complex.mul_im]
  simp

/-- The canonical readout intertwines the actual compatible structure with `i`. -/
theorem stripCanonicalCompatibleCoordinates_intertwines {n : ℕ}
    (form : SymplecticForm (H n)) (hσ : ∀ x y, (inner ℂ x y).im = form x y)
    (J : AlmostComplexStructure (H n)) (h : form.Compatible J) (v : H n) :
    stripCanonicalCompatibleCoordinates form J h (J v) =
      Complex.I • stripCanonicalCompatibleCoordinates form J h v := by
  apply h.unitaryFrameEquiv.injective
  change h.unitaryFrameEquiv (h.unitaryFrameEquiv.symm (J v)) =
    h.unitaryFrameEquiv (Complex.I • h.unitaryFrameEquiv.symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have hf := h.apply_unitaryFrame (euclidean_compatible_metric form hσ) (h.unitaryFrameEquiv.symm v)
  rw [h.unitaryFrame_unitaryFrameEquiv_symm_apply,
    AlmostComplexStructure.ofComplexModule_apply] at hf
  simpa only [SymplecticForm.Compatible.unitaryFrameEquiv_apply] using hf

/-- The readout is genuinely symplectic; compatibility normalization does not
turn the actual Lagrangian boundary conditions into unrelated real planes. -/
theorem stripCanonicalCompatibleCoordinates_area {n : ℕ}
    (form : SymplecticForm (H n)) (hσ : ∀ x y, (inner ℂ x y).im = form x y)
    (J : AlmostComplexStructure (H n)) (h : form.Compatible J) (v w : H n) :
    (inner ℂ (stripCanonicalCompatibleCoordinates form J h v)
      (stripCanonicalCompatibleCoordinates form J h w)).im = form v w := by
  have hf := h.apply_unitaryFrame_unitaryFrame (euclidean_compatible_metric form hσ)
    (h.unitaryFrameEquiv.symm v) (h.unitaryFrameEquiv.symm w)
  rw [h.unitaryFrame_unitaryFrameEquiv_symm_apply,
    h.unitaryFrame_unitaryFrameEquiv_symm_apply] at hf
  exact (hσ _ _).trans hf.symm

private theorem stripCanonicalCompatibleCoordinates_coe {n : ℕ}
    (form : SymplecticForm (H n)) (J : AlmostComplexStructure (H n)) (h : form.Compatible J) :
    (stripCanonicalCompatibleCoordinates form J h : H n →L[ℝ] H n) =
      (form.unitaryFrame J).inverse := by
  rw [← h.coe_unitaryFrameEquiv, ContinuousLinearMap.inverse_equiv]
  rfl

/-- The canonical forward frames are continuous over any topological base,
including the compactified strip with its actual limiting endpoint data. -/
theorem continuous_stripCompatible_unitaryFrame {X : Type*} [TopologicalSpace X] {n : ℕ}
    (form : SymplecticForm (H n)) (J : X → AlmostComplexStructure (H n))
    (hJ : Continuous fun x ↦ (J x).toLinearMap.toContinuousLinearMap)
    (h : ∀ x, form.Compatible (J x)) :
    Continuous fun x ↦ form.unitaryFrame (J x) := by
  have hMetric : Continuous fun x ↦ (form.associatedBilinForm (J x)).toContinuousBilinearMap := by
    have hc := (((ContinuousLinearMap.compL ℝ (H n) (H n) ℝ).flip.continuous.comp hJ).clm_comp
      (continuous_const (y := form.toBilinForm.toContinuousBilinearMap)))
    exact hc.congr fun x ↦ (form.toContinuousBilinearMap_associatedBilinForm (J x)).symm
  have hc := (ContinuousLinearMap.contDiffOn_metricChangeTransport (E := H n) (n := 0)).continuousOn.comp_continuous
    hMetric (fun x ↦ (h x).isStrictlyPositive_continuousLinearMapOfBilin)
  refine hc.congr fun x ↦ ?_
  exact SymplecticForm.unitaryFrame_def.symm

/-- The actual-to-standard complex readout extends continuously over the
whole compactified parameter space, with no assumed extension witness. -/
theorem continuous_stripCanonicalCompatibleCoordinates {X : Type*} [TopologicalSpace X] {n : ℕ}
    (form : SymplecticForm (H n)) (J : X → AlmostComplexStructure (H n))
    (hJ : Continuous fun x ↦ (J x).toLinearMap.toContinuousLinearMap)
    (h : ∀ x, form.Compatible (J x)) :
    Continuous fun x ↦ (stripCanonicalCompatibleCoordinates form (J x) (h x) : H n →L[ℝ] H n) := by
  have hF := continuous_stripCompatible_unitaryFrame form J hJ h
  have hI : Continuous fun x ↦ (form.unitaryFrame (J x)).inverse := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hi : ContinuousAt (fun A : H n →L[ℝ] H n ↦ A.inverse) (form.unitaryFrame (J x)) :=
      ((contDiffAt_id : ContDiffAt ℝ 1 id (form.unitaryFrame (J x))).clm_inverse
        (h x).isInvertible_unitaryFrame).continuousAt
    exact hi.comp (f := fun q : X ↦ form.unitaryFrame (J q)) (x := x)
      (hF.continuousAt (x := x))
  exact hI.congr fun x ↦ (stripCanonicalCompatibleCoordinates_coe form (J x) (h x)).symm

/-- Smooth actual coefficients produce smooth symplectic complex readouts. -/
theorem contDiff_stripCanonicalCompatibleCoordinates {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {k : ℕ∞ω}
    (form : SymplecticForm (H n)) (J : X → AlmostComplexStructure (H n))
    (hJ : ContDiff ℝ k fun x ↦ (J x).toLinearMap.toContinuousLinearMap)
    (h : ∀ x, form.Compatible (J x)) :
    ContDiff ℝ k fun x ↦ (stripCanonicalCompatibleCoordinates form (J x) (h x) : H n →L[ℝ] H n) := by
  have hF := hJ.unitaryFrame h
  have hI : ContDiff ℝ k fun x ↦ (form.unitaryFrame (J x)).inverse :=
    contDiff_iff_contDiffAt.mpr fun x ↦ hF.contDiffAt.clm_inverse (h x).isInvertible_unitaryFrame
  exact contDiffOn_univ.1 (hI.contDiffOn.congr fun x _ ↦
    stripCanonicalCompatibleCoordinates_coe form (J x) (h x))

/-- A unitary matrix, regarded as the same bounded real-linear equivalence. -/
abbrev stripUnitaryRealEquiv {n : ℕ} (W : U n) : H n ≃L[ℝ] H n :=
  (UnitaryGroup.toLinearIsometryEquiv W).toContinuousLinearEquiv.restrictScalars ℝ

/-- The actual real-linear action of a unitary family is continuous. -/
theorem continuous_stripUnitaryRealEquiv {X : Type*} [TopologicalSpace X] {n : ℕ}
    (W : C(X, U n)) : Continuous fun x ↦ (stripUnitaryRealEquiv (W x) : H n →L[ℝ] H n) := by
  exact (ContinuousLinearMap.restrictScalarsIsometry ℂ (H n) (H n) ℝ ℝ).continuous.comp
    (UnitaryGroup.continuous_toLinearIsometryEquiv.comp W.continuous)

/-- Prescribed complex symplectic readouts on both full end faces extend
through the actual variable compatible structure. The extension, its complex
intertwining and its symplecticity are constructed, rather than hypotheses. -/
theorem exists_stripCompatible_endFrame_extension {n : ℕ}
    (form : SymplecticForm (H n)) (hσ : ∀ x y, (inner ℂ x y).im = form x y)
    (J : Square → AlmostComplexStructure (H n))
    (hJ : Continuous fun q ↦ (J q).toLinearMap.toContinuousLinearMap)
    (h : ∀ q, form.Compatible (J q))
    (E : Bool → I → H n ≃L[ℝ] H n)
    (hE : ∀ d, Continuous fun t ↦ (E d t : H n →L[ℝ] H n))
    (hEI : ∀ (d : Bool) t v, E d t (J (if d then 1 else 0, t) v) = Complex.I • E d t v)
    (hEσ : ∀ d t v w, (inner ℂ (E d t v) (E d t w)).im = form v w) :
    ∃ F : Square → H n ≃L[ℝ] H n,
      Continuous (fun q ↦ (F q : H n →L[ℝ] H n)) ∧
      (∀ q v, F q (J q v) = Complex.I • F q v) ∧
      (∀ q v w, (inner ℂ (F q v) (F q w)).im = form v w) ∧
      ∀ (d : Bool) t, F (if d then 1 else 0, t) = E d t := by
  classical
  let B (q : Square) := stripCanonicalCompatibleCoordinates form (J q) (h q)
  have hB : Continuous fun q ↦ (B q : H n →L[ℝ] H n) :=
    continuous_stripCanonicalCompatibleCoordinates form J hJ h
  have hBi : Continuous fun q ↦ ((B q).symm : H n →L[ℝ] H n) := by
    refine (continuous_stripCompatible_unitaryFrame form J hJ h).congr fun q ↦ ?_
    exact (h q).coe_unitaryFrameEquiv.symm
  have hBI (q : Square) (v : H n) : B q (J q v) = Complex.I • B q v :=
    stripCanonicalCompatibleCoordinates_intertwines form hσ (J q) (h q) v
  have hBσ (q : Square) (v w : H n) : (inner ℂ (B q v) (B q w)).im = form v w :=
    stripCanonicalCompatibleCoordinates_area form hσ (J q) (h q) v w
  have hBiI (q : Square) (v : H n) : (B q).symm (Complex.I • v) = J q ((B q).symm v) := by
    apply (B q).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, hBI, ContinuousLinearEquiv.apply_symm_apply]
  let C (d : Bool) (t : I) := (B (if d then 1 else 0, t)).symm.trans (E d t)
  have hC (d : Bool) : Continuous fun t ↦ (C d t : H n →L[ℝ] H n) :=
    (hE d).clm_comp (hBi.comp (continuous_const.prodMk continuous_id))
  have hCI (d : Bool) (t : I) (v : H n) : C d t (Complex.I • v) = Complex.I • C d t v := by
    change E d t ((B _).symm (Complex.I • v)) = Complex.I • E d t ((B _).symm v)
    rw [hBiI, hEI]
  have hCσ (d : Bool) (t : I) (v w : H n) :
      (inner ℂ (C d t v) (C d t w)).im = (inner ℂ v w).im := by
    change (inner ℂ (E d t ((B _).symm v)) (E d t ((B _).symm w))).im = _
    rw [hEσ, ← hBσ (if d then 1 else 0, t), ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  choose W hW using fun d t ↦ exists_stripUnitary_of_complex_symplectic_equiv
    (C d t) (hCI d t) (hCσ d t)
  let Wc (d : Bool) : C(I, U n) :=
    ⟨W d, continuous_stripUnitary_of_action (W d) (C d) (hC d) (hW d)⟩
  obtain ⟨G, hGL, hGR⟩ := exists_stripUnitary_endPath_extension (Wc false) (Wc true)
  let F (q : Square) := (B q).trans (stripUnitaryRealEquiv (G q))
  have hF : Continuous fun q ↦ (F q : H n →L[ℝ] H n) :=
    (continuous_stripUnitaryRealEquiv G).clm_comp hB
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · intro q v
    change UnitaryGroup.toLinearIsometryEquiv (G q) (B q (J q v)) =
      Complex.I • UnitaryGroup.toLinearIsometryEquiv (G q) (B q v)
    rw [hBI, map_smul]
  · intro q v w
    change (inner ℂ (UnitaryGroup.toLinearIsometryEquiv (G q) (B q v))
      (UnitaryGroup.toLinearIsometryEquiv (G q) (B q w))).im = form v w
    rw [(UnitaryGroup.toLinearIsometryEquiv (G q)).inner_map_map]
    exact hBσ q v w
  · intro d t
    have hG : G (if d then 1 else 0, t) = W d t := by
      cases d
      · exact hGL t
      · exact hGR t
    apply DFunLike.ext
    intro v
    change UnitaryGroup.toLinearIsometryEquiv (G (if d then 1 else 0, t))
      (B (if d then 1 else 0, t) v) = E d t v
    rw [hG, hW]
    change E d t ((B _).symm (B _ v)) = E d t v
    rw [ContinuousLinearEquiv.symm_apply_apply]

end JainFirst.Native.StripAnalysis
