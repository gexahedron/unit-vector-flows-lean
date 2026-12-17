module

public import JainFirst.Unconditional.ContinuationActualIndex.SplicedShear
public import JainFirst.Pairwise.TrineSpatialSectionPlateauBounds
public import JainFirst.Native.StripAnalysis.FibreGaugeIndex
import all JainFirst.Unconditional.ContinuationActualIndex.SplicedShear

/-! The frozen-chord shear is an actual bounded invertible transport
of all first-jet slots and both original moving trace planes. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer JainFirst.Pairwise.TrineAmbient Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3200000

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)

variable {D : Type} [Fintype D]

local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Planes" => (Bool → ℝ → Submodule ℝ Fibre)
local notation "Endo" => (Fibre →L[ℝ] Fibre)
local notation "edge" i => (ite (i = true) (1 : ℝ) 0)
local notation "tail" b => (ite (b = true) (atBot : Filter ℝ) atTop)

private def indexNilpotent : Endo :=
  ((Complex.reCLM.smulRight Complex.I).prodMap (0 : (R² × R²) →L[ℝ] (R² × R²))).prodMap
    (0 : (D → R²) →L[ℝ] (D → R²))

omit [Fintype D] in
private theorem continuationIndexFibreShear_eq_nilpotent (a : ℝ) :
    continuationIndexFibreShear (D := D) a = ContinuousLinearMap.id ℝ Fibre + a • indexNilpotent := by
  apply ContinuousLinearMap.ext
  intro x
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · simp [continuationIndexFibreShear, indexNilpotent]
  · simp [continuationIndexFibreShear,indexNilpotent]

theorem contDiff_continuationIndexFibreShear :
    ContDiff ℝ ∞ (continuationIndexFibreShear (D := D)) := by
  have he : continuationIndexFibreShear (D := D) =
      (fun a : ℝ ↦ ContinuousLinearMap.id ℝ Fibre + a • indexNilpotent) :=
    funext continuationIndexFibreShear_eq_nilpotent
  rw [he]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

/-- The normalized moving fibre change is smooth on the actual real source. -/
theorem contDiff_continuationIndexSplicedShear (a b : ℝ) :
    ContDiff ℝ ∞ (continuationIndexSplicedShear (D := D) a b) := by
  have hc : ContDiff ℝ ∞ (fun z : Point ↦ Real.smoothTransition z.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact contDiff_continuationIndexFibreShear.comp
    (contDiff_snd.mul (((contDiff_const.sub hc).mul contDiff_const).add (hc.mul contDiff_const)))

/-- All jet bounds hold on the native completed source, not on a narrower
core of t-independent sections. -/
theorem continuationIndexSplicedShear_memLp (a b : ℝ) :
    MemLp (continuationIndexSplicedShear (D := D) a b) ∞ μ ∧
      MemLp (stripFibreJetField (continuationIndexSplicedShear (D := D) a b)) ∞ μ := by
  let E (out : Bool) (t : ℝ) := continuationIndexFibreShear (D := D) (t * (if out then a else b))
  have hS : ContDiff ℝ 1 (continuationIndexFibreShear (D := D)) :=
    (contDiff_continuationIndexFibreShear (D := D)).of_le (by simp)
  have hE (out : Bool) : ContDiff ℝ 1 (E out) :=
    hS.comp (contDiff_id.mul contDiff_const)
  have hSp : ContDiffOn ℝ 1 (continuationIndexSplicedShear (D := D) a b) closedStrip :=
    ((contDiff_continuationIndexSplicedShear (D := D) a b).of_le (by simp)).contDiffOn
  apply trineSpatial_plateau_memLp _ hSp E hE
  intro out
  cases out
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    intro t _
    simp [continuationIndexSplicedShear, E, Real.smoothTransition.one_of_one_le hs]
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    intro t _
    simp [continuationIndexSplicedShear, E, Real.smoothTransition.zero_of_nonpos hs]

omit [Fintype D] in
/-- The negative splice is the exact pointwise inverse of the same splice. -/
theorem continuationIndexSplicedShear_inverse (a b : ℝ) (z : Point) (x : Fibre) :
    continuationIndexSplicedShear (-a) (-b) z (continuationIndexSplicedShear a b z x) = x := by
  let c := z.2 * ((1 - Real.smoothTransition z.1) * a + Real.smoothTransition z.1 * b)
  have h : z.2 * ((1 - Real.smoothTransition z.1) * (-a) + Real.smoothTransition z.1 * (-b)) = -c := by
    dsimp only [c]
    ring
  simpa only [continuationIndexSplicedShear, h, c] using continuationIndexFibreShear_inverse c x

/-- The same elementary shear as an actual invertible map on the full fibre. -/
def continuationIndexFibreShearEquiv (a : ℝ) : Fibre ≃L[ℝ] Fibre :=
  ContinuousLinearEquiv.equivOfInverse (continuationIndexFibreShear a) (continuationIndexFibreShear (-a))
    (continuationIndexFibreShear_inverse a)
    (fun x ↦ by simpa only [neg_neg] using continuationIndexFibreShear_inverse (-a) x)

omit [Fintype D] in
/-- The continuous-linear forward map retains the literal original shear. -/
@[simp] theorem continuationIndexFibreShearEquiv_toContinuousLinearMap (a : ℝ) :
    (continuationIndexFibreShearEquiv (D := D) a).toContinuousLinearMap =
      continuationIndexFibreShear a := rfl

omit [Fintype D] in
/-- The negative physical shear is exactly the inverse continuous-linear
map, on the same whole state fibre. -/
@[simp] theorem continuationIndexFibreShearEquiv_symm_toContinuousLinearMap (a : ℝ) :
    (continuationIndexFibreShearEquiv (D := D) a).symm.toContinuousLinearMap =
      continuationIndexFibreShear (-a) := rfl

/-- The same actual trace planes read in the normalized shear coordinates. -/
def continuationIndexNormalizedPlanes (P : Planes) (a b : ℝ) : Planes :=
  fun i s ↦ (P i s).comap (continuationIndexSplicedShear a b (s,edge i)).toLinearMap

omit [Fintype D] in
/-- At the true lower physical boundary the complementary shear is the
identity; in particular the original lower trace is not replaced. -/
theorem continuationIndexNormalizedPlanes_lower
    (P : Planes) (a b s : ℝ) :
    continuationIndexNormalizedPlanes P a b false s = P false s := by
  ext x
  change (continuationIndexSplicedShear a b (s,0) x ∈ P false s) ↔ x ∈ P false s
  have h : continuationIndexSplicedShear a b (s,0) x = x := by
    simp [continuationIndexSplicedShear,continuationIndexFibreShear]
  rw [h]

/-- The original completed source and equation target use this literal
invertible shear; the A map goes into the original moving boundary planes. -/
theorem exists_continuationIndexSplicedShear_fibreMaps (P : Planes) (a b : ℝ) :
    let Q := continuationIndexNormalizedPlanes P a b
    ∃ (A : StripFibreMap Q P) (B : StripFibreMap P Q),
      A.toFun = continuationIndexSplicedShear a b ∧
      B.toFun = continuationIndexSplicedShear (-a) (-b) ∧
      (∀ z x, B.toFun z (A.toFun z x) = x) ∧
      (∀ z x, A.toFun z (B.toFun z x) = x) := by
  dsimp only
  have hForward (z : Point) (x : Fibre) :
      continuationIndexSplicedShear a b z (continuationIndexSplicedShear (-a) (-b) z x) = x := by
    simpa only [neg_neg] using continuationIndexSplicedShear_inverse (-a) (-b) z x
  have hA := continuationIndexSplicedShear_memLp (D := D) a b
  have hB := continuationIndexSplicedShear_memLp (D := D) (-a) (-b)
  refine ⟨{
    toFun := continuationIndexSplicedShear a b
    smooth := (contDiff_continuationIndexSplicedShear a b).contDiffOn
    jetBound := hA.2
    valueBound := hA.1
    mapsPlanes := fun s ↦ ⟨fun _ hv ↦ hv, fun _ hv ↦ hv⟩
  }, {
    toFun := continuationIndexSplicedShear (-a) (-b)
    smooth := (contDiff_continuationIndexSplicedShear (-a) (-b)).contDiffOn
    jetBound := hB.2
    valueBound := hB.1
    mapsPlanes := ?_
  },rfl,rfl, continuationIndexSplicedShear_inverse a b,hForward⟩
  intro s
  constructor
  · intro v hv
    change continuationIndexSplicedShear a b (s,0)
      (continuationIndexSplicedShear (-a) (-b) (s,0) v) ∈ P false s
    rwa [hForward]
  · intro v hv
    change continuationIndexSplicedShear a b (s,1)
      (continuationIndexSplicedShear (-a) (-b) (s,1) v) ∈ P true s
    rwa [hForward]

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_continuationIndexSplicedShear_fibreMaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_continuationIndexSplicedShear_fibreMaps
