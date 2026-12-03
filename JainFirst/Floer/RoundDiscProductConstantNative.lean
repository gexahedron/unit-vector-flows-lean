module

public import JainFirst.Native.CompactDiscPolynomialWeak
public import JainFirst.Native.CompactDiscTrineKernel
public import JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.Native.CompactDiscPolynomialWeak
import all JainFirst.DiscSobolev
import all JainFirst.DiscRotatingLine
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Topology.Algebra.Module.Complement

/-!
# The actual scalar zero-twist native disc completion

For the constant round equator factor, the boundary line is literally real.
Every polynomial right-hand side has a genuine smooth solution. The exact
native range is closed because the weak kernel is already in the native
completion. The native/weak equivalence is therefore onto without assuming
Sobolev density under the real boundary constraint.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 145000

/-- The actual constant real line in every source slot. -/
def roundDiscConstantPlanes : ℂ → Submodule ℝ ℂ := fun _ ↦ rotatingLine 0 1

@[simp] theorem roundDiscConstantPlanes_circle (w : Circle) :
    roundDiscConstantPlanes w = rotatingLine 0 w := by
  ext z
  simp [roundDiscConstantPlanes]

theorem roundDiscConstantPlanes_mem (z w : ℂ) :
    w ∈ roundDiscConstantPlanes z ↔ w.im = 0 := by
  change (w ∈ rotatingLine 0 1) ↔ _
  simp only [mem_rotatingLine, zpow_zero, one_mul]
  constructor
  · intro h
    have hi := congrArg Complex.im h
    simp only [conj_im] at hi
    linarith
  · intro h
    exact Complex.ext (by simp) (by simp [h])

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

local notation "P" => roundDiscConstantPlanes
local notation "W" => CompactDiscW1p (p := (q : ℝ≥0∞)) roundDiscConstantPlanes
local notation "B" => RotatingW1p hq 0
local notation "D" => rotatingDbarL hq 0
local notation "K" => closedBall (0 : ℂ) 1

/-- The exact native raw readout to the zero-twist weak boundary graph. -/
def roundDiscConstantWeakL : W →L[ℝ] B :=
  (compactDiscWeakL P).codRestrict _ (fun x ↦ by
    have h := compactDiscWeakL_mem_boundarySubmodule P hq x
    rw [show (fun w : Circle ↦ P w) = rotatingLine 0 from funext roundDiscConstantPlanes_circle] at h
    exact h)

private theorem roundDiscConstant_lift_smooth (u : B) (ξ : ℂ → ℂ) (hξ : ContDiff ℝ ∞ ξ)
    (hr : ∀ z : K, representativeL hq u.val z = ξ z) :
    ∃ x : W, roundDiscConstantWeakL hq x = u := by
  have hw (z : ℂ) (hz : z ∈ discBoundary) : ξ z ∈ P z := by
    let w : Circle := ⟨z, hz⟩
    have hb := (mem_boundarySubmodule hq id (rotatingLine 0)).1 u.property w
    change representativeL hq u.val (circleInclusion w) ∈ rotatingLine 0 w at hb
    rw [hr (circleInclusion w), ← roundDiscConstantPlanes_circle w] at hb
    exact hb
  have hv : valueL u.val =ᵐ[discMeasure] ξ := by
    filter_upwards [representativeL_ae hq u.val, ae_restrict_mem disc.isOpen.measurableSet] with z h hz
    exact (h hz).symm.trans (hr ⟨z, ball_subset_closedBall hz⟩)
  have h := compactDiscRawJetL_mem_of_smooth_representative P u.val ξ isOpen_univ
    (subset_univ _) hξ.contDiffOn hw hv
  exact ⟨⟨compactDiscRawJetL u.val, h⟩,
    Subtype.ext (compactDiscWeakL_compactDiscRawJetL P u.val h)⟩

private theorem roundDiscConstant_lift_kernel (u : B) (hu : D u = 0) :
    ∃ x : W, roundDiscConstantWeakL hq x = u := by
  obtain ⟨F, hF⟩ := rotating_kernel_polynomial hq 0 u hu
  exact roundDiscConstant_lift_smooth hq u (fun z ↦ F.eval z) ((F.differentiable.contDiff).restrict_scalars ℝ) hF

private theorem isClosed_range_roundDiscConstantDbarL :
    IsClosed (range ((D).comp (roundDiscConstantWeakL hq))) := by
  have hFred := (rotatingDbarL_isFredholm hq 0).1
  have hS := rotatingDbarL_surjective hq (k := 0) (by norm_num)
  let : CompleteSpace B := (isClosed_boundarySubmodule hq id (rotatingLine 0)).completeSpace_coe
  obtain ⟨R, hR⟩ := ((D).exists_rightInverse_iff_closedComplemented_ker ((D).isQuotientMap hS)).2
    hFred.closedComplemented_ker
  let e := roundDiscConstantWeakL hq
  let V := (RotatingW1p hq 0).subtypeL.comp R
  have hEq : range ((D).comp e) = V ⁻¹' range (compactDiscWeakL P) := by
    ext f
    constructor
    · rintro ⟨x, hx⟩
      let y : B := R f - e x
      have hy : D y = 0 := by
        change D (R f - e x) = 0
        rw [map_sub, hR, show D (e x) = f from hx, sub_self]
      obtain ⟨t, ht⟩ := roundDiscConstant_lift_kernel hq y hy
      refine ⟨x + t, ?_⟩
      change (e (x + t)).val = (R f).val
      rw [map_add, ht]
      change (e x).val + ((R f).val - (e x).val) = (R f).val
      abel
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      change D (e x) = f
      have he : e x = R f := Subtype.ext hx
      rw [he, hR]
  rw [hEq]
  exact (compactDiscWeakL_isClosedEmbedding P).isClosed_range.preimage V.continuous

private theorem roundDiscConstantDbarL_surjective : Surjective ((D).comp (roundDiscConstantWeakL hq)) := by
  have hd : Dense (range ((D).comp (roundDiscConstantWeakL hq))) := by
    apply (discPolynomialLp_denseRange (q : ℝ≥0∞) ENNReal.coe_ne_top).mono
    rintro f ⟨F, rfl⟩
    obtain ⟨u, hD, ξ, hξ, hRep⟩ := rotating_polynomial_smooth_solution hq 0 (by norm_num) F
    obtain ⟨x, hx⟩ := roundDiscConstant_lift_smooth hq u ξ hξ hRep
    exact ⟨x, by change D (roundDiscConstantWeakL hq x) = _; rwa [hx]⟩
  intro f
  have h := hd f
  rwa [(isClosed_range_roundDiscConstantDbarL hq).closure_eq] at h

private theorem roundDiscConstantWeakL_surjective : Surjective (roundDiscConstantWeakL hq) := by
  intro u
  let e := roundDiscConstantWeakL hq
  obtain ⟨x, hx⟩ := roundDiscConstantDbarL_surjective hq (D u)
  let y := u - e x
  have hy : D y = 0 := by
    change D (u - e x) = 0
    rw [map_sub, show D (e x) = D u from hx, sub_self]
  obtain ⟨t, ht⟩ := roundDiscConstant_lift_kernel hq y hy
  refine ⟨x + t, ?_⟩
  change e (x + t) = u
  rw [map_add, ht]
  dsimp only [y]; abel

private theorem roundDiscConstantRaw_mem (u : B) :
    compactDiscRawJetL u.val ∈ W := by
  apply (mem_range_compactDiscWeakL_iff P u.val).1
  obtain ⟨x, hx⟩ := roundDiscConstantWeakL_surjective hq u
  exact ⟨x, congrArg Subtype.val hx⟩

/-- The original real-line native domain is exactly the weak zero-twist
boundary graph. The inverse writes the actual three Cartesian slots. -/
def roundDiscConstantWeakEquiv : W ≃L[ℝ] B :=
  ContinuousLinearEquiv.equivOfInverse (roundDiscConstantWeakL hq)
    ((compactDiscRawJetL.comp (RotatingW1p hq 0).subtypeL).codRestrict _ (roundDiscConstantRaw_mem hq))
    (fun x ↦ Subtype.ext (compactDiscRawJetL_compactDiscWeakL P x))
    (fun u ↦ Subtype.ext (compactDiscWeakL_compactDiscRawJetL P u.val (roundDiscConstantRaw_mem hq u)))

end JainFirst.NativeInterface.V2
