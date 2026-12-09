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
# Genuine native completion for the moving spherical hemisphere

The rotating line is the actual index-two boundary line. The proof uses
closed range and polynomial right-hand sides and identifies the inverse
with the literal original Cartesian raw-jet writer. It neither replaces
the closed native domain with a weak Sobolev definition nor assumes
density of weak boundary-compatible smooth vectors.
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

/-- The selected moving hemisphere has the rotating line of twist two
on the boundary. The declared planes off the boundary are immaterial. -/
def roundTorusMovingHemisphereDiscScalarPlanes (z : ℂ) : Submodule ℝ ℂ := by
  classical
  exact if hz : z ∈ discBoundary then rotatingLine 2 ⟨z, hz⟩ else ⊥

@[simp] theorem roundTorusMovingHemisphereDiscScalarPlanes_circle (w : Circle) :
    roundTorusMovingHemisphereDiscScalarPlanes w = rotatingLine 2 w := by
  have hw : (w : ℂ) ∈ discBoundary := w.property
  classical
  rw [roundTorusMovingHemisphereDiscScalarPlanes, dite_eq_left hw]
  exact congrArg (rotatingLine 2) (Subtype.ext rfl)

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

local notation "P" => roundTorusMovingHemisphereDiscScalarPlanes
local notation "W" => CompactDiscW1p (p := (q : ℝ≥0∞)) roundTorusMovingHemisphereDiscScalarPlanes
local notation "B" => RotatingW1p hq 2
local notation "D" => rotatingDbarL hq 2
local notation "K" => closedBall (0 : ℂ) 1

/-- The exact native raw readout to the twist-two weak boundary graph. -/
def roundTorusMovingHemisphereDiscScalarWeakL : W →L[ℝ] B :=
  (compactDiscWeakL P).codRestrict _ (fun x ↦ by
    have h := compactDiscWeakL_mem_boundarySubmodule P hq x
    rw [show (fun w : Circle ↦ P w) = rotatingLine 2 from funext roundTorusMovingHemisphereDiscScalarPlanes_circle] at h
    exact h)

private theorem roundTorusMovingHemisphereDiscScalar_lift_smooth (u : B) (ξ : ℂ → ℂ) (hξ : ContDiff ℝ ∞ ξ)
    (hr : ∀ z : K, representativeL hq u.val z = ξ z) :
    ∃ x : W, roundTorusMovingHemisphereDiscScalarWeakL hq x = u := by
  have hw (z : ℂ) (hz : z ∈ discBoundary) : ξ z ∈ P z := by
    let w : Circle := ⟨z, hz⟩
    have hb := (mem_boundarySubmodule hq id (rotatingLine 2)).1 u.property w
    change representativeL hq u.val (circleInclusion w) ∈ rotatingLine 2 w at hb
    rw [hr (circleInclusion w), ← roundTorusMovingHemisphereDiscScalarPlanes_circle w] at hb
    exact hb
  have hv : valueL u.val =ᵐ[discMeasure] ξ := by
    filter_upwards [representativeL_ae hq u.val, ae_restrict_mem disc.isOpen.measurableSet] with z h hz
    exact (h hz).symm.trans (hr ⟨z, ball_subset_closedBall hz⟩)
  have h := compactDiscRawJetL_mem_of_smooth_representative P u.val ξ isOpen_univ
    (subset_univ _) hξ.contDiffOn hw hv
  exact ⟨⟨compactDiscRawJetL u.val, h⟩,
    Subtype.ext (compactDiscWeakL_compactDiscRawJetL P u.val h)⟩

private theorem roundTorusMovingHemisphereDiscScalar_lift_kernel (u : B) (hu : D u = 0) :
    ∃ x : W, roundTorusMovingHemisphereDiscScalarWeakL hq x = u := by
  obtain ⟨F, hF⟩ := rotating_kernel_polynomial hq 2 u hu
  exact roundTorusMovingHemisphereDiscScalar_lift_smooth hq u (fun z ↦ F.eval z) ((F.differentiable.contDiff).restrict_scalars ℝ) hF

private theorem isClosed_range_roundTorusMovingHemisphereDiscScalarDbarL :
    IsClosed (range ((D).comp (roundTorusMovingHemisphereDiscScalarWeakL hq))) := by
  have hFred := (rotatingDbarL_isFredholm hq 2).1
  have hS := rotatingDbarL_surjective hq (k := 2) (by norm_num)
  let : CompleteSpace B := (isClosed_boundarySubmodule hq id (rotatingLine 2)).completeSpace_coe
  obtain ⟨R, hR⟩ := ((D).exists_rightInverse_iff_closedComplemented_ker ((D).isQuotientMap hS)).2
    hFred.closedComplemented_ker
  let e := roundTorusMovingHemisphereDiscScalarWeakL hq
  let V := (RotatingW1p hq 2).subtypeL.comp R
  have hEq : range ((D).comp e) = V ⁻¹' range (compactDiscWeakL P) := by
    ext f
    constructor
    · rintro ⟨x, hx⟩
      let y : B := R f - e x
      have hy : D y = 0 := by
        change D (R f - e x) = 0
        rw [map_sub, hR, show D (e x) = f from hx, sub_self]
      obtain ⟨t, ht⟩ := roundTorusMovingHemisphereDiscScalar_lift_kernel hq y hy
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

private theorem roundTorusMovingHemisphereDiscScalarDbarL_surjective : Surjective ((D).comp (roundTorusMovingHemisphereDiscScalarWeakL hq)) := by
  have hd : Dense (range ((D).comp (roundTorusMovingHemisphereDiscScalarWeakL hq))) := by
    apply (discPolynomialLp_denseRange (q : ℝ≥0∞) ENNReal.coe_ne_top).mono
    rintro f ⟨F, rfl⟩
    obtain ⟨u, hD, ξ, hξ, hRep⟩ := rotating_polynomial_smooth_solution hq 2 (by norm_num) F
    obtain ⟨x, hx⟩ := roundTorusMovingHemisphereDiscScalar_lift_smooth hq u ξ hξ hRep
    exact ⟨x, by change D (roundTorusMovingHemisphereDiscScalarWeakL hq x) = _; rwa [hx]⟩
  intro f
  have h := hd f
  rwa [(isClosed_range_roundTorusMovingHemisphereDiscScalarDbarL hq).closure_eq] at h

private theorem roundTorusMovingHemisphereDiscScalarWeakL_surjective : Surjective (roundTorusMovingHemisphereDiscScalarWeakL hq) := by
  intro u
  let e := roundTorusMovingHemisphereDiscScalarWeakL hq
  obtain ⟨x, hx⟩ := roundTorusMovingHemisphereDiscScalarDbarL_surjective hq (D u)
  let y := u - e x
  have hy : D y = 0 := by
    change D (u - e x) = 0
    rw [map_sub, show D (e x) = D u from hx, sub_self]
  obtain ⟨t, ht⟩ := roundTorusMovingHemisphereDiscScalar_lift_kernel hq y hy
  refine ⟨x + t, ?_⟩
  change e (x + t) = u
  rw [map_add, ht]
  dsimp only [y]; abel

private theorem roundTorusMovingHemisphereDiscScalarRaw_mem (u : B) :
    compactDiscRawJetL u.val ∈ W := by
  apply (mem_range_compactDiscWeakL_iff P u.val).1
  obtain ⟨x, hx⟩ := roundTorusMovingHemisphereDiscScalarWeakL_surjective hq u
  exact ⟨x, congrArg Subtype.val hx⟩

/-- The original twist-two native domain is exactly the weak twist-two
boundary graph. The inverse writes the actual three Cartesian slots. -/
def roundTorusMovingHemisphereDiscScalarWeakEquiv : W ≃L[ℝ] B :=
  ContinuousLinearEquiv.equivOfInverse (roundTorusMovingHemisphereDiscScalarWeakL hq)
    ((compactDiscRawJetL.comp (RotatingW1p hq 2).subtypeL).codRestrict _ (roundTorusMovingHemisphereDiscScalarRaw_mem hq))
    (fun x ↦ Subtype.ext (compactDiscRawJetL_compactDiscWeakL P x))
    (fun u ↦ Subtype.ext (compactDiscWeakL_compactDiscRawJetL P u.val (roundTorusMovingHemisphereDiscScalarRaw_mem hq u)))

/-- The reverse map writes all three slots of the same weak derivative. -/
theorem roundTorusMovingHemisphereDiscScalarWeakEquiv_symm_val (u : B) :
    ((roundTorusMovingHemisphereDiscScalarWeakEquiv hq).symm u).val = compactDiscRawJetL u.val := by
  unfold roundTorusMovingHemisphereDiscScalarWeakEquiv
  rfl

end JainFirst.NativeInterface.V2
