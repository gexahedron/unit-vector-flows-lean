module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceMarkedConvexTransport
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceCore

/-! The fixed rotation lift concerns the actual original marked
local-S representative, not a replacement chosen from its orbit. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeDiscFacePreglue Pairwise.TrineAmbient
open JainFirst.Analysis JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
abbrev nativeDiscLiftRawVector (v : UnitSphere) : Fin 3 → ℝ := ofLp (v : Vec3)

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {upper : Bool}
  {maslov : DiscClass (sideBrane globalTrine globalEquators upper) → ℤ}

/-- The marked normalization of the exact quotient-out representative
already read by `fibrePreglue_reverseFlow`. Here the anchor is exactly 1. -/
def fixedNativeMarkedDisc (b : Fibre F a x upper maslov) (z : ℂ) : TrineProduct :=
  (fibreRepresentative b).map.val (((fibreRepresentative b).mark 0 : ℂ) * z)

theorem fixedNativeMarkedDisc_one (b : Fibre F a x upper maslov) :
    fixedNativeMarkedDisc b 1 = x.val (sideEndpoint upper) := by
  simp only [fixedNativeMarkedDisc, mul_one]
  exact fibreRepresentative_at_node b

theorem fixedNativeMarkedDisc_smooth (b : Fibre F a x upper maslov) :
    ContMDiffOn 𝓘(ℝ,ℂ) I₃ ∞ (fixedNativeMarkedDisc b) closedDisc := by
  let w := ((fibreRepresentative b).mark 0 : ℂ)
  have hw : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp ((fibreRepresentative b).mark 0).property
  have hMaps : MapsTo (fun z : ℂ ↦ w * z) closedDisc closedDisc := by
    intro z hz
    rw [closedDisc, mem_closedBall_zero_iff] at hz ⊢
    rwa [norm_mul, hw, one_mul]
  change ContMDiffOn 𝓘(ℝ, ℂ) I₃ ∞ (fun z : ℂ ↦ (fibreRepresentative b).map.val (w * z)) closedDisc
  have hs : ContMDiffOn 𝓘(ℝ,ℂ) I₃ ∞ (fun z : ℂ ↦ (fibreRepresentative b).map.val z) closedDisc :=
    (fibreRepresentative b).map.val.smooth
  exact hs.comp ((contDiff_const.mul contDiff_id).contMDiff.contMDiffOn) hMaps

/-- Each actual sphere coordinate admits one anchored transport on the
fixed marked representative, before node, scale, or side time are used. -/
theorem exists_actual_fixed_native_disc_frame (b : Fibre F a x upper maslov) (i : Fin 3) :
    ∃ R : ℂ → M₃, ContDiffOn ℝ ∞ R closedDisc ∧
      (∀ z ∈ closedDisc, R z ∈ SO₃) ∧
      (∀ z ∈ closedDisc, R z *ᵥ nativeDiscLiftRawVector (TrineReindex.toPi (x.val (sideEndpoint upper)) i) =
        nativeDiscLiftRawVector (TrineReindex.toPi (fixedNativeMarkedDisc b z) i)) ∧
      R 1 = 1 := by
  let f (z : ℂ) := TrineReindex.toPi (fixedNativeMarkedDisc b z) i
  have hProj : ContMDiff I₃ (𝓡 2) ∞ (fun p : TrineProduct ↦ TrineReindex.toPi p i) :=
    (contMDiff_apply (i := i)).comp TrineReindex.contMDiff_toPi
  have hf : ContMDiffOn 𝓘(ℝ,ℂ) (𝓡 2) ∞ f closedDisc :=
    hProj.comp_contMDiffOn (fixedNativeMarkedDisc_smooth b)
  let : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have hi : ContMDiff (𝓡 2) 𝓘(ℝ,R³) ∞ (fun p : UnitSphere ↦ nativeDiscLiftRawVector p) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.contDiff.contMDiff.comp
      (contMDiff_coe_sphere (n := 2) (m := ∞))
  have hfRaw : ContDiffOn ℝ ∞ (fun z : ℂ ↦ nativeDiscLiftRawVector (f z)) closedDisc :=
    contMDiffOn_iff_contDiffOn.mp (hi.comp_contMDiffOn hf)
  have hm : (1 : ℂ) ∈ closedDisc := by simp [closedDisc]
  obtain ⟨R, hR, hRO, hRa, hRm⟩ := exists_marked_convex_sphere_transport
    (isCompact_closedBall (0 : ℂ) 1) (convex_closedBall _ _) hm f hf.continuousOn hfRaw
  have hMark : f 1 = TrineReindex.toPi (x.val (sideEndpoint upper)) i := by
    simp only [f, fixedNativeMarkedDisc_one]
  rw [hMark] at hRa
  exact ⟨R, hR, hRO, hRa, hRm⟩

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_actual_fixed_native_disc_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_actual_fixed_native_disc_frame
