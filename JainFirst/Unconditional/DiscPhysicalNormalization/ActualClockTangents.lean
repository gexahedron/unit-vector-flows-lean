module

public import JainFirst.Unconditional.DiscPhysicalNormalization.ActualClocks
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Reconstruction of the actual physical clock tangents

The two ambient velocities are tangent to the physical target.  The
original tube differential therefore reconstructs each velocity from
its native clock field.  This is the additional range statement needed
to transfer rank from the physical disc to its exact W coordinates.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscPhysicalNormalization

open Analysis Floer Floer.V4 _root_.JainFirst.Pairwise
  _root_.JainFirst.Pairwise.TrineAmbient NativeInterface.V2
open NativeDiscFacePreglue DiscNonlinear DiscNonlinear.TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ClockPoint" => ((ℝ × ℝ) × Point)
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "dι" => (mfderiv I₃ 𝓘(ℝ, Ambient) trineSpatialInclusion)

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
  {b : RetainedOriginalTrineFaceFibre F aL x side}
  (R : RetainedTrineDiscActualTransport b)

/-- The literal original physical centre as a target-valued map. -/
def discClockPhysicalCentre (p : ClockPoint) : TrineProduct :=
  trineSpatialNormalize (discClockAmbientCentre R p)

theorem discClockPhysicalCentre_eq_actual
    (hεL : 0 < εL) (hπ : εL < Real.pi) (node ε : ℝ) (hε : 0 < ε)
    (p : Point) (hp : p ∈ Floer.closedStrip) :
    discClockPhysicalCentre R ((node, ε), p) =
      stripMap (TrineFace.preglue b node hε) p := by
  rw [discClockPhysicalCentre, discClockAmbientCentre_eq_actual R hεL hπ node ε hε p hp,
    trineSpatialNormalize_inclusion]

theorem contMDiffOn_discClockPhysicalCentre (hεL : 0 < εL) (hπ : εL < Real.pi) :
    ContMDiffOn 𝓘(ℝ, ClockPoint) I₃ ∞ (discClockPhysicalCentre R) discClockDomain := by
  apply contMDiffOn_trineSpatialNormalize.comp
    (contDiffOn_discClockAmbientCentre R).contMDiffOn
  intro p hp
  change discClockAmbientCentre R ((p.1.1, p.1.2), p.2) ∈ sphereProductAmbientOpen (Fin 3)
  rw [discClockAmbientCentre_eq_actual R hεL hπ p.1.1 p.1.2 hp.1.2 p.2
    (Ioo_subset_Icc_self hp.2)]
  exact trineSpatialInclusion_mem_ambientOpen _

/-- The finite physical derivative is an actual included manifold
tangent, for every parameter or spatial direction. -/
theorem discClockAmbientDerivative_eq_physical
    (hεL : 0 < εL) (hπ : εL < Real.pi) {p : ClockPoint}
    (hp : p ∈ discClockDomain) (d : ClockPoint) :
    fderiv ℝ (discClockAmbientCentre R) p d =
      dι (discClockPhysicalCentre R p)
        (mfderiv 𝓘(ℝ, ClockPoint) I₃ (discClockPhysicalCentre R) p d) := by
  have hEq : discClockAmbientCentre R =ᶠ[𝓝 p]
      trineSpatialInclusion ∘ discClockPhysicalCentre R := by
    filter_upwards [isOpen_discClockDomain.mem_nhds hp] with q hq
    rw [Function.comp_apply, discClockPhysicalCentre_eq_actual R hεL hπ
      q.1.1 q.1.2 hq.1.2 q.2 (Ioo_subset_Icc_self hq.2)]
    exact discClockAmbientCentre_eq_actual R hεL hπ q.1.1 q.1.2 hq.1.2 q.2
      (Ioo_subset_Icc_self hq.2)
  have hPhys := ((contMDiffOn_discClockPhysicalCentre R hεL hπ).contMDiffAt
    (isOpen_discClockDomain.mem_nhds hp)).mdifferentiableAt (by simp)
  have hInc := contMDiff_trineSpatialInclusion.mdifferentiableAt (by simp)
    (x := discClockPhysicalCentre R p)
  exact DFunLike.congr_fun (hEq.fderiv_eq.trans
    (hInc.hasMFDerivAt.comp p hPhys.hasMFDerivAt).hasFDerivAt.fderiv) d

/-- The actual two-column ambient parameter differential. -/
def discClockAmbientOperator (p : ClockPoint) : (ℝ × ℝ) →L[ℝ] Ambient :=
  (fderiv ℝ (discClockAmbientCentre R) p).comp
    (ContinuousLinearMap.inl ℝ (ℝ × ℝ) Point)

/-- The same two-column parameter differential in the original fibre. -/
def discClockOperator (p : ClockPoint) : (ℝ × ℝ) →L[ℝ] Fibre :=
  (discClockRead R p).comp (discClockAmbientOperator R p)

theorem contDiffOn_discClockOperator (hεL : 0 < εL) (hπ : εL < Real.pi) :
    ContDiffOn ℝ ∞ (discClockOperator R) discClockDomain :=
  (contDiffOn_discClockRead R hεL hπ).clm_comp
    (((contDiffOn_discClockAmbientCentre R).fderiv_of_isOpen isOpen_discClockDomain
      (by simp)).clm_comp contDiffOn_const)

theorem discClockOperator_apply (p : ClockPoint) (u : ℝ × ℝ) :
    discClockOperator R p u =
      u.1 • discClockField R 0 p + u.2 • discClockField R 1 p := by
  have hu : (u, (0 : Point)) =
      u.1 • discClockDirection 0 + u.2 • discClockDirection 1 := by
    ext <;> simp [discClockDirection]
  change discClockRead R p (fderiv ℝ (discClockAmbientCentre R) p (u, (0 : Point))) = _
  rw [hu, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  rfl

section OriginalTube

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
  (node ε : ℝ) (hε : 0 < ε)
  (S : SpatialStripTube I₃ (M := TrineProduct) δ planes)
  (hTube : S.compactTube = trineSpatialCompactTube (TrineFace.preglue b node hε)
    (R.transport node ε hε))

include hTube

theorem discClockPhysicalCentre_eq_tube
    (hεL : 0 < εL) (hπ : εL < Real.pi) (p : Point) (hp : p ∈ Floer.closedStrip) :
    discClockPhysicalCentre R ((node, ε), p) = S.tube (p, 0) := by
  change trineSpatialNormalize (trineSpatialResidualAmbient (discClockReference b)
    (discClockFeatures R ((node, ε), p), 0)) = _
  rw [discClockAmbient_tube_eq R node ε hε S hTube hεL hπ p hp,
    trineSpatialNormalize_inclusion]

/-- The exact vertical differential carries the original native frame
back to the included physical tangent. No replacement frame is used. -/
theorem discClockVertical_eq_native_frame
    (hεL : 0 < εL) (hπ : εL < Real.pi) (p : Point) (hp : p ∈ Floer.closedStrip)
    (v : Fibre) :
    fiberDerivative (trineSpatialResidualAmbient (discClockReference b))
        (discClockFeatures R ((node, ε), p), 0) v =
      dι (S.tube (p, 0)) ((S.tube_frame p 0 (mem_ball_self S.radius_pos)).symm v) := by
  rw [discClock_fibreDerivative_eq_actual R node ε hε S hTube hεL hπ p hp]
  let τ : Fibre → TrineProduct := fun a ↦ S.tube (p, a)
  have hτ : τ = fun a : Fibre ↦ trineSpatialCompactTube (TrineFace.preglue b node hε)
      (R.transport node ε hε) ((stripParameter p.1, chordParameter p.2), a) := by
    funext a
    change S.tube (p, a) = _
    rw [← S.compactTube_pullback, hTube]
  have hτD : MDifferentiableAt 𝓘(ℝ, Fibre) I₃ τ 0 := by
    rw [hτ]
    exact (contMDiff_trineSpatialCompactTube_fibre _ _ _).mdifferentiableAt (by simp)
  have hInc := contMDiff_trineSpatialInclusion.mdifferentiableAt (by simp) (x := τ 0)
  have hComposite : HasFDerivAt (fun a : Fibre ↦ trineSpatialInclusion (τ a))
      ((dι (τ 0)).comp (mfderiv 𝓘(ℝ, Fibre) I₃ τ 0)) 0 :=
    (hInc.hasMFDerivAt.comp (0 : Fibre) hτD.hasMFDerivAt).hasFDerivAt
  have hD := congrArg (fun L : Fibre →L[ℝ] Ambient ↦ L v) hComposite.fderiv
  change fderiv ℝ (fun a : Fibre ↦ trineSpatialInclusion (S.tube (p, a))) 0 v =
    dι (S.tube (p, 0)) (mfderiv 𝓘(ℝ, Fibre) I₃ (fun a : Fibre ↦ S.tube (p, a)) 0 v) at hD
  rw [← S.tube_frame_symm p 0 (mem_ball_self S.radius_pos) v] at hD
  exact hD

/-- Every actual physical velocity lies in the range of this original
tube differential, so its Gram readout loses no physical direction. -/
theorem discClockAmbientDerivative_mem_actual_range
    (hεL : 0 < εL) (hπ : εL < Real.pi) (p : Point) (hp : p ∈ Floer.openStrip)
    (d : ClockPoint) :
    ∃ v : Fibre,
      fiberDerivative (trineSpatialResidualAmbient (discClockReference b))
        (discClockFeatures R ((node, ε), p), 0) v =
      fderiv ℝ (discClockAmbientCentre R) ((node, ε), p) d := by
  let velocity : Fibre := mfderiv 𝓘(ℝ, ClockPoint) I₃ (discClockPhysicalCentre R)
    ((node, ε), p) d
  let e := S.tube_frame p 0 (mem_ball_self S.radius_pos)
  refine ⟨e velocity, ?_⟩
  rw [discClockVertical_eq_native_frame R node ε hε S hTube hεL hπ p
    (Ioo_subset_Icc_self hp)]
  change dι (S.tube (p, 0)) (e.symm (e velocity)) = _
  rw [e.symm_apply_apply, ← discClockPhysicalCentre_eq_tube R node ε hε S hTube
    hεL hπ p (Ioo_subset_Icc_self hp)]
  exact (discClockAmbientDerivative_eq_physical R hεL hπ
    (show ((node, ε), p) ∈ discClockDomain from ⟨⟨mem_univ _, hε⟩, hp⟩) d).symm

/-- Reading and then applying the same native differential reconstructs
every actual clock velocity exactly. -/
theorem discClockRead_reconstruct_actual_derivative
    (hεL : 0 < εL) (hπ : εL < Real.pi) (p : Point) (hp : p ∈ Floer.openStrip)
    (d : ClockPoint) :
    fiberDerivative (trineSpatialResidualAmbient (discClockReference b))
        (discClockFeatures R ((node, ε), p), 0)
      (discClockRead R ((node, ε), p)
        (fderiv ℝ (discClockAmbientCentre R) ((node, ε), p) d)) =
      fderiv ℝ (discClockAmbientCentre R) ((node, ε), p) d := by
  obtain ⟨v, hv⟩ := discClockAmbientDerivative_mem_actual_range R node ε hε S hTube
    hεL hπ p hp d
  rw [← hv, discClockRead_leftInverse R hεL hπ
    (show ((node, ε), p) ∈ discClockDomain from ⟨⟨mem_univ _, hε⟩, hp⟩)]

/-- Physical rank passes to the exact original native clock operator. -/
theorem discClockOperator_injective_of_ambient
    (hεL : 0 < εL) (hπ : εL < Real.pi) (p : Point) (hp : p ∈ Floer.openStrip)
    (hRank : Injective (discClockAmbientOperator R ((node, ε), p))) :
    Injective (discClockOperator R ((node, ε), p)) := by
  intro u v huv
  apply hRank
  have h := congrArg
    (fiberDerivative (trineSpatialResidualAmbient (discClockReference b))
      (discClockFeatures R ((node, ε), p), 0)) huv
  change fiberDerivative (trineSpatialResidualAmbient (discClockReference b))
      (discClockFeatures R ((node, ε), p), 0)
      (discClockRead R ((node, ε), p)
      (fderiv ℝ (discClockAmbientCentre R) ((node, ε), p) (u, 0))) =
    fiberDerivative (trineSpatialResidualAmbient (discClockReference b))
      (discClockFeatures R ((node, ε), p), 0)
      (discClockRead R ((node, ε), p)
      (fderiv ℝ (discClockAmbientCentre R) ((node, ε), p) (v, 0))) at h
  rw [discClockRead_reconstruct_actual_derivative R node ε hε S hTube hεL hπ p hp,
    discClockRead_reconstruct_actual_derivative R node ε hε S hTube hεL hπ p hp] at h
  exact h

end OriginalTube

end JainFirst.Unconditional.DiscPhysicalNormalization
