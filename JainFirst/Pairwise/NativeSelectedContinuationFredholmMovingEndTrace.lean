module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingEndGeometry
public import JainFirst.Pairwise.NativeSelectedContinuationSectionTangents

/-! Read the actual prescribed moving brane tangent at the end of the
same maintained moving chart. The raw chart's limiting projector plane
is taken through the derivative of the originally selected taper. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "side" out => ite (out = true) chordStart chordFinish

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

theorem movingFrozenFrame_trace_of_exactGaugeImage
    (u : C(Square, Target))
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u))
    (out : Bool) (x₀ : Target) (hFace : ∀ τ : ChordInterval, u (side out,τ) = x₀)
    (t : ℝ) (B C : BraneData I Target) [IsManifold B.model ∞ B.carrier]
    (hB : ContMDiff B.model I ∞ B.embedding) (P : Submodule ℝ Fibre) :
    let v := planarGaugePullbackCenter W forward u
    let a : Square := (side out,chordParameter t)
    let d := planarGaugeDiffeomorph (D := D) W (taperedGaugeClock forward a)
    B.continuationGaugeImage d = C →
    (∀ w, w ∈ P ↔ B.TangentAt (v a) (F.frame a w)) →
    ∀ w, w ∈ P ↔ C.TangentAt x₀ (movingFrozenFrame W forward v F out x₀ t w) := by
  dsimp only
  intro hC hP w
  let v := planarGaugePullbackCenter W forward u
  let a : Square := (side out,chordParameter t)
  let d := planarGaugeDiffeomorph (D := D) W (taperedGaugeClock forward a)
  let J := d.mfderivToContinuousLinearEquiv (by simp) (v a)
  have hm : planarGaugeMotion W (taperedGaugeClock forward a) (v a) = x₀ :=
    (planarGaugePullbackCenter_push W forward u a).trans (hFace (chordParameter t))
  have hx : d (v a) = x₀ := hm
  have hFrame : (movingFrozenFrame W forward v F out x₀ t w : Fibre) = J (F.frame a w) := rfl
  have h := B.tangentAt_continuationGaugeImage hB d (v a) (J (F.frame a w))
  change (B.continuationGaugeImage d).TangentAt (d (v a)) (J (F.frame a w)) ↔
    B.TangentAt (v a) (J.symm (J (F.frame a w))) at h
  rw [J.symm_apply_apply,hC] at h
  have hz : C.TangentAt (d (v a)) (show Fibre from J (F.frame a w)) ↔
      C.TangentAt x₀ (movingFrozenFrame W forward v F out x₀ t w) :=
    (congrArg₂ (fun (x : Target) (w : Fibre) ↦ C.TangentAt x w) hx hFrame.symm).to_iff
  exact (hP w).trans (h.symm.trans hz)

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
