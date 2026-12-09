module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceUniformFibreRadius
import all JainFirst.Pairwise.TrineSpatialCompactTubeChart
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Same-indexed uniform radius in the literal native trine tuple chart.
The actual fibre derivative and its inverse are in the ambient model of
the selected completed section, not in another chart. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "H" => (Fin 3 → EuclideanSpace ℝ (Fin 2))
local notation "Fibre" => TrineArcFibre
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "m" => (stripTransportMidpoint,stripTransportMidpoint)

/-- A single radius and constant apply to the actual tuple tube at all
original centres and all realized transports sharing the physical
midpoint. Both frame directions are the true vertical derivative. -/
theorem exists_trineSpatialCompactTube_uniform_radius_of_midpoint
    (x : TrineProduct) :
    ∃ (r C : ℝ), 0 < r ∧ 0 < C ∧
      ∀ (f : C(Square,TrineProduct)) (_hf : f m = x)
        (T : StripProductTransport (trineSpatialIndexedMap f)),
        (∀ q : Square, InjOn (fun v ↦ trineSpatialCompactTube f T (q,v)) (ball 0 r)) ∧
        ∃ e : ∀ (q : Square) v, v ∈ ball (0:Fibre) r →
          Fibre ≃L[ℝ] TangentSpace I₃ (trineSpatialCompactTube f T (q,v)),
          (∀ q v (hv : v ∈ ball 0 r), (e q v hv).toContinuousLinearMap =
            mfderiv 𝓘(ℝ,Fibre) I₃ (fun a ↦ trineSpatialCompactTube f T (q,a)) v) ∧
          ∀ q v (hv : v ∈ ball 0 r) w,
            ‖tangentSpaceCastModel I₃ (trineSpatialCompactTube f T (q,v)) (e q v hv w)‖ ≤ C * ‖w‖ ∧
            ‖w‖ ≤ C * ‖tangentSpaceCastModel I₃ (trineSpatialCompactTube f T (q,v)) (e q v hv w)‖ := by
  obtain ⟨r,C,hr,hC,hInd⟩ := exists_trineSpatialCompactIndexedTube_uniform_radius_of_midpoint x
  refine ⟨r,C,hr,hC,?_⟩
  intro f hf T
  obtain ⟨hInj, hNorm⟩ := hInd f hf T
  let L := trineSpatialFibreEquiv
  let K (q : Square) (v : H) := trineSpatialCompactIndexedTube f T (q,v)
  have hBall {v : Fibre} (hv : v ∈ ball (0:Fibre) r) : L v ∈ ball (0:H) r := by
    simpa only [L, mem_ball, dist_zero_right, norm_trineSpatialFibreEquiv] using hv
  have hDer (q : Square) (v w : Fibre) :
      (mfderiv 𝓘(ℝ,Fibre) I₃ (fun a : Fibre ↦ trineSpatialCompactTube f T (q,a)) v w : Fibre) =
        trineSpatialTupleDerivative (K q (L v))
          (mfderiv 𝓘(ℝ,H) Iπ (K q) (L v) (L w)) := by
    have hK := (contMDiff_trineSpatialCompactIndexedTube_fibre f T q).mdifferentiableAt
      (by simp) (x := L v)
    have hL : MDifferentiableAt 𝓘(ℝ,Fibre) 𝓘(ℝ,H) (L : Fibre → H) v :=
      L.toContinuousLinearMap.differentiableAt.mdifferentiableAt
    have hKL : MDifferentiableAt 𝓘(ℝ,Fibre) Iπ (K q ∘ L) v := hK.comp v hL
    have hdL : mfderiv 𝓘(ℝ,Fibre) 𝓘(ℝ,H) (L : Fibre → H) v = L.toContinuousLinearMap :=
      L.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.mfderiv
    change mfderiv 𝓘(ℝ,Fibre) I₃ (toTuple ∘ K q ∘ L) v w = _
    rw [mfderiv_comp v (contMDiff_toTuple.mdifferentiableAt (by simp)) hKL,
      mfderiv_comp v hK hL, hdL]
    exact (DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe
      coordinateDiffeomorph (by simp) (x := K q (L v))) _).symm
  let D (q : Square) (v : Fibre) : Fibre →L[ℝ] Fibre :=
    mfderiv 𝓘(ℝ,Fibre) I₃ (fun a : Fibre ↦ trineSpatialCompactTube f T (q,a)) v
  have hN (q : Square) (v : Fibre) (hv : v ∈ ball (0:Fibre) r) (w : Fibre) :
      ‖D q v w‖ ≤ C * ‖w‖ ∧ ‖w‖ ≤ C * ‖D q v w‖ := by
    let d : TangentSpace Iπ (K q (L v)) := mfderiv 𝓘(ℝ,H) Iπ (K q) (L v) (L w)
    let u : H := tangentSpaceCastModel Iπ (K q (L v)) d
    let u' : Fibre := trineSpatialTupleDerivative (K q (L v)) d
    have h : ‖u‖ ≤ C * ‖L w‖ ∧ ‖L w‖ ≤ C * ‖u‖ :=
      hNorm q (L v) (hBall hv) (L w)
    have he : D q v w = u' := hDer q v w
    have hEq : ‖u'‖ = ‖u‖ := norm_trineSpatialTupleDerivative (K q (L v)) d
    rw [he,hEq]
    simpa only [L, norm_trineSpatialFibreEquiv] using h
  have hD_inj (q : Square) (v : Fibre) (hv : v ∈ ball (0:Fibre) r) :
      Function.Injective (D q v) := by
    intro w y he
    have ht := (hN q v hv (w-y)).2
    rw [map_sub, he, sub_self, norm_zero, mul_zero] at ht
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ht)
  let e₀ (q : Square) (v : Fibre) (hv : v ∈ ball (0:Fibre) r) : Fibre ≃L[ℝ] Fibre :=
    (LinearEquiv.ofBijective (D q v).toLinearMap
      ⟨hD_inj q v hv, LinearMap.injective_iff_surjective.1 (hD_inj q v hv)⟩).toContinuousLinearEquiv
  let e (q : Square) (v : Fibre) (hv : v ∈ ball (0:Fibre) r) :
      Fibre ≃L[ℝ] TangentSpace I₃ (trineSpatialCompactTube f T (q,v)) :=
    (e₀ q v hv).trans (tangentSpaceCastModel I₃ (trineSpatialCompactTube f T (q,v))).symm
  refine ⟨?_, e, ?_, ?_⟩
  · intro q v hv w hw he
    apply L.injective
    apply hInj q (hBall hv) (hBall hw)
    have h := congrArg toPi he
    change toPi (toTuple (K q (L v))) = toPi (toTuple (K q (L w))) at h
    simpa only [toPi_toTuple] using h
  · intro q v hv
    apply ContinuousLinearMap.ext
    intro w
    change (tangentSpaceCastModel I₃ (trineSpatialCompactTube f T (q,v))).symm
      ((tangentSpaceCastModel I₃ (trineSpatialCompactTube f T (q,v))) (D q v w)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  · intro q v hv w
    change ‖D q v w‖ ≤ C * ‖w‖ ∧ ‖w‖ ≤ C * ‖D q v w‖
    exact hN q v hv w

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialCompactTube_uniform_radius_of_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialCompactTube_uniform_radius_of_midpoint
