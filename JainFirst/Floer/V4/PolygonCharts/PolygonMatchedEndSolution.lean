module

public import JainFirst.NativeInterface.PolygonEndResidual
import all JainFirst.NativeInterface.PolygonEndResidual
import all JainFirst.Floer.PerturbationConditions

/-! Along a shared exact end, the same solution has zero residual for any
polygon perturbation with the same strip data and end chart. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.FloerGeometry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D D' : FloerGeometry (form := form) L) (hD : D.MatchesEnds) (hD' : D'.MatchesEnds)
  {n : ℕ} (X : Fin (n+1) → O) (d : PolygonDomain n)
  {labels : Fin (n+1) → Set M} {ends : Fin (n+1) → C(ChordInterval,M)}
  (u : Polygon (D'.polygonData n X d) labels ends) (i : Fin (n+1))

local notation "Q" => FloerGeometry.polygonData D n X d
local notation "Q'" => FloerGeometry.polygonData D' n X d
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (Q) i)
local notation "e'" => StripLikeEnd.toFun (PolygonData.endChart (Q') i)
local notation "U" => endHalfStrip (decide (i=0))
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1,0) : Point)

omit [FiniteDimensional ℝ E] in
include hD hD' in
/-- The solution of the selected polygon equation has zero old-body residual
on its unchanged prescribed end. The direction is the actual strip chart
derivative at that point. -/
theorem residualAlong_eq_zero_on_shared_matched_end
    (hPair : D.stripDataAtEnd X i = D'.stripDataAtEnd X i)
    (hChart : EqOn (e) (e') (U)) {q : Point} (hq : q ∈ interior (U)) :
    (Q).residualAlong u.toFun ((e) q) (fderiv ℝ (e) q ds) = 0 := by
  have he0 : (e) q = (e') q := hChart (interior_subset hq)
  have he : u.toFun ∘ (e) =ᶠ[𝓝 q] u.toFun ∘ (e') := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hq] with z hz
    exact congrArg u.toFun (hChart hz)
  have hd (v : Point) : (polygonEndMapDerivative u.toFun (e) q v : E) =
      polygonEndMapDerivative u.toFun (e') q v :=
    DFunLike.congr_fun (he.mfderiv_eq (I := 𝓘(ℝ,Point)) (I' := I)) v
  have hzero : (Q').residualAlong u.toFun ((e') q) (fderiv ℝ (e') q ds) = 0 := by
    rw [PolygonData.residualAlong_eq_crDirectionChange,PolygonData.residualAlong_one,
      u.equation _ (((Q').endChart i).mapsTo_interior _ hq),sub_self,map_zero]
  have hres := D.residualAlong_endChart_eq hD X d u.toFun u.smooth i hq
  have hres' := D'.residualAlong_endChart_eq hD' X d u.toFun u.smooth i hq
  dsimp only at hres hres'
  change ((Q).residualAlong u.toFun ((e) q) (fderiv ℝ (e) q ds) : E) =
    Sub.sub (α := E) (Sub.sub (α := E) (polygonEndMapDerivative (I := I) u.toFun (e) q (0,1))
      (form.hamiltonianVectorField (fun y ↦ (D.stripDataAtEnd X i).hamiltonian (q.2,y)) (u.toFun ((e) q))))
      ((D.stripDataAtEnd X i).complexStructure.tangentEndomorphism (q.2,u.toFun ((e) q))
        (polygonEndMapDerivative (I := I) u.toFun (e) q ds)) at hres
  let R (x : ℂ) : E :=
    Sub.sub (α := E) (Sub.sub (α := E) (polygonEndMapDerivative (I := I) u.toFun (e') q (0,1))
      (form.hamiltonianVectorField (fun y ↦ (D'.stripDataAtEnd X i).hamiltonian (q.2,y)) (u.toFun x)))
      ((D'.stripDataAtEnd X i).complexStructure.tangentEndomorphism (q.2,u.toFun x)
        (polygonEndMapDerivative (I := I) u.toFun (e') q ds))
  have h0 : ((Q).residualAlong u.toFun ((e) q) (fderiv ℝ (e) q ds) : E) = R ((e) q) := by
    simpa only [hPair,hd,R] using hres
  have h1 : R ((e') q) = 0 := hres'.symm.trans hzero
  exact h0.trans ((congrArg R he0).trans h1)

end JainFirst.Floer.FloerGeometry
