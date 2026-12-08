module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceUniformFibreCore
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import TauCeti.Geometry.Manifold.Instances.Stiefel.SpecialOrthogonal
import all JainFirst.Pairwise.TrineSpatialCompactTubeFormula
import all JainFirst.Floer.V4.PairExistence.StripProductTransport

/-! A genuinely common fibre chart on the actual trine formula: take
the compact closure of the full physical feature images, not a separate
compactification after choosing an insertion scale. No weak-space norm,
embedding, or inverse for a strip operator is selected. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "H" => (Fin 3 → EuclideanSpace ℝ (Fin 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "m" => (stripTransportMidpoint,stripTransportMidpoint)
local notation "P" => (Fin 3 → UnitSphere)
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "G" => (ℝ × ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → M₃)))

/-- For all native trine compact strip fibres with this common physical
midpoint, there are one actual inverse-fibre radius and one comparison
constant. The actual indexed compact formula, both inverse norms, and
native manifold derivatives are retained. -/
theorem exists_trineSpatialCompactIndexedTube_uniform_radius_of_midpoint
    (x : TrineProduct) :
    ∃ (r C : ℝ), 0 < r ∧ 0 < C ∧
      ∀ (f : C(Square,TrineProduct)) (_hf : f m = x)
        (T : StripProductTransport (trineSpatialIndexedMap f)),
        (∀ q : Square, InjOn (fun v : H ↦ trineSpatialCompactIndexedTube f T (q,v)) (ball 0 r)) ∧
        ∀ (q : Square) (v : H), v ∈ ball (0:H) r → ∀ (w : H),
          ‖(show H from mfderiv 𝓘(ℝ,H) Iπ
            (fun a : H ↦ trineSpatialCompactIndexedTube f T (q,a)) v w)‖ ≤ C * ‖w‖ ∧
          ‖w‖ ≤ C * ‖(show H from mfderiv 𝓘(ℝ,H) Iπ
            (fun a : H ↦ trineSpatialCompactIndexedTube f T (q,a)) v w)‖ := by
  classical
  let : CompactSpace UnitSphere := isCompact_iff_compactSpace.1 (isCompact_sphere (0:Vec3) 1)
  let : CompactSpace (stiefel (EuclideanSpace ℝ (Fin 3)) 2) :=
    isCompact_iff_compactSpace.1 (isCompact_stiefel (EuclideanSpace ℝ (Fin 3)) 2)
  let e := stiefelTwoHomeomorphSpecialOrthogonalGroup
  have hKso : IsCompact (Set.univ : Set SO₃) := by
    have ht : IsCompact (Set.univ : Set (stiefel (EuclideanSpace ℝ (Fin 3)) 2)) := isCompact_univ
    simpa only [image_univ, e.surjective.range_eq] using ht.image e.continuous
  let : CompactSpace SO₃ := ⟨hKso⟩
  let f₀ : C(Square,TrineProduct) := ContinuousMap.const _ x
  let F := trineSpatialAmbientFeature f₀
  have hF : ContDiff ℝ ∞ F := contDiff_trineSpatialAmbientFeature f₀
  let raw (p : P) : Fin 3 → Fin 3 → ℝ := fun i ↦ ofLp (p i : Vec3)
  let rot (p : Fin 3 → SO₃) : Fin 3 → M₃ := fun i ↦ p i
  have hRaw : Continuous raw := continuous_pi fun i ↦
    contMDiff_unitSphere_raw.continuous.comp (continuous_apply i)
  have hRot : Continuous rot := continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)
  let R : Set G := { z | ∃ (f : C(Square,TrineProduct)) (_ : f m = x)
    (T : StripProductTransport (trineSpatialIndexedMap f)) (q : Square),
    trineSpatialFeatures f T q = z }
  let K : Set G := Icc (0:ℝ) 1 ×ˢ (range raw ×ˢ range rot)
  have hK : IsCompact K := isCompact_Icc.prod ((isCompact_range hRaw).prod (isCompact_range hRot))
  have hRK : R ⊆ K := by
    rintro z ⟨f,hf,T,q,rfl⟩
    refine ⟨q.2.property, ⟨trineSpatialIndexedMap f q, rfl⟩, ⟨T.rotations q,rfl⟩⟩
  have hClose : closure R ⊆ K := closure_minimal hRK hK.isClosed
  have hComp : IsCompact (closure R) := hK.of_isClosed_subset isClosed_closure hClose
  have hFC (f : C(Square,TrineProduct)) (hf : f m = x) : trineSpatialAmbientFeature f = F :=
    trineSpatialAmbientFeature_eq_of_midpoint f f₀ hf
  have hD : Continuous (fiberDerivative F) := by
    unfold fiberDerivative
    exact (hF.continuous_fderiv (by simp)).clm_comp
      (show Continuous (fun _ : G × H ↦ ContinuousLinearMap.inr ℝ G H) from continuous_const)
  have hIsom (z : G) (hz : z ∈ closure R) (w : H) :
      ‖fiberDerivative F (z,0) w‖ = ‖w‖ := by
    have hc : IsClosed {y : G | ‖fiberDerivative F (y,0) w‖ = ‖w‖} :=
      isClosed_eq (((hD.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const).norm)
        continuous_const
    apply closure_minimal ?_ hc hz
    rintro y ⟨f,hf,T,q,rfl⟩
    change ‖fiberDerivative F (trineSpatialFeatures f T q,0) w‖ = ‖w‖
    rw [← hFC f hf]
    exact norm_trineSpatialAmbientFeature_fiber_zero f T q w
  have hInj (z : G) (hz : z ∈ closure R) : Function.Injective (fiberDerivative F (z,0)) := by
    intro v w h
    have hzero := hIsom z hz (v-w)
    rw [map_sub,h,sub_self,norm_zero] at hzero
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero.symm)
  obtain ⟨r,hr,C,hC, hq⟩ := exists_compact_fiberDerivative_radius F hComp hF hInj
  refine ⟨r,C,hr,hC,?_⟩
  intro f hf T
  have hZ (q : Square) : trineSpatialFeatures f T q ∈ closure R :=
    subset_closure ⟨f,hf,T,q,rfl⟩
  have hFormula (q : Square) :
      (fun v : H ↦ F (trineSpatialFeatures f T q,v)) =
        sphereProductInclusion (Fin 3) ∘ (fun v : H ↦ trineSpatialCompactIndexedTube f T (q,v)) := by
    rw [← hFC f hf]
    exact trineSpatialAmbientFeature_eq_tube f T q
  constructor
  · intro q v hv w hw h
    apply (hq _ (hZ q)).1 hv hw
    calc
      F (trineSpatialFeatures f T q,v)
          = sphereProductInclusion (Fin 3) (trineSpatialCompactIndexedTube f T (q,v)) :=
        congrFun (hFormula q) v
      _ = sphereProductInclusion (Fin 3) (trineSpatialCompactIndexedTube f T (q,w)) :=
        congrArg (sphereProductInclusion (Fin 3)) h
      _ = F (trineSpatialFeatures f T q,w) := (congrFun (hFormula q) w).symm
  · intro q v hv w
    have h := (hq _ (hZ q)).2 v hv w
    let k := fun a : H ↦ trineSpatialCompactIndexedTube f T (q,a)
    rw [roundProduct_fiberDerivative_eq F (trineSpatialFeatures f T q) k v
      (hF.differentiable (by simp) _)
      ((contMDiff_trineSpatialCompactIndexedTube_fibre f T q).mdifferentiableAt (by simp))
      (hFormula q), norm_mvfderiv_sphereProductInclusion] at h
    exact h

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialCompactIndexedTube_uniform_radius_of_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialCompactIndexedTube_uniform_radius_of_midpoint
