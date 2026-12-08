module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceUniformFibreCore
public import JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Pairwise.TrineSpatialCompactTubeFormula
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import TauCeti.Geometry.Manifold.Instances.Stiefel.SpecialOrthogonal

/-! Common compact background and coefficient domain of the literal
trine spatial formula. Its closure stays inside the actual Gram and
physical nonzero-coordinate domain on one small common fibre ball. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "H" => (Fin 3 → EuclideanSpace ℝ (Fin 2))
local notation "Fibre" => TrineArcFibre
local notation "m" => (stripTransportMidpoint,stripTransportMidpoint)
local notation "P" => (Fin 3 → UnitSphere)
local notation "G" => TrineSpatialFeatures
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- The original chart's finite coefficient formula is valid on one
common neighbourhood and fibre ball for the actual compactified feature
family at one original midpoint. The physical transport in each row is
whatever certified T was supplied. -/
theorem exists_trineSpatialResidualDomain_uniform_of_midpoint (x : TrineProduct) :
    ∃ (K U : Set G) (r : ℝ), IsCompact K ∧ IsOpen U ∧ K ⊆ U ∧ 0 < r ∧
      ∀ (f : C(Square,TrineProduct)) (_hf : f m = x)
        (T : StripProductTransport (trineSpatialIndexedMap f)),
        range (trineSpatialFeatures f T) ⊆ K ∧
          U ×ˢ ball (0:Fibre) r ⊆ trineSpatialResidualDomain f := by
  classical
  let : CompactSpace UnitSphere := isCompact_iff_compactSpace.1 (isCompact_sphere (0:Vec3) 1)
  let : CompactSpace (stiefel (EuclideanSpace ℝ (Fin 3)) 2) :=
    isCompact_iff_compactSpace.1 (isCompact_stiefel (EuclideanSpace ℝ (Fin 3)) 2)
  let e := stiefelTwoHomeomorphSpecialOrthogonalGroup
  have hKso : IsCompact (Set.univ : Set SO₃) := by
    have ht : IsCompact (Set.univ : Set (stiefel (EuclideanSpace ℝ (Fin 3)) 2)) := isCompact_univ
    simpa only [image_univ, e.surjective.range_eq] using ht.image e.continuous
  let : CompactSpace SO₃ := ⟨hKso⟩
  let f₀ : C(Square,TrineProduct) := ContinuousMap.const Square x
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
  let K : Set G := closure R
  let K₀ : Set G := Icc (0:ℝ) 1 ×ˢ (range raw ×ˢ range rot)
  have hK₀ : IsCompact K₀ := isCompact_Icc.prod ((isCompact_range hRaw).prod (isCompact_range hRot))
  have hRK : R ⊆ K₀ := by
    rintro z ⟨f,hf,T,q,rfl⟩
    refine ⟨q.2.property, ⟨trineSpatialIndexedMap f q, rfl⟩, ⟨T.rotations q,rfl⟩⟩
  have hK : IsCompact K := hK₀.of_isClosed_subset isClosed_closure (closure_minimal hRK hK₀.isClosed)
  have hFC (f : C(Square,TrineProduct)) (hf : f m = x) : trineSpatialAmbientFeature f = F :=
    trineSpatialAmbientFeature_eq_of_midpoint f f₀ hf
  have hD : Continuous (fiberDerivative F) := by
    unfold fiberDerivative
    exact (hF.continuous_fderiv (by simp)).clm_comp
      (show Continuous (fun _ : G × H ↦ ContinuousLinearMap.inr ℝ G H) from continuous_const)
  have hIsom (z : G) (hz : z ∈ K) (w : H) : ‖fiberDerivative F (z,0) w‖ = ‖w‖ := by
    have hc : IsClosed {y : G | ‖fiberDerivative F (y,0) w‖ = ‖w‖} :=
      isClosed_eq (((hD.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const).norm)
        continuous_const
    apply closure_minimal ?_ hc hz
    rintro y ⟨f,hf,T,q,rfl⟩
    change ‖fiberDerivative F (trineSpatialFeatures f T q,0) w‖ = ‖w‖
    rw [← hFC f hf]
    exact norm_trineSpatialAmbientFeature_fiber_zero f T q w
  have hClosedRange : IsClosed (range (sphereProductInclusion (Fin 3))) :=
    (isCompact_range (sphereProductInclusion_contMDiff (Fin 3)).continuous).isClosed
  have hVal (z : G) (hz : z ∈ K) : F (z,0) ∈ range (sphereProductInclusion (Fin 3)) := by
    have hC : IsClosed {y : G | F (y,0) ∈ range (sphereProductInclusion (Fin 3))} :=
      hClosedRange.preimage (hF.continuous.comp (continuous_id.prodMk continuous_const))
    apply closure_minimal ?_ hC hz
    rintro y ⟨f,hf,T,q,rfl⟩
    refine ⟨trineSpatialCompactIndexedTube f T (q,0), ?_⟩
    rw [← hFC f hf]
    exact (congrFun (trineSpatialAmbientFeature_eq_tube f T q) (0:H)).symm
  let L : Fibre ≃L[ℝ] H := trineSpatialFibreEquiv
  have hCent : K ×ˢ {(0:Fibre)} ⊆ trineSpatialResidualDomain f₀ := by
    rintro ⟨z,v⟩ ⟨hz,hv⟩
    have he : v = 0 := hv
    subst v
    change Injective (fiberDerivative (trineSpatialResidualAmbient f₀) (z, (0:Fibre))) ∧
      trineSpatialResidualAmbient f₀ (z, (0:Fibre)) ∈ sphereProductAmbientOpen (Fin 3)
    refine ⟨?_, ?_⟩
    · intro u w h
      apply L.injective
      have hu := trineSpatialResidualVertical_eq_indexed f₀ (z,0) u
      have hw := trineSpatialResidualVertical_eq_indexed f₀ (z,0) w
      have h' : fiberDerivative F (z,0) (L u) = fiberDerivative F (z,0) (L w) := by
        rw [hu, hw] at h
        simpa only [F, L, map_zero] using h
      have hZ := hIsom z hz (L u - L w)
      rw [map_sub,h',sub_self,norm_zero] at hZ
      exact sub_eq_zero.mp (norm_eq_zero.mp hZ.symm)
    · obtain ⟨y,hy⟩ := hVal z hz
      change F (z,L (0:Fibre)) ∈ sphereProductAmbientOpen (Fin 3)
      rw [map_zero, ← hy]
      exact sphereProductInclusion_mem_ambientOpen (Fin 3) y
  obtain ⟨U,W,hU,hW,hKU,h0W,hDom⟩ := generalized_tube_lemma hK isCompact_singleton
    (isOpen_trineSpatialResidualDomain f₀) hCent
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds (h0W rfl))
  refine ⟨K,U,r,hK,hU,hKU,hr,?_⟩
  intro f hf T
  have hDomEq : trineSpatialResidualDomain f = trineSpatialResidualDomain f₀ := by
    have hRe : trineSpatialResidualAmbient f = trineSpatialResidualAmbient f₀ := by
      funext z
      change trineSpatialAmbientFeature f (z.1,L z.2) =
        trineSpatialAmbientFeature f₀ (z.1,L z.2)
      rw [hFC f hf]
    simp only [trineSpatialResidualDomain,hRe]
  refine ⟨?_, ?_⟩
  · rintro z ⟨q,rfl⟩
    exact subset_closure ⟨f,hf,T,q,rfl⟩
  · rw [hDomEq]
    exact fun _ hb ↦ hDom ⟨hb.1,hBall hb.2⟩

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialResidualDomain_uniform_of_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialResidualDomain_uniform_of_midpoint
