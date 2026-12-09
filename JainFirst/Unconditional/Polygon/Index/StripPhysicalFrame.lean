module

public import JainFirst.Unconditional.Polygon.Torus.AmbientStructure
import all JainFirst.Unconditional.Polygon.Torus.AmbientStructure
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations
public import JainFirst.Floer.V4.PairExistence.RoundGraphUntwistedFrameRaw
public import JainFirst.Floer.V4.PairExistence.HeightFlowRotations
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPlanes
public import JainFirst.Floer.V4.PairExistence.StripProductTransportStructure
import TauCeti.Topology.Algebra.Module.Matrix
import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Floer.V4.PairExistence.RoundGraphUntwistedFrameRaw
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPlanes

/-! Compactified tangent transport along the physical graph strip. -/

public noncomputable section

open Complex Function LieAlgebra.Orthogonal Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.Polygon.Index

open Floer Floer.V4 Torus

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "A" => (D → Vec3)
local notation "Iₐ" => 𝓘(ℝ, A)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "w" => heightGraphStripStraightenedMap G X Y φ u
local notation "B" => roundGraphHeightPairData G φ X Y

/-- At each point of the compact native square, the fixed rotation frame
followed by the forward Hamiltonian differential is an actual tangent frame. -/
def roundGraphPhysicalTangentFrame (q : Square) : Fibre ≃L[ℝ] TangentSpace Iₛ (u.map q) :=
  ((T.tangentFromModel q).trans (chordFlowTangentTransport B (sphereProductForm_isSymplectic D).isNondegenerate (w q) q.2)).trans
    (tangentSpaceCast Iₛ _ (u.map q))

theorem roundGraphPhysicalTangentFrame_intertwines (q : Square) (v : Fibre) :
    roundGraphPhysicalTangentFrame G φ u T q (StripProductTransport.modelStructure (u := w) v) =
      (potentialProductStructure D).toEndomorphism (u.map q)
        (roundGraphPhysicalTangentFrame G φ u T q v) := by
  let e := chordFlowTangentTransport B (sphereProductForm_isSymplectic D).isNondegenerate (w q) q.2
  have hVal := heightGraphStripStraightenedMap_forward G X Y φ u q
  have h := chordFlowPulledStructure_eq_round_of_height B (roundGraphHeightAxes G φ X Y)
    (roundGraphHeightPairData_vectorField G φ X Y) (roundGraphHeightPairData_complexStructure G φ X Y)
    q.2 (w q) (T.tangentFromModel q v)
  change e.symm ((B).complexStructure.tangentEndomorphism (q.2, chordFlow B 0 q.2 (w q))
    (e (T.tangentFromModel q v))) =
      (potentialProductStructure D).toEndomorphism (w q) (T.tangentFromModel q v) at h
  have hEq := congrArg e h
  rw [e.apply_symm_apply, roundGraphHeightPairData_complexStructure G φ X Y, hVal] at hEq
  change e (T.tangentFromModel q (StripProductTransport.modelStructure (u := w) v)) =
    (potentialProductStructure D).toEndomorphism (u.map q) (e (T.tangentFromModel q v))
  rw [T.tangentFromModel_intertwines]
  exact hEq.symm

private theorem roundGraphPhysicalTangentFrame_raw (q : Square) (v : Fibre) :
    mfderiv Iₛ Iₐ (sphereProductInclusion D) (u.map q) (roundGraphPhysicalTangentFrame G φ u T q v) =
      ambientRotation (fun i ↦ sphereHeightRotation ((roundGraphHeightAxes G φ X Y) i) (q.2 : ℝ))
        (roundGraphUntwistedFrameRaw G φ u T q v) := by
  let x := w q
  let g := fun i ↦ sphereHeightRotation ((roundGraphHeightAxes G φ X Y) i) (q.2 : ℝ)
  let R := TiltedTorus.productRotation g
  have hR : chordFlow B 0 (q.2 : ℝ) = R := by
    simpa only [sub_zero] using chordFlow_eq_productRotation_of_height B
      (roundGraphHeightAxes G φ X Y) (roundGraphHeightPairData_vectorField G φ X Y) 0 q.2
  have hP : R x = u.map q := by
    rw [← hR]
    exact heightGraphStripStraightenedMap_forward G X Y φ u q
  let j := sphereProductInclusion D
  have hj : ContMDiff Iₛ Iₐ ∞ j := sphereProductInclusion_contMDiff D
  let v' := T.tangentFromModel q v
  change mfderiv Iₛ Iₐ j (u.map q) (chordFlowTangentTransport B (sphereProductForm_isSymplectic D).isNondegenerate x q.2 v') =
    ambientRotation g (mfderiv Iₛ Iₐ j x v')
  rw [chordFlowTangentTransport_apply, hR, ← hP]
  have hjAt (y : P) : MDifferentiableAt Iₛ Iₐ j y := hj.mdifferentiableAt (by simp)
  have hRAt : MDifferentiableAt Iₛ Iₛ R x := R.mdifferentiable (by simp) x
  have haAt : MDifferentiableAt Iₐ Iₐ (ambientRotation g) (j x) :=
    (ambientRotation g).differentiableAt.mdifferentiableAt
  have haDer : mfderiv Iₐ Iₐ (ambientRotation g) (j x) = ambientRotation g := by
    rw [mfderiv_eq_fderiv]
    exact (ambientRotation g).fderiv
  have h₁ := mfderiv_comp x (hjAt (R x)) hRAt
  have h₂ := mfderiv_comp x haAt (hjAt x)
  have he : j ∘ R = ambientRotation g ∘ j := funext (sphereProductInclusion_productRotation g)
  rw [he] at h₁
  rw [haDer] at h₂
  exact DFunLike.congr_fun (h₁.symm.trans h₂) v'

/-- The actual tangent frame varies continuously in the manifold tangent
bundle, through both compactified strip ends. -/
theorem continuous_roundGraphPhysicalTangentFrame (v : C(Square, Fibre)) :
    Continuous (fun q : Square ↦ ⟨u.map q, roundGraphPhysicalTangentFrame G φ u T q (v q)⟩ :
      Square → TangentBundle Iₛ P) := by
  let j := sphereProductInclusion D
  let V₀ (q : Square) := roundGraphUntwistedFrameRaw G φ u T q (v q)
  let g (q : Square) := fun i ↦ sphereHeightRotation ((roundGraphHeightAxes G φ X Y) i) (q.2 : ℝ)
  let v' (q : Square) := ambientRotation (g q) (V₀ q)
  have hc : Continuous V₀ :=
    (continuous_roundGraphUntwistedFrameRaw G φ u T).clm_apply v.continuous
  have hc' : Continuous v' := by
    apply continuous_pi
    intro i
    let B₀ : Matrix (Fin 3) (Fin 3) ℝ := soThreeEquiv ℝ (ofLp ((roundGraphHeightAxes G φ X Y) i))
    have hg : Continuous (fun q : Square ↦ NormedSpace.exp ((q.2 : ℝ) • B₀)) :=
      NormedSpace.exp_continuous.comp ((continuous_subtype_val.comp continuous_snd).smul continuous_const)
    have hV : Continuous (fun q : Square ↦ ofLp (V₀ q i)) :=
      (PiLp.continuous_ofLp 2 _).comp ((continuous_apply i).comp hc)
    have hFormula (q : Square) :
        (v' q i : Vec3) = toLp 2 ((NormedSpace.exp ((q.2 : ℝ) • B₀)) *ᵥ ofLp (V₀ q i)) := by
      rw [show v' q i = ambientRotation (g q) (V₀ q) i from rfl, ambientRotation_apply]
      apply WithLp.ofLp_injective (p := 2)
      simp only [rotationIsometry, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp]
      rfl
    simp_rw [hFormula]
    have hm : Continuous (fun q : Square ↦ NormedSpace.exp ((q.2 : ℝ) • B₀) *ᵥ ofLp (V₀ q i)) := by
      simpa only [Function.comp_apply, Matrix.mulVecCLM_apply] using
        ((Matrix.continuous_mulVecCLM.comp hg).clm_apply hV)
    exact (PiLp.continuous_toLp 2 _).comp hm
  let C := tangentBundleModelSpaceHomeomorph Iₐ
  let Z (q : Square) : TangentBundle Iₐ A := C.symm (j (u.map q), v' q)
  have hZ : Continuous Z := C.symm.continuous.comp
    (((sphereProductInclusion_contMDiff D).continuous.comp u.map.continuous).prodMk hc')
  apply continuous_iff_continuousAt.2
  intro q
  have hU := sphereProductInclusion_mem_ambientOpen D (u.map q)
  have hN := ((contMDiffOn_sphereProductNormalize D) _ hU).contMDiffAt
    ((sphereProductAmbientOpen D).isOpen.mem_nhds hU)
  let f := tangentMap Iₐ Iₛ (sphereProductNormalize D)
  have hF : ContinuousAt (f ∘ Z) q :=
    (hN.continuousAt_tangentMap (x₀ := Z q) (by simp)).comp hZ.continuousAt
  refine hF.congr (Filter.Eventually.of_forall ?_)
  intro p
  have hRaw := roundGraphPhysicalTangentFrame_raw G φ u T p (v p)
  change f (Z p) = ⟨u.map p, roundGraphPhysicalTangentFrame G φ u T p (v p)⟩
  have hV := sphereProductNormalize_mfderiv_inclusion D (u.map p)
    (roundGraphPhysicalTangentFrame G φ u T p (v p))
  have hpv : (mfderiv Iₐ Iₛ (sphereProductNormalize D) (j (u.map p)) (v' p) : Fibre) =
      (roundGraphPhysicalTangentFrame G φ u T p (v p) : Fibre) := by
    change (mfderiv Iₐ Iₛ (sphereProductNormalize D) (sphereProductInclusion D (u.map p))
      (ambientRotation (g p) (V₀ p)) : Fibre) = _
    rw [← hRaw, hV]
    rfl
  change (⟨sphereProductNormalize D (j (u.map p)),
    mfderiv Iₐ Iₛ (sphereProductNormalize D) (j (u.map p)) (v' p)⟩ :
      TangentBundle Iₛ P) = _
  exact congrArg₂ (fun (x : P) (y : Fibre) ↦ (⟨x,y⟩ : TangentBundle Iₛ P))
    (sphereProductNormalize_inclusion D (u.map p)) hpv


/-- The round principal boundary planes are the actual brane tangent
conditions read in the compact physical tangent frame. -/
theorem roundGraphPhysicalTangentFrame_boundary (b : Bool) (s : ℝ) (v : Fibre) :
    let q := (stripParameter s, if b then chordFinish else chordStart)
    v ∈ roundGraphSpatialPlanes G φ u T b s ↔
      (NativeInterface.V2.graphBranes G φ (V2.decoration (if b then Y else X))).TangentAt
        (u.map q) (roundGraphPhysicalTangentFrame G φ u T q v) := by
  intro q
  have hEdge : roundGraphSpatialEdgePoint G φ u b s = u.map q := by
    cases b
    · change w (stripParameter s, chordStart) = u.map (stripParameter s, chordStart)
      have h := heightGraphStripStraightenedMap_forward G X Y φ u (stripParameter s, chordStart)
      change chordFlow B 0 0 (w (stripParameter s, chordStart)) = _ at h
      rwa [chordFlow_self] at h
    · change TiltedTorus.productRotation (graphHeightUpperRotation G φ X Y)
        (w (stripParameter s, chordFinish)) = u.map (stripParameter s, chordFinish)
      rw [← roundGraphHeight_timeOne_eq_productRotation G φ X Y]
      simpa only [chordFinish, Set.Icc.coe_one] using
        heightGraphStripStraightenedMap_forward G X Y φ u (stripParameter s, chordFinish)
  have hFrame : (roundGraphSpatialEdgeFrame G φ u T b s v : Fibre) =
      (roundGraphPhysicalTangentFrame G φ u T q v : Fibre) := by
    cases b
    · change T.tangentFromModel (stripParameter s, chordStart) v =
        chordFlowTangentTransport B (sphereProductForm_isSymplectic D).isNondegenerate (w (stripParameter s, chordStart)) 0
          (T.tangentFromModel (stripParameter s, chordStart) v)
      rw [chordFlowTangentTransport_apply, show chordFlow B 0 0 = id from funext (chordFlow_self B 0),
        mfderiv_id]
      rfl
    · let q₁ := (stripParameter s, chordFinish)
      let R := TiltedTorus.productRotation (graphHeightUpperRotation G φ X Y)
      change (R.mfderivToContinuousLinearEquiv (by simp) (w q₁)) (T.tangentFromModel q₁ v) =
        chordFlowTangentTransport B (sphereProductForm_isSymplectic D).isNondegenerate (w q₁) 1 (T.tangentFromModel q₁ v)
      rw [chordFlowTangentTransport_apply, roundGraphHeight_timeOne_eq_productRotation G φ X Y]
      exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe R (by simp)) _
  have h := roundGraphSpatialPlanes_mem G φ u T b s v
  have hh := congrArg₂ (fun (x : P) (y : Fibre) ↦
    (NativeInterface.V2.graphBranes G φ (V2.decoration (if b then Y else X))).TangentAt x y) hEdge hFrame
  rw [← hh]
  exact h

end JainFirst.Unconditional.Polygon.Index
