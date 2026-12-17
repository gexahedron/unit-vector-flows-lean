module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
public import JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity
public import JainFirst.Floer.V4.PairExistence.SphereRawTransport
public import JainFirst.GraphNativeStripConcentration
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import JainFirst.Floer.V4.PairExistence.GraphAxisSmooth
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity

/-!
# The actual physical frame for a planar-times-round strip

One chooses the horizontal planar frame and reads the spherical frames
from finite transports of the actual strip. The ambient linear maps
are genuinely continuous on the compactification and smooth on the
physical closed strip. No prescribed end frame or asymptotic rates are
needed to construct them.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer
open Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6100000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "R²" => (EuclideanSpace ℝ (Fin 2))
local notation "R³" => (Fin 3 → ℝ)
local notation "SO₃" => (Matrix.specialOrthogonalGroup (Fin 3) ℝ)

section Frames

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Jointly continuous actual frame of an embedded compactified strip,
with its ambient operator norm readout smooth on the physical strip. -/
structure CobordismFixedBoundaryAmbientFrame
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (u : C(Square, M)) where
  frame : ∀ q, E ≃L[ℝ] TangentSpace I (u q)
  matrix : C(Square, E →L[ℝ] W)
  matrix_eq : ∀ q v, matrix q v = mfderiv I 𝓘(ℝ, W) i (u q) (frame q v)
  matrix_smooth : ContDiffOn ℝ ∞ (fun w : Point ↦ matrix (stripParameter w.1, chordParameter w.2)) closedStrip

section Product

variable {E' W' H' M' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I ∞ M] [IsManifold J ∞ M']

omit [IsManifold I ∞ M] [IsManifold J ∞ M'] in
theorem cobordismFixedBoundary_prodDerivative
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (j : SmoothEmbedding J 𝓘(ℝ, W') ∞ M' W')
    (x : M × M') (v : TangentSpace (I.prod J) x) :
    (mfderiv (I.prod J) 𝓘(ℝ, W × W') (Prod.map i j) x v : W × W') =
      (mfderiv I 𝓘(ℝ, W) i x.1 v.1, mfderiv J 𝓘(ℝ, W') j x.2 v.2) := by
  let f : M × M' → W × W' := Prod.map i j
  have hi := i.contMDiff.mdifferentiableAt (by simp) (x := x.1)
  have hj := j.contMDiff.mdifferentiableAt (by simp) (x := x.2)
  have hf : MDifferentiableAt (I.prod J) 𝓘(ℝ, W × W') f x :=
    (hi.comp x mdifferentiableAt_fst).prodMk_space (hj.comp x mdifferentiableAt_snd)
  apply Prod.ext
  · let L := ContinuousLinearMap.fst ℝ W W'
    have hp := mfderiv_comp_apply x L.differentiableAt.mdifferentiableAt hf v
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hp
    change (mfderiv (I.prod J) 𝓘(ℝ, W) (i ∘ Prod.fst) x v : W) =
      (mfderiv (I.prod J) 𝓘(ℝ, W × W') f x v).1 at hp
    have hd := mfderiv_comp_apply x hi mdifferentiableAt_fst v
    rw [mfderiv_fst] at hd
    exact hp.symm.trans hd
  · let L := ContinuousLinearMap.snd ℝ W W'
    have hp := mfderiv_comp_apply x L.differentiableAt.mdifferentiableAt hf v
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hp
    change (mfderiv (I.prod J) 𝓘(ℝ, W') (j ∘ Prod.snd) x v : W') =
      (mfderiv (I.prod J) 𝓘(ℝ, W × W') f x v).2 at hp
    have hd := mfderiv_comp_apply x hj mdifferentiableAt_snd v
    rw [mfderiv_snd] at hd
    exact hp.symm.trans hd

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] [I.Boundaryless] [J.Boundaryless]

/-- Actual product of the ambient embeddings, read in the single normed
space model on the product. -/
def cobordismFixedBoundary_prodAmbient
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    (j : SmoothEmbedding J 𝓘(ℝ, W') ∞ M' W') :
    SmoothEmbedding (I.prod J) 𝓘(ℝ, W × W') ∞ (M × M') (W × W') := by
  have h : ContMDiff (I.prod J) 𝓘(ℝ, W × W') ∞ (Prod.map i j) :=
    (i.contMDiff.comp contMDiff_fst).prodMk_space (j.contMDiff.comp contMDiff_snd)
  refine SmoothEmbedding.ofIsSmoothEmbedding (Prod.map i j)
    ⟨h.isImmersion_of_injective_mfderiv (by simp) ?_,
      (i.isSmoothEmbedding.prodMap j.isSmoothEmbedding).isEmbedding⟩
  intro x v v' hv
  have hv' : (mfderiv I 𝓘(ℝ, W) i x.1 v.1, mfderiv J 𝓘(ℝ, W') j x.2 v.2) =
      (mfderiv I 𝓘(ℝ, W) i x.1 v'.1, mfderiv J 𝓘(ℝ, W') j x.2 v'.2) :=
    (cobordismFixedBoundary_prodDerivative i j x v).symm.trans
      (hv.trans (cobordismFixedBoundary_prodDerivative i j x v'))
  exact Prod.ext
    (i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) _ (congrArg Prod.fst hv'))
    (j.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) _ (congrArg Prod.snd hv'))

@[simp] theorem cobordismFixedBoundary_prodAmbient_apply
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    (j : SmoothEmbedding J 𝓘(ℝ, W') ∞ M' W') (x : M × M') :
    cobordismFixedBoundary_prodAmbient i j x = (i x.1, j x.2) := by
  simp [cobordismFixedBoundary_prodAmbient, Prod.map]

/-- Form the actual product frame with the same compactified parameter in
both factors. -/
def CobordismFixedBoundaryAmbientFrame.prodMap
    {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
    {j : SmoothEmbedding J 𝓘(ℝ, W') ∞ M' W'} {u : C(Square, M)} {v : C(Square, M')}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (a : CobordismFixedBoundaryAmbientFrame i u) (b : CobordismFixedBoundaryAmbientFrame j v) :
    CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_prodAmbient i j) (u.prodMk v) := by
  let e (q : Square) : (E × E') ≃L[ℝ] TangentSpace (I.prod J) (u.prodMk v q) :=
    (a.frame q).prodCongr (b.frame q)
  let A (q : Square) : E × E' →L[ℝ] W × W' := (a.matrix q).prodMap (b.matrix q)
  have hc : Continuous A := continuous_clm_apply.2 fun x ↦
    (a.matrix.continuous.clm_apply continuous_const).prodMk (b.matrix.continuous.clm_apply continuous_const)
  refine ⟨e, ⟨A, hc⟩, ?_, ?_⟩
  · intro q x
    have hc' : ⇑(cobordismFixedBoundary_prodAmbient i j) = Prod.map i j := by
      funext y
      simp [Prod.map]
    let y : E × E' := ((a.frame q) x.1, (b.frame q) x.2)
    change A q x = (mfderiv (I.prod J) 𝓘(ℝ, W × W') (cobordismFixedBoundary_prodAmbient i j)
      (u q, v q) y : W × W')
    rw [hc', cobordismFixedBoundary_prodDerivative]
    exact Prod.ext (a.matrix_eq q x.1) (b.matrix_eq q x.2)
  · apply contDiffOn_clm_apply.2
    intro x
    exact (a.matrix_smooth.clm_apply contDiffOn_const).prodMk (b.matrix_smooth.clm_apply contDiffOn_const)

end Product
end Frames

/-- The selected planar factor uses its exact Euclidean tangent. -/
def cobordismFixedBoundary_complexFrame (u : C(Square, ℂ)) :
    CobordismFixedBoundaryAmbientFrame (SmoothEmbedding.id (I := 𝓘(ℝ, ℂ)) (n := ∞) (M := ℂ)) u := by
  refine ⟨fun q ↦ (tangentSpaceCastModel 𝓘(ℝ, ℂ) (u q)).symm,
    ContinuousMap.const _ (ContinuousLinearMap.id ℝ ℂ), ?_, contDiffOn_const⟩
  intro q v
  rw [SmoothEmbedding.coe_id, mfderiv_id]
  rfl

/-- The exact round sphere inclusion as a smooth embedding. -/
def cobordismFixedBoundary_sphereInclusion :
    SmoothEmbedding (𝓡 2) 𝓘(ℝ, Vec3) ∞ UnitSphere Vec3 := by
  let _ : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩
  refine SmoothEmbedding.ofIsSmoothEmbedding ((↑) : UnitSphere → Vec3)
    ⟨contMDiff_coe_sphere.isImmersion_of_injective_mfderiv (by simp) ?_,
      isometry_subtype_coe.isEmbedding⟩
  intro x v w h
  let L : R² →L[ℝ] Vec3 := mfderiv (𝓡 2) 𝓘(ℝ, Vec3) ((↑) : UnitSphere → Vec3) x
  have h' : L v = L w := h
  have hn := norm_mvfderiv_unitSphere_coe x (v - w)
  change ‖L (v - w)‖ = _ at hn
  rw [map_sub, h', sub_self, norm_zero] at hn
  apply sub_eq_zero.mp
  apply (tangentSpaceCastModel (𝓡 2) x).injective
  simpa only [map_zero] using norm_eq_zero.mp hn.symm

private theorem cobordismFixedBoundary_sphereInclusion_coe :
    ⇑cobordismFixedBoundary_sphereInclusion = ((↑) : UnitSphere → Vec3) := by
  simp only [cobordismFixedBoundary_sphereInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]

/-- Use the genuine finite rotation of the compactified sphere strip to
obtain both continuity and smoothness of its operator norm frame. -/
theorem exists_cobordismFixedBoundary_sphereFrame (u : C(Square, UnitSphere))
    (hu : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap u) closedStrip) :
    Nonempty (CobordismFixedBoundaryAmbientFrame cobordismFixedBoundary_sphereInclusion u) := by
  obtain ⟨T⟩ := exists_sphereStripTransport u hu
  let p := u (stripTransportMidpoint, stripTransportMidpoint)
  let R (q : Square) : SO₃ := ⟨T.matrix q, T.orthogonal q⟩
  let r (q : Square) := TiltedTorus.sphereRotation (R q)
  have hrot (q : Square) : r q p = u q := by
    apply Subtype.ext
    apply ofLp_injective (p := 2)
    rw [show ofLp (r q p : Vec3) = (R q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp (p : Vec3)
      from TiltedTorus.sphereRotation_coordinates _ _]
    exact T.transport q
  let e (q : Square) : R² ≃L[ℝ] TangentSpace (𝓡 2) (u q) :=
    (((tangentSpaceCastModel (𝓡 2) p).symm.trans
      ((r q).mfderivToContinuousLinearEquiv (by simp) p))).trans
      (tangentSpaceCast (𝓡 2) _ (u q))
  let A (q : Square) : R² →L[ℝ] Vec3 :=
    (mfderiv (𝓡 2) 𝓘(ℝ, Vec3) cobordismFixedBoundary_sphereInclusion (u q)).comp (e q).toContinuousLinearMap
  have hA (q : Square) (v : R²) :
      ofLp (A q v) = T.matrix q *ᵥ sphereRawTangent p v := by
    change ofLp (mfderiv (𝓡 2) 𝓘(ℝ, Vec3) cobordismFixedBoundary_sphereInclusion (u q) (e q v)) = _
    rw [cobordismFixedBoundary_sphereInclusion_coe]
    let w : R² := mfderiv (𝓡 2) (𝓡 2) (r q) p v
    have he : (e q v : R²) = w := by
      rw [show e q = (((tangentSpaceCastModel (𝓡 2) p).symm.trans
        ((r q).mfderivToContinuousLinearEquiv (by simp) p))).trans
        (tangentSpaceCast (𝓡 2) (r q p) (u q)) from rfl,
        ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply]
      exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) _
    have hb (y : UnitSphere) (w : R²) :
        ofLp (mfderiv (𝓡 2) 𝓘(ℝ, Vec3) ((↑) : UnitSphere → Vec3) y w : Vec3) = sphereRawTangent y w := by
      rw [sphereRawTangent, mvfderiv_apply_eq_mfderiv_apply]
    rw [hb, he, ← hrot q]
    exact sphereRawTangent_sphereRotation (R q) p v
  have hc : Continuous A := continuous_clm_apply.2 fun v ↦ by
    have h : Continuous (fun q : Square ↦ T.matrix q *ᵥ sphereRawTangent p v) :=
      (contDiff_mulVec_three (n := ∞)).continuous.comp (T.matrix.continuous.prodMk continuous_const)
    let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
    have hEq : (fun q : Square ↦ A q v) = L.symm ∘ fun q ↦ T.matrix q *ᵥ sphereRawTangent p v := by
      funext q
      apply L.injective
      exact (hA q v).trans (L.apply_symm_apply _).symm
    rw [hEq]
    exact L.symm.continuous.comp h
  refine ⟨⟨e, ⟨A, hc⟩, fun _ _ ↦ rfl, ?_⟩⟩
  apply contDiffOn_clm_apply.2
  intro v
  have h : ContDiffOn ℝ ∞ (fun w : Point ↦
      T.matrix (stripParameter w.1, chordParameter w.2) *ᵥ sphereRawTangent p v) closedStrip :=
    contDiff_mulVec_three.comp_contDiffOn (T.smooth.prodMk contDiffOn_const)
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  refine (L.symm.contDiff.comp_contDiffOn h).congr fun w _ ↦ ?_
  apply L.injective
  exact (hA _ _).trans (L.apply_symm_apply _).symm

/-- Literal ambient inclusion of the remaining finite sphere product. -/
def cobordismFixedBoundary_sphereProductInclusion (D : Type) [Fintype D] :
    SmoothEmbedding (sphereProductModel D) 𝓘(ℝ, D → Vec3) ∞ (D → UnitSphere) (D → Vec3) :=
  SmoothEmbedding.ofIsSmoothEmbedding (sphereProductInclusion D)
    ⟨sphereProductInclusion_isImmersion D, (sphereProductInclusion_isometry D).isEmbedding⟩

/-- The remaining round sphere coordinates can be transported
simultaneously. The formula is the actual full ambient frame. -/
theorem exists_cobordismFixedBoundary_sphereProductFrame
    (D : Type) [Fintype D] (u : C(Square, D → UnitSphere))
    (hu : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap u) closedStrip) :
    Nonempty (CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_sphereProductInclusion D) u) := by
  obtain ⟨T⟩ := exists_stripProductTransport u hu
  have hc : Continuous T.ambientTangentFrame := continuous_clm_apply.2 fun x ↦
    T.continuous_ambientTangentFrame_apply.comp (continuous_id.prodMk continuous_const)
  refine ⟨⟨T.tangentFromModel, ⟨T.ambientTangentFrame, hc⟩, ?_, ?_⟩⟩
  · intro q v
    have he : ⇑(cobordismFixedBoundary_sphereProductInclusion D) = sphereProductInclusion D := by
      rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
    rw [he]
    rfl
  · apply contDiffOn_clm_apply.2
    intro v
    apply contDiffOn_pi.2
    intro d
    let x := sphereRawTangent (u (stripTransportMidpoint, stripTransportMidpoint) d) (v d)
    let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
    have h : ContDiffOn ℝ ∞ (fun w : Point ↦
        T.matrixMap (stripParameter w.1, chordParameter w.2) d *ᵥ x) closedStrip := by
      let K := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Matrix (Fin 3) (Fin 3) ℝ) d
      exact contDiff_mulVec_three.comp_contDiffOn
        ((K.contDiff.comp_contDiffOn T.matrixMap_smooth).prodMk contDiffOn_const)
    refine (L.symm.contDiff.comp_contDiffOn h).congr fun w _ ↦ ?_
    apply L.injective
    exact (T.ambientTangentFrame_apply _ v d).trans (L.apply_symm_apply _).symm

end JainFirst.Pairwise
