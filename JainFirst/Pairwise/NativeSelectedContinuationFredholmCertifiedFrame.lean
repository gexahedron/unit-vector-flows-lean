module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionFrameConstruct
import all JainFirst.Pairwise.CobordismFixedBoundaryCertifiedSphereFrame
import all JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
import all JainFirst.Floer.V4.PairExistence.StripSphereTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity
import all JainFirst.Floer.StripDomain
import all JainFirst.Native.BlockF2TraceBound

/-! Preserve the exact certified finite rotation products alongside the tube-ready ambient frames. -/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "R²" => (EuclideanSpace ℝ (Fin 2))
local notation "SO₃" => (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
local notation "R³" => Fin 3 → ℝ
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "raw" => (fun x : UnitSphere ↦ ofLp (x : Vec3))
local notation "rawSphere" => (fun x : UnitSphere ↦ ofLp (x : Vec3))

def continuationRetainedReadRotation (p : UnitSphere) (A : M₃) : R² →L[ℝ] Vec3 :=
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  L.symm.toContinuousLinearMap.comp (A.mulVecLin.toContinuousLinearMap.comp
    (mfderiv (𝓡 2) 𝓘(ℝ, R³) raw p))

theorem continuationRetainedReadRotation_apply (p : UnitSphere) (A : M₃) (v : R²) :
    ofLp (continuationRetainedReadRotation p A v) = A *ᵥ sphereRawTangent p v := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  change L (L.symm (A *ᵥ mfderiv (𝓡 2) 𝓘(ℝ, R³) raw p v)) = _
  rw [L.apply_symm_apply, sphereRawTangent_eq_mvfderiv, mvfderiv_apply_eq_mfderiv_apply]

theorem contDiff_continuationRetainedReadRotation (p : UnitSphere) :
    ContDiff ℝ ∞ (continuationRetainedReadRotation p) := by
  apply contDiff_clm_apply_iff.2
  intro v
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hc : ContDiff ℝ ∞ (fun A : M₃ ↦ A *ᵥ sphereRawTangent p v) :=
    contDiff_mulVec_three.comp (contDiff_id.prodMk contDiff_const)
  have he : (fun A ↦ continuationRetainedReadRotation p A v) =
      fun A ↦ L.symm (A *ᵥ sphereRawTangent p v) := by
    funext A
    apply L.injective
    exact (continuationRetainedReadRotation_apply p A v).trans (L.apply_symm_apply _).symm
  rw [he]
  exact L.symm.contDiff.comp hc

theorem continuationRetained_sphereInclusion_coe :
    ⇑cobordismFixedBoundary_sphereInclusion = ((↑) : UnitSphere → Vec3) := by
  exact cobordismFixedBoundary_sphereInclusion_coe

theorem continuationRetained_rawTangent_eq (y : UnitSphere) (w : R²) :
    ofLp (mfderiv (𝓡 2) 𝓘(ℝ, Vec3) ((↑) : UnitSphere → Vec3) y w : Vec3) =
      sphereRawTangent y w := by
  rw [sphereRawTangent, mvfderiv_apply_eq_mfderiv_apply]

def continuationRetainedCertFrameSphere (u : C(Square, UnitSphere))
    (T : SphereStripTransport u) :
    CobordismFixedBoundaryAmbientFrame cobordismFixedBoundary_sphereInclusion u := by
  let p := u (stripTransportMidpoint, stripTransportMidpoint)
  let R (q : Square) : SO₃ := ⟨T.matrix q, T.orthogonal q⟩
  let r (q : Square) := TiltedTorus.sphereRotation (R q)
  have hrot (q : Square) : r q p = u q := by
    apply Subtype.ext
    apply ofLp_injective (p := 2)
    rw [show ofLp (r q p : Vec3) = (R q : M₃) *ᵥ ofLp (p : Vec3)
      from TiltedTorus.sphereRotation_coordinates _ _]
    exact T.transport q
  let e (q : Square) : R² ≃L[ℝ] TangentSpace (𝓡 2) (u q) :=
    (((tangentSpaceCastModel (𝓡 2) p).symm.trans
      ((r q).mfderivToContinuousLinearEquiv (by simp) p))).trans
      (tangentSpaceCast (𝓡 2) _ (u q))
  let G := continuationRetainedReadRotation p
  let hG := contDiff_continuationRetainedReadRotation p
  refine ⟨e, (⟨G, hG.continuous⟩ : C(_, _)).comp T.matrix, ?_, hG.comp_contDiffOn T.smooth⟩
  intro q v
  apply ofLp_injective (p := 2)
  change ofLp (G (T.matrix q) v) =
    ofLp (mfderiv (𝓡 2) 𝓘(ℝ, Vec3) cobordismFixedBoundary_sphereInclusion (u q) (e q v))
  rw [continuationRetainedReadRotation_apply, continuationRetained_sphereInclusion_coe]
  let w : R² := mfderiv (𝓡 2) (𝓡 2) (r q) p v
  have he : (e q v : R²) = w := by
    rw [show e q = (((tangentSpaceCastModel (𝓡 2) p).symm.trans
      ((r q).mfderivToContinuousLinearEquiv (by simp) p))).trans
      (tangentSpaceCast (𝓡 2) (r q p) (u q)) from rfl,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply]
    exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) _
  rw [continuationRetained_rawTangent_eq, he, ← hrot q]
  exact (sphereRawTangent_sphereRotation (R q) p v).symm

section Product
variable {D : Type} [Fintype D]

def continuationRetainedReadProductRotation (p : D → UnitSphere) (A : D → M₃) :
    (D → R²) →L[ℝ] D → Vec3 :=
  ContinuousLinearMap.pi fun d ↦ (continuationRetainedReadRotation (p d) (A d)).comp (ContinuousLinearMap.proj d)

theorem contDiff_continuationRetainedReadProductRotation (p : D → UnitSphere) :
    ContDiff ℝ ∞ (continuationRetainedReadProductRotation p) := by
  apply contDiff_clm_apply_iff.2
  intro v
  apply contDiff_pi.2
  intro d
  change ContDiff ℝ ∞ (fun A : D → M₃ ↦ continuationRetainedReadRotation (p d) (A d) (v d))
  exact ((contDiff_continuationRetainedReadRotation (p d)).comp (contDiff_apply ℝ (fun _ : D ↦ M₃) d)).clm_apply contDiff_const

theorem continuationRetainedReadProductRotation_eq
    (u : C(Square, D → UnitSphere)) (T : StripProductTransport u) (q : Square) (v : D → R²) :
    continuationRetainedReadProductRotation (u (stripTransportMidpoint, stripTransportMidpoint))
      (T.matrixMap q) v =
    mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3) (sphereProductInclusion D) (u q)
      (T.tangentFromModel q v) := by
  funext d
  apply ofLp_injective (p := 2)
  change ofLp (continuationRetainedReadRotation (u (stripTransportMidpoint, stripTransportMidpoint) d)
    (T.matrixMap q d) (v d)) = ofLp (T.ambientTangentFrame q v d)
  exact (continuationRetainedReadRotation_apply _ _ _).trans (T.ambientTangentFrame_apply q v d).symm

def continuationRetainedCertFrameSphereProduct (u : C(Square, D → UnitSphere))
    (T : StripProductTransport u) :
    CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_sphereProductInclusion D) u := by
  let G := continuationRetainedReadProductRotation (u (stripTransportMidpoint, stripTransportMidpoint))
  let hG := contDiff_continuationRetainedReadProductRotation (u (stripTransportMidpoint, stripTransportMidpoint))
  refine ⟨T.tangentFromModel, (⟨G, hG.continuous⟩ : C(_, _)).comp T.matrixMap, ?_,
    hG.comp_contDiffOn T.matrixMap_smooth⟩
  intro q v
  have he : ⇑(cobordismFixedBoundary_sphereProductInclusion D) = sphereProductInclusion D := by
    rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  rw [he]
  exact continuationRetainedReadProductRotation_eq u T q v

end Product

/-- Choose a quantifiably bounded actual ambient sphere frame along the
original compactified continuation map, allowing arbitrary chord paths. -/
theorem exists_nativeContinuation_sphereFrameBounded_withTransport (u : C(Square, UnitSphere))
    (hu : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap u) closedStrip)
    {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (rawSphere ∘ stripMap u) closedStrip z‖ ≤ B) :
    ∃ F : CobordismFixedBoundaryAmbientFrame cobordismFixedBoundary_sphereInclusion u,
      (∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip,
        ‖fderivWithin ℝ (stripMap F.matrix) closedStrip z‖ ≤ C) ∧
      ∃ T : SphereStripTransport u, SphereStripCertifiedTails u T.matrix ∧
        F = continuationRetainedCertFrameSphere u T := by
  obtain ⟨T, hCert⟩ := exists_sphereStripTransport_certified u hu
  obtain ⟨C, hC, hMat⟩ :=
    hCert.exists_globalFirstJetBound (raw_stripMap_contDiffOn u hu) T.smooth hB₀ hB
  let F := continuationRetainedCertFrameSphere u T
  refine ⟨F, ?_, T, hCert, rfl⟩
  exact exists_nativeContinuation_comp_firstJetBound T.matrix
    (continuationRetainedReadRotation (u (stripTransportMidpoint, stripTransportMidpoint)))
    (contDiff_continuationRetainedReadRotation _) T.smooth hC hMat

variable {D : Type} [Fintype D]

/-- Same exact finite-product frame, with the first derivative certified
simultaneously for all sphere components. -/
theorem exists_nativeContinuation_productSphereFrameBounded_withTransport
    (u : C(Square, D → UnitSphere))
    (hu : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap u) closedStrip)
    (hB : ∀ d : D, ∃ B ≥ 0, ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (fun w ↦ rawSphere (stripMap u w d)) closedStrip z‖ ≤ B) :
    ∃ F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_sphereProductInclusion D) u,
      (∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip,
        ‖fderivWithin ℝ (stripMap F.matrix) closedStrip z‖ ≤ C) ∧
      ∃ T : StripProductTransport u,
        (∀ k, SphereStripCertifiedTails (stripSphereCoordinate u k) (T.coords k).matrix) ∧
        F = continuationRetainedCertFrameSphereProduct u T := by
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified u hu
  have hMat (d : D) : ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (stripMap ((T.coords d).matrix)) closedStrip z‖ ≤ C := by
    obtain ⟨B, hB₀, hBd⟩ := hB d
    let ud := stripSphereCoordinate u d
    have hud : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap ud) closedStrip := by
      exact (contMDiff_apply (i := d)).comp_contMDiffOn hu
    exact (hCert d).exists_globalFirstJetBound (raw_stripMap_contDiffOn ud hud)
      (T.coords d).smooth hB₀ hBd
  choose C hC hCd using hMat
  let L (z : Point) (d : D) :=
    fderivWithin ℝ (stripMap (T.coords d).matrix) closedStrip z
  let sumC := ∑ d, C d
  have hSum : 0 ≤ sumC := Finset.sum_nonneg fun d _ ↦ hC d
  have hprod (z : Point) (hz : z ∈ closedStrip) :
      ‖fderivWithin ℝ (stripMap T.matrixMap) closedStrip z‖ ≤ sumC := by
    have hp : HasFDerivWithinAt (stripMap T.matrixMap)
        (ContinuousLinearMap.pi (L z)) closedStrip z := by
      apply hasFDerivWithinAt_pi.2
      intro d
      exact ((((T.coords d).smooth.differentiableOn (by simp)) z hz).hasFDerivWithinAt)
    rw [hp.fderivWithin (uniqueDiffOn_closedStrip z hz)]
    apply ContinuousLinearMap.opNorm_le_bound _ hSum
    intro w
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hSum (norm_nonneg _))]
    intro d
    have hd := Finset.single_le_sum (f := C) (fun d _ ↦ hC d) (Finset.mem_univ d)
    exact ((L z d).le_opNorm w).trans (mul_le_mul_of_nonneg_right
      ((hCd d z hz).trans hd) (norm_nonneg _))
  let F := continuationRetainedCertFrameSphereProduct u T
  refine ⟨F, ?_, T, hCert, rfl⟩
  exact exists_nativeContinuation_comp_firstJetBound T.matrixMap
    (continuationRetainedReadProductRotation (u (stripTransportMidpoint, stripTransportMidpoint)))
    (contDiff_continuationRetainedReadProductRotation _) T.matrixMap_smooth hSum hprod



end JainFirst.Pairwise
