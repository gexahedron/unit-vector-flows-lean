module

public import JainFirst.Pairwise.CobordismFixedBoundaryFrameMatrixProfile
public import JainFirst.Floer.V4.PairExistence.StripProductTransportTailC1
import all JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame

/-!
# Quantitative certified physical sphere frames

Use the very rotations determining the tangent frames, together with the
certificate for their two true constant end faces. The ambient operator
is a fixed smooth readout of those rotations, so its physical derivative
inherits their rate, including on both spatial boundaries.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => closedStrip
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
local notation "R²" => (EuclideanSpace ℝ (Fin 2))
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => (Matrix (Fin 3) (Fin 3) ℝ)
local notation "SO₃" => (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
local notation "raw" => (fun x : UnitSphere ↦ ofLp (x : Vec3))

private def fixedBoundary_readRotation (p : UnitSphere) (A : M₃) : R² →L[ℝ] Vec3 :=
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  L.symm.toContinuousLinearMap.comp (A.mulVecLin.toContinuousLinearMap.comp
    (mfderiv (𝓡 2) 𝓘(ℝ, R³) raw p))

private theorem fixedBoundary_readRotation_apply (p : UnitSphere) (A : M₃) (v : R²) :
    ofLp (fixedBoundary_readRotation p A v) = A *ᵥ sphereRawTangent p v := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  change L (L.symm (A *ᵥ mfderiv (𝓡 2) 𝓘(ℝ, R³) raw p v)) = _
  rw [L.apply_symm_apply, sphereRawTangent_eq_mvfderiv, mvfderiv_apply_eq_mfderiv_apply]

private theorem contDiff_fixedBoundary_readRotation (p : UnitSphere) :
    ContDiff ℝ ∞ (fixedBoundary_readRotation p) := by
  apply contDiff_clm_apply_iff.2
  intro v
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hc : ContDiff ℝ ∞ (fun A : M₃ ↦ A *ᵥ sphereRawTangent p v) :=
    contDiff_mulVec_three.comp (contDiff_id.prodMk contDiff_const)
  have he : (fun A ↦ fixedBoundary_readRotation p A v) =
      fun A ↦ L.symm (A *ᵥ sphereRawTangent p v) := by
    funext A
    apply L.injective
    exact (fixedBoundary_readRotation_apply p A v).trans (L.apply_symm_apply _).symm
  rw [he]
  exact L.symm.contDiff.comp hc

private def fixedBoundary_certFrameSphere (u : C(Square, UnitSphere))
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
  let G := fixedBoundary_readRotation p
  let hG := contDiff_fixedBoundary_readRotation p
  refine ⟨e, (⟨G, hG.continuous⟩ : C(_, _)).comp T.matrix, ?_, hG.comp_contDiffOn T.smooth⟩
  intro q v
  apply ofLp_injective (p := 2)
  change ofLp (G (T.matrix q) v) =
    ofLp (mfderiv (𝓡 2) 𝓘(ℝ, Vec3) cobordismFixedBoundary_sphereInclusion (u q) (e q v))
  rw [fixedBoundary_readRotation_apply, cobordismFixedBoundary_sphereInclusion_coe]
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
  exact (sphereRawTangent_sphereRotation (R q) p v).symm

/-- The actual sphere strip has one genuine frame carrying the same
positive rate on its two entire compactified end faces. -/
theorem exists_cobordismFixedBoundary_certifiedSphereFrame
    (u : C(Square, UnitSphere))
    (hu : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap u) S)
    (a : Bool → UnitSphere) (ha : ∀ positive t, u (side positive, t) = a positive)
    {r : ℝ} (hr : 0 < r)
    (hRaw : ∀ positive : Bool, ∃ C > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (raw ∘ stripMap u) S (s, t) ∧
      ‖raw (stripMap u (s, t)) - raw (a positive)‖ + ‖fderivWithin ℝ (raw ∘ stripMap u) S (s, t)‖ ≤
        C * Real.exp (-r * |s|)) :
    ∃ F : CobordismFixedBoundaryAmbientFrame cobordismFixedBoundary_sphereInclusion u,
      ∀ positive : Bool, CobordismFixedBoundaryMatrixProfile F.matrix positive (fun s ↦ Real.exp (-r * |s|)) := by
  obtain ⟨T, hCert⟩ := exists_sphereStripTransport_certified u hu
  let F := fixedBoundary_certFrameSphere u T
  refine ⟨F, fun positive ↦ ?_⟩
  have hρ := cobordismFixedBoundary_exponentialMatrixRate_tendsto hr positive
  obtain ⟨C, hC, hR⟩ := hRaw positive
  obtain ⟨B, hB, hEnd, hMat⟩ := hCert.exists_end_C1 positive (ha positive) hρ hC hR
  have h : CobordismFixedBoundaryMatrixProfile T.matrix positive (fun s ↦ Real.exp (-r * |s|)) :=
    ⟨hEnd, B, hB, hMat⟩
  exact h.comp T.smooth _ (contDiff_fixedBoundary_readRotation _) hρ

variable {D : Type} [Fintype D]

private def fixedBoundary_readProductRotation (p : D → UnitSphere) (A : D → M₃) :
    (D → R²) →L[ℝ] D → Vec3 :=
  ContinuousLinearMap.pi fun d ↦ (fixedBoundary_readRotation (p d) (A d)).comp (ContinuousLinearMap.proj d)

private theorem contDiff_fixedBoundary_readProductRotation (p : D → UnitSphere) :
    ContDiff ℝ ∞ (fixedBoundary_readProductRotation p) := by
  apply contDiff_clm_apply_iff.2
  intro v
  apply contDiff_pi.2
  intro d
  change ContDiff ℝ ∞ (fun A : D → M₃ ↦ fixedBoundary_readRotation (p d) (A d) (v d))
  exact ((contDiff_fixedBoundary_readRotation (p d)).comp (contDiff_apply ℝ (fun _ : D ↦ M₃) d)).clm_apply contDiff_const

private def fixedBoundary_certFrameSphereProduct (u : C(Square, D → UnitSphere))
    (T : StripProductTransport u) :
    CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_sphereProductInclusion D) u := by
  let G := fixedBoundary_readProductRotation (u (stripTransportMidpoint, stripTransportMidpoint))
  let hG := contDiff_fixedBoundary_readProductRotation (u (stripTransportMidpoint, stripTransportMidpoint))
  refine ⟨T.tangentFromModel, (⟨G, hG.continuous⟩ : C(_, _)).comp T.matrixMap, ?_,
    hG.comp_contDiffOn T.matrixMap_smooth⟩
  intro q v
  have he : ⇑(cobordismFixedBoundary_sphereProductInclusion D) = sphereProductInclusion D := by
    rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  rw [he]
  funext d
  apply ofLp_injective (p := 2)
  exact (fixedBoundary_readRotation_apply _ _ _).trans (T.ambientTangentFrame_apply q v d).symm

/-- The genuine finite spherical product has a simultaneous quantitative
actual tangent matrix on the two ends of the same strip. -/
theorem exists_cobordismFixedBoundary_certifiedSphereProductFrame
    (u : C(Square, D → UnitSphere))
    (hu : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap u) S)
    (a : Bool → D → UnitSphere) (ha : ∀ positive t, u (side positive, t) = a positive)
    {r : ℝ} (hr : 0 < r)
    (hRaw : ∀ (positive : Bool) (d : D), ∃ C > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (fun z ↦ raw (stripMap u z d)) S (s, t) ∧
      ‖raw (stripMap u (s, t) d) - raw (a positive d)‖ +
        ‖fderivWithin ℝ (fun z ↦ raw (stripMap u z d)) S (s, t)‖ ≤ C * Real.exp (-r * |s|)) :
    ∃ F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_sphereProductInclusion D) u,
      ∀ positive : Bool, CobordismFixedBoundaryMatrixProfile F.matrix positive (fun s ↦ Real.exp (-r * |s|)) := by
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified u hu
  let F := fixedBoundary_certFrameSphereProduct u T
  refine ⟨F, fun positive ↦ ?_⟩
  have hρ := cobordismFixedBoundary_exponentialMatrixRate_tendsto hr positive
  have hn : ∀ᶠ s in tail positive, 0 ≤ Real.exp (-r * |s|) := Eventually.of_forall (fun _ ↦ Real.exp_nonneg _)
  have h : CobordismFixedBoundaryMatrixProfile T.matrixMap positive (fun s ↦ Real.exp (-r * |s|)) :=
    T.exists_certified_end_C1 hCert positive (ha positive) hρ hn (hRaw positive)
  exact h.comp T.matrixMap_smooth _ (contDiff_fixedBoundary_readProductRotation _) hρ

end JainFirst.Pairwise
