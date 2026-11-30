module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonReferenceTube
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonTubeUniform
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! The actual graph polygon tube has an open finite-feature domain for its two derivatives. -/

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {V E ι : Type} [Fintype E] [Fintype ι]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : ι → Option JainFirst.Floer.V2.Label)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → Vec3)
local notation "Rot" => (D → Matrix (Fin 3) (Fin 3) ℝ)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((ι → ℝ) × Rot)
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Q" => ((ι → Icc (0 : ℝ) 1) × (D → SO₃))

variable (x : Dart E → UnitSphere)

local notation "T" => graphPolygonTransportAmbient G φ labels x
local notation "Hᵥ" => roundGraphSpatialFibreHilbert (E := E)
local notation "Hᵣ" => roundGraphSpatialAmbientHilbert (E := E)

/-- Actual graph tube derivative in the fixed finite background directions. -/
def graphPolygonAmbientHorizontal (q : Z × Fibre) : Z →L[ℝ] Raw :=
  (fderiv ℝ (T) q).comp (ContinuousLinearMap.inl ℝ Z Fibre)

theorem contDiff_graphPolygonAmbientHorizontal :
    ContDiff ℝ ∞ (graphPolygonAmbientHorizontal G φ labels x) :=
  (contDiff_infty_iff_fderiv.1 (contDiff_graphPolygonTransportAmbient G φ labels x)).2.clm_comp contDiff_const

theorem contDiff_graphPolygonAmbientVertical :
    ContDiff ℝ ∞ (fiberDerivative (T)) :=
  (contDiff_infty_iff_fderiv.1 (contDiff_graphPolygonTransportAmbient G φ labels x)).2.clm_comp contDiff_const

/-- The open simultaneous Gram and sphere-normalization domain of the real tube. -/
def graphPolygonAmbientCoefficientGuard : Set (Z × Fibre) :=
  {q | Injective (fiberDerivative (T) q) ∧ (T) q ∈ sphereProductAmbientOpen D}

theorem isOpen_graphPolygonAmbientCoefficientGuard : IsOpen (graphPolygonAmbientCoefficientGuard G φ labels x) :=
  ((isOpen_spatialGramDomain (Hᵥ) (Hᵣ)).preimage
    ((contDiff_graphPolygonAmbientVertical G φ labels x).continuous)).inter
    ((sphereProductAmbientOpen D).isOpen.preimage (contDiff_graphPolygonTransportAmbient G φ labels x).continuous)

/-- The literal Gram inverse on the graph polygon tube. -/
def graphPolygonAmbientRead (q : Z × Fibre) : Raw →L[ℝ] Fibre :=
  spatialGramLeftInverse (Hᵥ) (Hᵣ) (fiberDerivative (T) q)

theorem contDiffOn_graphPolygonAmbientRead :
    ContDiffOn ℝ ∞ (graphPolygonAmbientRead G φ labels x) (graphPolygonAmbientCoefficientGuard G φ labels x) :=
  (contDiffOn_spatialGramLeftInverse (n := ⊤) (Hᵥ) (Hᵣ)).comp
    (contDiff_graphPolygonAmbientVertical G φ labels x).contDiffOn (fun _ h ↦ h.1)

theorem graphPolygonAmbientRead_apply {q : Z × Fibre} (hq : q ∈ graphPolygonAmbientCoefficientGuard G φ labels x)
    (v : Fibre) : graphPolygonAmbientRead G φ labels x q (fiberDerivative (T) q v) = v :=
  spatialGramLeftInverse_apply _ _ _ hq.1 _

/-- The vertical derivative is the native tube derivative followed by the real inclusion derivative. -/
theorem graphPolygonAmbientVertical_eq_native (q : Q) (v : Fibre) :
    let t := graphPolygonRotatedTube G φ labels x q
    fiberDerivative (T) (graphPolygonRotationParameters q,v) =
      (mfderiv Iₛ 𝓘(ℝ,Raw) (sphereProductInclusion D) (t v)).comp (mfderiv 𝓘(ℝ,Fibre) Iₛ t v) := by
  dsimp only
  let t := graphPolygonRotatedTube G φ labels x q
  let p : Z × Fibre := (graphPolygonRotationParameters q,v)
  have hh := hasFDerivAt_fiberDerivative (T) (p := p)
    ((contDiff_graphPolygonTransportAmbient G φ labels x).differentiable (by simp) p)
  have hf : HasFDerivAt (sphereProductInclusion D ∘ t) (fiberDerivative (T) p) v := by
    rw [← graphPolygonTransportAmbient_eq_rotatedTube G φ labels x q]
    exact hh
  have ht := (contMDiff_graphPolygonRotatedTube G φ labels x q).mdifferentiableAt (x := v) (by simp)
  have hI := (sphereProductInclusion_contMDiff D).mdifferentiableAt (x := t v) (by simp)
  have hChain := mfderiv_comp v hI ht
  apply ContinuousLinearMap.ext
  intro z
  calc
    (fiberDerivative (T) p) z = fderiv ℝ (sphereProductInclusion D ∘ t) v z :=
      DFunLike.congr_fun hf.fderiv.symm z
    _ = mvfderiv 𝓘(ℝ,Fibre) (sphereProductInclusion D ∘ t) v z :=
      (mvfderiv_eq_fderiv_apply _ _ _).symm
    _ = mfderiv 𝓘(ℝ,Fibre) 𝓘(ℝ,Raw) (sphereProductInclusion D ∘ t) v z :=
      mvfderiv_apply_eq_mfderiv_apply _ _ _
    _ = _ := DFunLike.congr_fun hChain z

private theorem graphPolygonInclusion_derivative_injective (y : P) :
    Injective (mfderiv Iₛ 𝓘(ℝ,Raw) (sphereProductInclusion D) y) := by
  intro v w he
  have hv := congrArg (mfderiv 𝓘(ℝ,Raw) Iₛ (sphereProductNormalize D) (sphereProductInclusion D y)) he
  rw [sphereProductNormalize_mfderiv_inclusion, sphereProductNormalize_mfderiv_inclusion] at hv
  exact (tangentSpaceCast Iₛ y _).injective hv

/-- The actual compact rotation and side-weight family has one product
neighborhood of regular ambient coefficients and a uniform positive fibre ball. -/
theorem exists_graphPolygonAmbientCoefficientGuard :
    ∃ (U : Set Z) (r : ℝ), IsOpen U ∧ 0 < r ∧
      range (graphPolygonRotationParameters : C(Q,Z)) ⊆ U ∧
      U ×ˢ ball (0 : Fibre) r ⊆ graphPolygonAmbientCoefficientGuard G φ labels x := by
  let : CompactSpace SO₃ := compactSpace_roundRotations
  let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  let K := range (graphPolygonRotationParameters : C(Q,Z))
  have hK : IsCompact K := isCompact_range (graphPolygonRotationParameters : C(Q,Z)).continuous
  obtain ⟨r,C,hr,_,_,e,he,_⟩ := exists_graphPolygonRotatedTube_radius G φ labels x
  have hCenter : K ×ˢ {(0 : Fibre)} ⊆ graphPolygonAmbientCoefficientGuard G φ labels x := by
    rintro ⟨z,v⟩ ⟨⟨q,rfl⟩,hv⟩
    have hv₀ : v = 0 := hv
    subst v
    refine ⟨?_,?_⟩
    · have h0 : (0 : Fibre) ∈ ball (0 : Fibre) r := mem_ball_self hr
      rw [graphPolygonAmbientVertical_eq_native G φ labels x q 0, ← he q 0 h0]
      exact (graphPolygonInclusion_derivative_injective (E := E) _).comp (e q 0 h0).injective
    · have hT := congrFun (graphPolygonTransportAmbient_eq_rotatedTube G φ labels x q) 0
      change (T) (graphPolygonRotationParameters q,0) ∈ sphereProductAmbientOpen D
      rw [hT]
      exact sphereProductInclusion_mem_ambientOpen D _
  obtain ⟨U,W,hU,hW,hKU,h0W,hProd⟩ := generalized_tube_lemma hK isCompact_singleton
    (isOpen_graphPolygonAmbientCoefficientGuard G φ labels x) hCenter
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds (h0W rfl))
  exact ⟨U,ρ,hU,hρ,hKU,fun _ hq ↦ hProd ⟨hq.1,hball hq.2⟩⟩

end JainFirst.NativeInterface.V2
