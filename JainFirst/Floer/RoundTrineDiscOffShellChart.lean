module

public import JainFirst.Floer.RoundTrineDiscBoundedNativeTube
public import JainFirst.Floer.RoundTrineDiscNativeVariation
import all JainFirst.Floer.RoundTrineDiscPhysicalFrame
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
public import JainFirst.Floer.RoundTrineDiscAmbientFramedSection
import all JainFirst.Floer.RoundTrineDiscFramedResidual
import all JainFirst.NativeInterface.V2.Tube
import all JainFirst.DiscLinearizationTrine

/-!
# The actual round off-shell native chart with its uniform moving frame

All properties refer to the same constructed nonlinear tube, actual
physical maps and original raw real jet completion. The native
Cartesian residual is smooth on the same true neighbourhood, computes
the physical CR section on its represented core, and has exactly its
original weak zero set and actual reference differential.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 5700000

local notation "V" => TrineComplexCoordinates
local notation "T" => RoundTrineAmbientModel
local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

private theorem roundTrineNativeTube_restrict (i : Fin 3)
    {U core W : Set (RoundTrineDiscAmbientGraph (q := q) i)} (hW : W ⊆ U)
    (map : RoundTrineDiscAmbientGraph (q := q) i → ℂ → TrineProduct)
    (h : TubularChartRealization (I := triangleModel) closedDisc μ (q : ℝ≥0∞)
      (surfaceJet compactDiscNorm closedDisc) (ContinuousLinearMap.id ℝ _)
      (RoundTrineDiscAmbientGraph (q := q) i).subtypeL (fun _ ↦ (0 : Fin 0 → ℝ)) U core map) :
    TubularChartRealization (I := triangleModel) closedDisc μ (q : ℝ≥0∞)
      (surfaceJet compactDiscNorm closedDisc) (ContinuousLinearMap.id ℝ _)
      (RoundTrineDiscAmbientGraph (q := q) i).subtypeL (fun _ ↦ (0 : Fin 0 → ℝ)) W (W ∩ core) map := by
  obtain ⟨v, t, r, hr, hR, hC, hS, hM, hJ⟩ := h
  refine ⟨v, t, r, hr, hR, (fun x hx ↦ hC x hx.2), hS.mono ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨b, hb, he⟩, hz, hs⟩ := hp
    exact ⟨⟨b, hW hb, he⟩, hz, hs⟩
  · exact fun b hb ↦ hM b (hW hb)
  · exact fun b hb ↦ hJ b (hW hb)

/-- Exact round nonlinear chart and analytic frame data before taking
the actual marked quotient. -/
structure RoundTrineDiscOffShellChart (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup) where
  e : RoundTrineDiscBoundaryChart hq i
  U : Set (RoundTrineDiscAmbientGraph (q := q) i)
  core : Set (RoundTrineDiscAmbientGraph (q := q) i)
  map : RoundTrineDiscAmbientGraph (q := q) i → ℂ → TrineProduct
  frame : ∀ x z, TangentSpace triangleModel (map x z) ≃L[ℝ] T
  e_zero_mem : 0 ∈ e.source
  e_zero : e 0 = triangleBoundaryDisc hq i
  e_smooth : ContDiffOn ℝ ∞ (fun ξ ↦ (e ξ).val) e.source
  e_derivative : HasFDerivAt (fun ξ ↦ (e ξ).val) (RoundTrineDiscWeakGraph hq i).subtypeL 0
  e_flat : ∀ x ∈ e.source, roundTrineDiscFlattenedGraph hq i (e x).val = x.val
  open_U : IsOpen U
  zero_core : 0 ∈ core
  core_subset : core ⊆ U
  core_dense : U ⊆ closure core
  region_mapsTo : MapsTo (roundTrineDiscAmbientWeakEquiv hq i) U e.source
  map_zero : map 0 = (fun z ↦ triangleProjectiveRotation g (riemannTrineToRound (rotatedTrineDisc i z)))
  tube : TubularChartRealization (I := triangleModel) closedDisc μ (q : ℝ≥0∞)
    (surfaceJet compactDiscNorm closedDisc) (ContinuousLinearMap.id ℝ _)
    (RoundTrineDiscAmbientGraph (q := q) i).subtypeL (fun _ ↦ (0 : Fin 0 → ℝ)) U core map
  core_smooth : ∀ x ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) triangleModel ∞ (map x) closedDisc
  map_readout : ∀ x ∈ U, ∀ z : K, map x z ∈ (trineRotatedAffineChart i g).source ∧
    trineRotatedAffineChart i g (map x z) =
      representativeL hq (e (roundTrineDiscAmbientWeakEquiv hq i x)).val z
  frame_tangent : ∀ b ∈ U, ∀ w : Circle, ∃ hb : map b w ∈ triangle, ∀ v,
    frame b w v ∈ roundTrineAmbientPlanes i w ↔
      v ∈ (mfderiv Iₜ triangleModel (Subtype.val : TrineLevel → TrineProduct) ⟨map b w, hb⟩).range
  frame_reference : ∀ z ∈ closedDisc, ∀ v,
    roundTrineAmbientLinear (frame 0 z v) =
      mfderiv triangleModel 𝓘(ℝ, V) (trineRotatedAffineChart i g) (map 0 z) v
  frame_variation : ∀ b ∈ U, ∀ (ξ : ℂ → T) (x : RoundTrineDiscAmbientGraph (q := q) i),
    ContDiffOn ℝ ∞ ξ closedDisc →
    (x.val : ℂ → T × T × T) =ᵐ[μ] surfaceJet compactDiscNorm closedDisc ξ →
    ∀ z ∈ closedDisc, HasMFDerivAt 𝓘(ℝ) triangleModel (fun t : ℝ ↦ map (b + t • x) z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((frame b z).symm (ξ z)))
  frame_bounds : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ∀ z ∈ closedDisc, ∀ v,
    ‖frame x z v‖ ≤ C * ‖tangentSpaceCastModel triangleModel (map x z) v‖ ∧
    ‖tangentSpaceCastModel triangleModel (map x z) v‖ ≤ C * ‖frame x z v‖
  residual_smooth : ContDiffOn ℝ ∞ (roundTrineDiscAmbientResidual hq i e) U
  residual_zero : roundTrineDiscAmbientResidual hq i e 0 = 0
  residual_physical : ∀ x ∈ core, roundTrineDiscAmbientResidual hq i e x =ᵐ[μ] fun z ↦
    frame x z (mfderivWithin 𝓘(ℝ, ℂ) triangleModel (map x) closedDisc z
      ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm I) -
      triangleProductStructure (map x z) (mfderivWithin 𝓘(ℝ, ℂ) triangleModel (map x) closedDisc z
        ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm 1)))
  residual_zero_iff : ∀ x ∈ U, roundTrineDiscAmbientResidual hq i e x = 0 ↔
    triangleDiscNonlinearDbar hq i e (roundTrineDiscAmbientWeakEquiv hq i x) = 0
  residual_derivative : HasFDerivAt (roundTrineDiscAmbientResidual hq i e) (roundTrineAmbientResidualL i) 0

/-- Assemble the exact nonlinear round chart, actual physical CR section,
and true bounded moving frame on a single open neighbourhood. -/
theorem exists_roundTrineDiscOffShellChart (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup) :
    Nonempty (RoundTrineDiscOffShellChart hq i g) := by
  obtain ⟨e, d, r, U, core, map, he₀, he, heC, heD, heFlat, hUe, hU,
    hcore₀, hcore, hDense, hm₀, hTube, hmC, hRead, hr, hd, hdC, hdT, hdRead⟩ :=
    exists_roundTrineDiscNativeTubularRealization hq i g
  let ψ := trineRotatedAffineChart i g
  let E := roundTrineDiscAmbientWeakEquiv hq i
  have hDRead (x : RoundTrineDiscAmbientGraph (q := q) i) (hx : x ∈ U) (z : K) :
      let s := roundTrineDiscAffineValueL hq i z x
      ((z : ℂ), s) ∈ d.target ∧ map x z = roundTrineNativeFibre i g d z s := by
    dsimp only
    rw [roundTrineDiscAffineValueL_apply]
    have h := hdRead x hx z
    exact ⟨hdT z z.property _ h.1, h.2⟩
  obtain ⟨frame, hF, hFD, hFT, hFV⟩ :=
    exists_roundTrineDiscFrameForNativeTube hq i g e d hU map hd hdC hDRead hRead
  obtain ⟨W, C, hW, hWU, hW₀, hWD, hC, hFB⟩ :=
    exists_roundTrineDiscBoundedNativeFrameDomain hq i g d hU hcore₀ hcore hDense
      map frame hd hdC hr hdT
      (fun x hx z ↦ by
        have h := (hDRead x hx z).2
        rwa [roundTrineDiscAffineValueL_apply] at h)
      (fun x hx z ↦ by
        have h := hFD x hx z
        rwa [roundTrineDiscAffineValueL_apply] at h)
  have heW : MapsTo E W e.source := by
    intro x hx
    change x ∈ E ⁻¹' e.source
    rw [← hUe]
    exact hWU hx
  have hZ (x : RoundTrineDiscAmbientGraph (q := q) i) (hx : x ∈ U) :
      roundTrineDiscAmbientResidual hq i e x = 0 ↔ triangleDiscNonlinearDbar hq i e (E x) = 0 := by
    apply roundTrineDiscAmbientResidual_eq_zero_iff_weak hq i e x
    intro z a b hab
    let M := mfderiv triangleModel 𝓘(ℝ, V) ψ (map x z)
    have hM : Surjective M := (ψ.isInvertible_mfderiv (by simp) (hRead x hx z).1).surjective
    obtain ⟨a', ha⟩ := hM a
    obtain ⟨b', hb⟩ := hM b
    rw [← ha, ← hb] at hab ⊢
    have H := (hF x hx z a').trans (hab.trans (hF x hx z b').symm)
    exact congrArg M ((frame x z).injective (roundTrineAmbientLinear.injective H))
  refine ⟨{
    e := e, U := W, core := W ∩ core, map := map, frame := frame,
    e_zero_mem := he₀, e_zero := he, e_smooth := heC, e_derivative := heD, e_flat := heFlat,
    open_U := hW, zero_core := hW₀, core_subset := inter_subset_left, core_dense := hWD,
    region_mapsTo := heW, map_zero := hm₀, tube := roundTrineNativeTube_restrict i hWU map hTube,
    core_smooth := fun x hx ↦ hmC x hx.2, map_readout := fun x hx ↦ hRead x (hWU hx),
    frame_tangent := fun x hx ↦ hFT x (hWU hx),
    frame_reference := ?_,
    frame_variation := fun x hx ↦ hFV x (hWU hx),
    frame_bounds := ⟨C, hC, hFB⟩,
    residual_smooth := (contDiffOn_roundTrineDiscAmbientResidual hq i e heC).mono heW,
    residual_zero := ?_,
    residual_physical := ?_,
    residual_zero_iff := fun x hx ↦ hZ x (hWU hx),
    residual_derivative := hasFDerivAt_roundTrineDiscAmbientResidual hq i e he₀ he heC heD
    }⟩
  · intro z hz a
    let z' : K := ⟨z, hz⟩
    have h := hF 0 (hcore hcore₀) z' a
    rw [E.map_zero, he] at h
    change roundTrineAmbientLinear (frame 0 z a) = fiberDerivative (roundTrineDiscFlattening i)
      (z, representativeL hq (triangleDiscSobolev i) z' - triangleDiscCoordinates i z)
      (mfderiv triangleModel 𝓘(ℝ, V) ψ (map 0 z) a) at h
    rw [representativeL_triangleDiscSobolev, sub_self] at h
    exact h.trans (congrArg (fun M : V →L[ℝ] V ↦ M _) (roundTrineFrameCoefficient_centre i z))
  · apply (hZ 0 (hcore hcore₀)).2
    rw [E.map_zero]
    change dbarL (e 0).val = 0
    rw [he]
    exact dbarL_triangleDiscSobolev i
  · intro x hx
    exact roundTrineDiscAmbientResidual_ae_eq_physical hq i g e x (map x) (frame x)
      (hmC x hx.2) (hRead x (hWU hx.1)) (hF x (hWU hx.1))

end JainFirst.NativeInterface.V2
