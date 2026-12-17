module

public import JainFirst.Pairwise.TrineHeightGluingOffset
public import JainFirst.Pairwise.TrineHeightGluingNonlinearTube
public import JainFirst.Pairwise.TrineSpatialGluingPatchActual
import all JainFirst.Floer.V4.PairExistence.SpatialSpliceThreeFrames

/-!
# Uniform small offsets for every actual nonlinear splice tube

The coordinate chart and all finite nonlinear data are fixed. Every
actual tube carrying those same data has an offset with the same
exponential bound. The estimate is independent of the later choice of
right inverse or of a tube witness at a given neck length.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "P" => TrineProduct
local notation "hω" => isSymplectic_trineProductForm
local notation "Point" => (ℝ × ℝ)
local notation "Features" => TrineSpatialFeatures
local notation "PairFeatures" => (Features × Features × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D middle output} {v : Strip D input middle}
  {T : StripProductTransport (trineSpatialIndexedMap u.map)}
  {S : StripProductTransport (trineSpatialIndexedMap v.map)}
  {δ : ℝ} (L : TrineSpatialGluingComponent u T δ) (R : TrineSpatialGluingComponent v S δ)
  (ψ : Chart) (B : Bool → Submodule ℝ Fibre) (eL eR : Fibre ≃L[ℝ] Fibre)
  (N : TrineGluingMiddleCoefficientData u v T S ψ eL eR)
  (A : TrineGluingWholeCoefficientData L R ψ eL eR N)

local notation "Φ" => compactChordSplice (trineGluingChordReadout u.map D ψ)
  (trineGluingChordReadout v.map D ψ) eL eR
local notation "J" => triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph
local notation "F" => trineSpatialGluingWholeResidual u.map v.map D ψ eL eR
local notation "b" => trineSpatialGluingWholeBackground u v T S L.background R.background
local notation "Jac" => chordSplicedFibreJacobian D (hω).isNondegenerate ψ L.tube R.tube eL eR
local notation "η" => chordFlowChartPreglueCoordinate D hω u v ψ
local notation "Packet" => TrineGluingNonlinearTubeData L R ψ B eL eR N A

/-- Every retained nonlinear tube has the exact restored whole offset;
its norm is controlled by the original chart error and actual frame. -/
theorem TrineGluingNonlinearTubeData.exists_restoredOffset
    {r rChart ℓ : ℝ} {W : Set PairFeatures}
    (C : Packet r W rChart ℓ) (hLong : 4 ≤ ℓ) (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ Φ (W ×ˢ ball 0 r))
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ z ∈ chordPreglueWindow, ‖(Jac ℓ z).inverse‖ ≤ M)
    (e : StripLp (E := Fibre) 4)
    (he : (e : Point → Fibre) =ᵐ[μ] weightedChartPreglueResidual J (η ℓ) δ) :
    ∃ e' : StripLp (E := Fibre) 4,
      (e' : Point → Fibre) =ᵐ[μ] (fun z ↦ Real.exp (δ*|z.1|) • F (b ℓ z,0)) ∧
      ‖e'‖ ≤ M*‖e‖ := by
  have hr : 0 < r := C.radius_eq ▸ C.tube.radius_pos
  have hΦC : ContDiffOn ℝ ∞ Φ (W ×ˢ ball 0 C.tube.radius) := by rwa [C.radius_eq]
  have hCont : ContinuousOn (fun z ↦ F (b ℓ z,0)) Floer.openStrip :=
    C.residual_smooth.continuousOn.comp
      (C.background_smooth.continuousOn.prodMk continuousOn_const)
      (fun z _ ↦ ⟨C.background_mem (subset_closure ⟨z,rfl⟩),mem_ball_self C.tube.radius_pos⟩)
  apply exists_trineSpatialGluingWholeOffset u v T S L R ψ eL eR ℓ C.tube C.map_zero W hW hΦC
    ?_ ?_ (fun z hz ↦ (C.coefficients_exact z hz 0 (mem_ball_self C.tube.radius_pos)).2)
    hCont hM hBound e he
  · intro z hz hs
    have hBand : |z.1| ≤ ℓ/2 := hs.le.trans (by linarith only [hLong])
    have h0 := C.middle z (Ioo_subset_Icc_self hz) hBand 0 (mem_ball_self hr)
    refine ⟨h0.1,fun x hx ↦ ?_⟩
    rw [C.radius_eq] at hx
    exact (C.middle z (Ioo_subset_Icc_self hz) hBand x hx).2.1
  · intro z hz
    exact (C.frame_literal z (Ioo_subset_Icc_self hz.2)
      ((abs_le.mpr hz.1).trans (by linarith only [hLong]))).1

end JainFirst.Pairwise.TrineAmbient
