module

public import JainFirst.NativeInterface.V2.GraphPolygonAmbientCoefficientGuard
import all JainFirst.NativeInterface.V2.GraphPolygonAmbientCoefficientGuard
public import JainFirst.NativeInterface.V2.HarmonicSourceInterior
public import JainFirst.NativeInterface.PolygonFeatureFirstJet
public import JainFirst.DiscBoundaryExpansionEmbedding
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! The finite jet is the actual derivative of the transported physical polygon tube. -/

open Filter Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option JainFirst.Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) {u : ℂ → Dart E → UnitSphere}
  (A : GraphPolygonReferenceField d₀.val u)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → Vec3)
local notation "Iᵣ" => 𝓘(ℝ,Raw)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "S" => harmonicNormalizedSource hn d₀
local notation "B" => (Fin (n-2) → ℝ)
local notation "T" => graphPolygonTransportAmbient G φ labels (u 0)

variable (hu : ContMDiffOn 𝓘(ℝ,ℂ) (sphereProductModel (Dart E)) ∞ u d₀.val.surface)

/-- Pull the actual displacement tube to the moving disc using its genuine source inverse. -/
def graphPolygonTransportedTubeMap (p : B) (ξ : ℂ → Fibre) (z : ℂ) : D → UnitSphere :=
  let w := (S).discTransportInverse p z
  A.tube G φ labels (w,ξ w)

include hu in
theorem graphPolygonTransportedTubeMap_contMDiffOn {p : B} (hp : p ∈ (S).transportParameters)
    {ξ : ℂ → Fibre} (hξ : ContDiffOn ℝ ∞ ξ d₀.val.surface) :
    ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ (graphPolygonTransportedTubeMap G φ labels hn d₀ A p ξ)
      ((S).domain p).surface := by
  have hInv := harmonicNormalizedSource_inverse_contDiffOn hn d₀ hp
  obtain ⟨hBij,hLeft,hRight,_,_,_⟩ := harmonicNormalizedSource_transport_realized hn d₀ hp
  have hMaps : MapsTo ((S).discTransportInverse p) ((S).domain p).surface d₀.val.surface :=
    hLeft.mapsTo hBij.2.2
  have hIn : ContDiffOn ℝ ∞ (fun w ↦ ((S).discTransportInverse p w, ξ ((S).discTransportInverse p w)))
      ((S).domain p).surface := hInv.prodMk (hξ.comp hInv hMaps)
  exact (A.contMDiffOn_tube G φ labels hu).comp hIn.contMDiffOn (fun _ hw ↦ ⟨hMaps hw,mem_univ _⟩)

theorem graphPolygonTransportedTubeMap_source_eq {p : B} (hp : p ∈ (S).transportParameters)
    (ξ : ℂ → Fibre) {w : ℂ} (hw : w ∈ d₀.val.surface) :
    graphPolygonTransportedTubeMap G φ labels hn d₀ A p ξ ((S).discTransport p w) = A.tube G φ labels (w,ξ w) := by
  unfold graphPolygonTransportedTubeMap
  rw [(harmonicNormalizedSource_transport_realized hn d₀ hp).2.1 hw]

include hu in
/-- The horizontal ambient derivative is the true frozen native source derivative. -/
theorem graphPolygonAmbientHorizontal_eq_native {w : ℂ} (hw : w ∈ openDisc) (v : Fibre) (z : ℂ) :
    graphPolygonAmbientHorizontal G φ labels (u 0) (A.features w,v)
        (fderivWithin ℝ A.features d₀.val.surface w z) =
      mfderiv Iₛ Iᵣ (sphereProductInclusion D) (A.tube G φ labels (w,v))
        (mfderiv 𝓘(ℝ,ℂ) Iₛ (fun q ↦ A.tube G φ labels (q,v)) w z) := by
  have hmem : d₀.val.surface ∈ 𝓝 w := mem_of_superset (isOpen_ball.mem_nhds hw)
    (DiscBoundaryExpansion.openDisc_subset_surface d₀.val)
  have hF := (A.contDiffOn_features.contDiffAt hmem).differentiableAt (by simp)
  let arg (q : ℂ) : Z × Fibre := (A.features q,v)
  have hArg : HasFDerivAt arg ((ContinuousLinearMap.inl ℝ Z Fibre).comp (fderiv ℝ A.features w)) w := by
    have h := hF.hasFDerivAt.prodMk (hasFDerivAt_const (x := w) (c := v))
    convert h using 1
    apply ContinuousLinearMap.ext
    intro z
    rfl
  have hD : HasFDerivAt ((T) ∘ arg)
      ((graphPolygonAmbientHorizontal G φ labels (u 0) (A.features w,v)).comp (fderiv ℝ A.features w)) w := by
    have hd :=
      ((contDiff_graphPolygonTransportAmbient G φ labels (u 0)).differentiable (by simp) (arg w)).hasFDerivAt.comp w hArg
    simpa only [graphPolygonAmbientHorizontal, ContinuousLinearMap.comp_assoc, arg] using hd
  let tube (q : ℂ) := A.tube G φ labels (q,v)
  have hTubeOn : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ tube d₀.val.surface :=
    (A.contMDiffOn_tube G φ labels hu).comp
      ((contDiff_id.prodMk (contDiff_const (c := v))).contDiffOn.contMDiffOn)
      (fun _ hz ↦ ⟨hz,mem_univ _⟩)
  have hTube := (hTubeOn.contMDiffAt hmem).mdifferentiableAt (by simp)
  have hIn := (sphereProductInclusion_contMDiff D).mdifferentiableAt (x := tube w) (by simp)
  have hEq : (T) ∘ arg = sphereProductInclusion D ∘ tube := by
    funext q
    exact congrFun (A.transportAmbient_eq_tube G φ labels q) v
  have hChain := mfderiv_comp w hIn hTube
  rw [fderivWithin_of_mem_nhds hmem]
  calc
    _ = fderiv ℝ ((T) ∘ arg) w z := DFunLike.congr_fun hD.fderiv.symm z
    _ = fderiv ℝ (sphereProductInclusion D ∘ tube) w z := congrArg (fun f ↦ fderiv ℝ f w z) hEq
    _ = mvfderiv 𝓘(ℝ,ℂ) (sphereProductInclusion D ∘ tube) w z := (mvfderiv_eq_fderiv_apply _ _ _).symm
    _ = mfderiv 𝓘(ℝ,ℂ) Iᵣ (sphereProductInclusion D ∘ tube) w z := mvfderiv_apply_eq_mfderiv_apply _ _ _
    _ = _ := DFunLike.congr_fun hChain z

end JainFirst.NativeInterface.V2
