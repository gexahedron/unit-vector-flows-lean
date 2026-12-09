module

public import JainFirst.NativeInterface.V2.GraphPolygonResidualModel
public import JainFirst.NativeInterface.V2.GraphPolygonPhysicalMapJet
public import JainFirst.NativeInterface.V2.HarmonicBlockFeatureRange
public import JainFirst.NativeInterface.V2.HarmonicBlockResidualEnds
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.NativeInterface.V2.GraphPolygonAmbientCoefficientGuard
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonReferenceTube
import all JainFirst.NativeInterface.PolygonFeatureFirstJet
import all JainFirst.NativeInterface.V2.HarmonicBlockResidualFeatures

/-! Pointwise readback of the finite coefficients in the actual native polygon equation. -/

open Filter Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4 MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {V E O : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option JainFirst.Floer.V2.Label)

local notation "D" => Dart E
local notation "Pₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → Vec3)
local notation "Iᵣ" => 𝓘(ℝ,Raw)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "B" => (Fin (n-2) → ℝ)
local notation "Q" => (((B × ℂ) × (Z × (Z × Z))) × Fibre)

variable (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ) {u : ℂ → Dart E → UnitSphere}
  (A : GraphPolygonReferenceField d₀.val u)
  {form : SmoothTwoForm (sphereProductModel (Dart E)) (Dart E → UnitSphere)} {L : O → Set (Dart E → UnitSphere)}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2) (X : Fin (n+1) → O)

local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Mₐ" => harmonicNormalizedSource hn d₀
local notation "R" => harmonicAffineEndRadii d₀.val hn
local notation "Geom" => blockFloerGeometry (L := L) P J hJ degree
local notation "Tube" => A.tube G φ labels
local notation "T" => graphPolygonTransportAmbient G φ labels (u 0)

/-- Put the true source and tube background observations into the finite model. -/
def graphPolygonResidualInput (p : B) (w : ℂ) (v : Fibre) : Q :=
  (((p,(R).clippedSource 0 w),polygonFeatureFirstJet d₀.val (Sₐ) A.features w),v)

/-- The ambient reader and its framed complex structure are the actual
native inverse vertical frame and conjugated structure. -/
theorem graphPolygonResidualInput_frame_eq_native
    {p : B} (hp : p ∈ (Mₐ).transportParameters) {w : ℂ} (hw : w ∈ d₀.val.surface)
    (v : Fibre) (e : Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) (w,v)))
    (he : e.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun y ↦ (Tube) (w,y)) v) :
    let q := graphPolygonResidualInput hn d₀ δ A p w v
    let a := graphPolygonResidualTubeInput q
    let x := (Tube) (w,v)
    let Qp := (Geom).polygonData n X ((Mₐ).domain p)
    let dI := mfderiv Iₛ Iᵣ (sphereProductInclusion D) x
    let Read := graphPolygonAmbientRead G φ labels (u 0) a
    let Jp := (Qp.complexStructure ((Mₐ).discTransport p w)).toEndomorphism x
    let J' := harmonicBlockAmbientStructure D hn d₀ P X J hJ (q.1.1,(T) a)
    (∀ k : Fibre, Read (dI k) = e.symm k) ∧
    (∀ k : Fibre, J' (dI k) = dI (Jp k)) ∧
    Read.comp (J'.comp (fiberDerivative (T) a)) =
      e.symm.toContinuousLinearMap.comp (Jp.comp e.toContinuousLinearMap) := by
  dsimp only
  let τ := (Mₐ).discTransport p
  let Qp := (Geom).polygonData n X ((Mₐ).domain p)
  let x := (Tube) (w,v)
  let c := (R).clippedSource 0 w
  let q := graphPolygonResidualInput hn d₀ δ A p w v
  let a := graphPolygonResidualTubeInput q
  let dI : Fibre →L[ℝ] Raw := mfderiv Iₛ Iᵣ (sphereProductInclusion D) x
  let F : Fibre ≃L[ℝ] Fibre := e.symm
  let Read := graphPolygonAmbientRead G φ labels (u 0) a
  let Jp : Fibre →L[ℝ] Fibre := (Qp.complexStructure (τ w)).toEndomorphism x
  let J' := harmonicBlockAmbientStructure D hn d₀ P X J hJ ((p,c),(T) a)
  have hz : (T) a = sphereProductInclusion D x := congrFun (A.transportAmbient_eq_tube G φ labels w) v
  have hVert : fiberDerivative (T) a = dI.comp e.toContinuousLinearMap := by
    rw [he]
    exact graphPolygonAmbientVertical_eq_native G φ labels (u 0) (A.parameters w) v
  have hTubeGuard : a ∈ graphPolygonAmbientCoefficientGuard G φ labels (u 0) := by
    refine ⟨?_,?_⟩
    · rw [hVert]
      exact (graphPolygonInclusion_derivative_injective (E := E) x).comp e.injective
    · rw [hz]
      exact sphereProductInclusion_mem_ambientOpen D x
  have hVertAt (k : Fibre) : fiberDerivative (T) a k = dI (e k) :=
    DFunLike.congr_fun hVert k
  have hRead (k : Fibre) : Read (dI k) = F k := by
    calc
      Read (dI k) = Read (fiberDerivative (T) a (F k)) := by
        rw [hVertAt (F k)]
        exact congrArg (fun j : Fibre ↦ Read (dI j)) (e.apply_symm_apply k).symm
      _ = F k := graphPolygonAmbientRead_apply G φ labels (u 0) hTubeGuard (F k)
  have hAJ (k : Fibre) : J' (dI k) = dI (Jp k) := by
    unfold J'
    rw [hz]
    calc
      harmonicBlockAmbientStructure D hn d₀ P X J hJ ((p,c),sphereProductInclusion D x) (dI k) =
          dI ((harmonicBlockTransportedStructure hn d₀ P J hJ X (p,c)).toEndomorphism x k) :=
        harmonicBlockAmbientStructure_apply_inclusion D hn d₀ P X J hJ (p,c) x k
      _ = dI (Jp k) := by
        rw [harmonicBlockTransportedStructure_clipped_eq hn d₀ P J hJ degree X hp le_rfl hw,
          harmonicBlockTransportedStructure_eq_native hn d₀ P J hJ degree X hp hw]
        rfl
  have hJLinear : Read.comp (J'.comp (fiberDerivative (T) a)) =
      F.toContinuousLinearMap.comp (Jp.comp e.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro v
    change Read (J' (fiberDerivative (T) a v)) = F (Jp (e v))
    rw [hVertAt,hAJ,hRead]
  exact ⟨hRead,hAJ,hJLinear⟩

/-- The coefficient equation is the same native tangent equation in the actual tube frame. -/
theorem graphPolygonResidualInput_eq_native
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    {p : B} (hp : p ∈ (Mₐ).transportParameters) {ξ : ℂ → Fibre}
    (hξ : ContDiffOn ℝ ∞ ξ d₀.val.surface) {w : ℂ} (hw : w ∈ openDisc)
    (e : Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) (w,ξ w)))
    (he : e.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun v ↦ (Tube) (w,v)) (ξ w)) :
    let q := graphPolygonResidualInput hn d₀ δ A p w (ξ w)
    let Qp := (Geom).polygonData n X ((Mₐ).domain p)
    let U := graphPolygonTransportedTubeMap G φ labels hn d₀ A p ξ
    e.symm (cylindricalPolygonResidual (Sₐ) d₀.val Qp ((Mₐ).discTransport p) U w : Fibre) =
      graphPolygonResidualPrincipal G φ labels (u 0) hn d₀ δ P X J hJ q
        (ξ w,fderivWithin ℝ ξ d₀.val.surface w ((Sₐ).first w),
          fderivWithin ℝ ξ d₀.val.surface w ((Sₐ).second w)) +
        graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ q := by
  dsimp only
  let τ := (Mₐ).discTransport p
  let σ := (Mₐ).discTransportInverse p
  let Qp := (Geom).polygonData n X ((Mₐ).domain p)
  let U := graphPolygonTransportedTubeMap G φ labels hn d₀ A p ξ
  let x := (Tube) (w,ξ w)
  let c := (R).clippedSource 0 w
  let q := graphPolygonResidualInput hn d₀ δ A p w (ξ w)
  let a := graphPolygonResidualTubeInput q
  let dI : Fibre →L[ℝ] Raw := mfderiv Iₛ Iᵣ (sphereProductInclusion D) x
  let F : Fibre ≃L[ℝ] Fibre := e.symm
  let Read := graphPolygonAmbientRead G φ labels (u 0) a
  let Jp : Fibre →L[ℝ] Fibre := (Qp.complexStructure (τ w)).toEndomorphism x
  let b := polygonPartnerCoordinates (Sₐ) d₀.val ((Mₐ).domain p) τ σ w
  let k (v : ℂ) : Fibre := form.hamiltonianVectorField (fun x' ↦ Qp.hamiltonianForm (τ w) x' v) x
  let vₛ := polygonSourceDirection (Sₐ) d₀.val τ w
  let U₀ : ℂ →L[ℝ] Fibre := mfderiv 𝓘(ℝ,ℂ) Iₛ (fun z ↦ (Tube) (z, ξ w)) w
  let J' := harmonicBlockAmbientStructure D hn d₀ P X J hJ ((p,c),(T) a)
  let H := graphPolygonAmbientHorizontal G φ labels (u 0) a
  have hwS := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw
  have hmem : d₀.val.surface ∈ 𝓝 w := mem_of_superset (isOpen_ball.mem_nhds hw)
    (DiscBoundaryExpansion.openDisc_subset_surface d₀.val)
  have hx : U (τ w) = x := graphPolygonTransportedTubeMap_source_eq G φ labels hn d₀ A hp ξ hwS
  have hz : (T) a = sphereProductInclusion D x := congrFun (A.transportAmbient_eq_tube G φ labels w) (ξ w)
  obtain ⟨hRead,hAJ,hJLinear⟩ :=
    graphPolygonResidualInput_frame_eq_native G φ labels hn d₀ δ A P J hJ degree X hp hwS (ξ w) e he
  change (∀ k : Fibre, Read (dI k) = F k) at hRead
  change (∀ k : Fibre, J' (dI k) = dI (Jp k)) at hAJ
  change Read.comp (J'.comp (fiberDerivative (T) a)) =
    F.toContinuousLinearMap.comp (Jp.comp e.toContinuousLinearMap) at hJLinear
  have hb : harmonicTransportedPartner hn d₀ δ (p,c) = b :=
    (harmonicTransportedPartner_clipped_eq hn d₀ δ hp le_rfl hwS).trans
      (harmonicTransportedPartner_eq_physical hn d₀ δ hp hwS)
  have hAH (t : Bool) : harmonicBlockAmbientHamiltonian D hn d₀ δ P X t ((p,c),(T) a) =
      dI (k (if t then Complex.I * vₛ else vₛ)) := by
    rw [hz,harmonicBlockAmbientHamiltonian_at_inclusion]
    have hK : harmonicDirectionalHamiltonian hn d₀ δ P X t (p,c) =
        (fun y ↦ Qp.hamiltonianForm (τ w) y (if t then Complex.I * vₛ else vₛ)) := by
      funext y
      rw [harmonicDirectionalHamiltonian_clipped_eq hn d₀ δ P J hJ degree X hp le_rfl hwS,
        harmonicDirectionalHamiltonian_eq_native hn d₀ δ P J hJ degree X hp hwS]
      unfold harmonicPhysicalDirection
      rw [harmonicTransportedFrame_first hn d₀ δ p hwS]
    rw [hK]
    rfl
  have hH₁ : H q.1.2.2.1 = dI (U₀ ((Sₐ).first w)) :=
    graphPolygonAmbientHorizontal_eq_native G φ labels d₀ A hu hw (ξ w) ((Sₐ).first w)
  have hH₂ : H q.1.2.2.2 = dI (U₀ ((Sₐ).second w)) :=
    graphPolygonAmbientHorizontal_eq_native G φ labels d₀ A hu hw (ξ w) ((Sₐ).second w)
  have hPrincipal : graphPolygonResidualPrincipal G φ labels (u 0) hn d₀ δ P X J hJ q =
      polygonTubePrincipal b (F.toContinuousLinearMap.comp (Jp.comp e.toContinuousLinearMap)) := by
    change polygonTubePrincipal (harmonicTransportedPartner hn d₀ δ (p,c))
      (Read.comp (J'.comp (fiberDerivative (T) a))) = _
    rw [hb,hJLinear]
  have hFrozen : graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ q =
      F ((b.1 • U₀ ((Sₐ).first w) + b.2 • U₀ ((Sₐ).second w) - k (Complex.I*vₛ)) -
        Jp (U₀ ((Sₐ).first w) - k vₛ)) := by
    let b' := harmonicTransportedPartner hn d₀ δ (p,c)
    change Read ((b'.1 • H q.1.2.2.1 + b'.2 • H q.1.2.2.2 -
      harmonicBlockAmbientHamiltonian D hn d₀ δ P X true ((p,c),(T) a)) - J' (H q.1.2.2.1 -
      harmonicBlockAmbientHamiltonian D hn d₀ δ P X false ((p,c),(T) a))) = _
    have hb' : b' = b := hb
    rw [hb',hH₁,hH₂,hAH true,hAH false]
    simp only [ite_true,Bool.false_eq_true,ite_false]
    rw [← dI.map_smul,← dI.map_smul,← dI.map_add,← dI.map_sub,← dI.map_sub,hAJ,← dI.map_sub,hRead]
  obtain ⟨hBij,hInv,hInv',_,hτ,hσ⟩ := harmonicNormalizedSource_transport_realized hn d₀ hp
  have hInvMaps := hInv.mapsTo hBij.2.2
  have hU := graphPolygonTransportedTubeMap_contMDiffOn G φ labels hn d₀ A hu hp hξ
  have hwo := harmonicSourceTransport_mapsTo_openDisc hn d₀ p hw
  have hUat := (hU.contMDiffAt (mem_of_superset (isOpen_ball.mem_nhds hwo)
    (DiscBoundaryExpansion.openDisc_subset_surface ((Mₐ).domain p)))).mdifferentiableAt (by simp)
  have hTubeMem : d₀.val.surface ×ˢ (univ : Set Fibre) ∈ 𝓝 (w,ξ w) :=
    prod_mem_nhds hmem univ_mem
  have hTubeAt := ((A.contMDiffOn_tube G φ labels hu).contMDiffAt hTubeMem).mdifferentiableAt (by simp)
  have hGraph : U ∘ τ =ᶠ[𝓝 w] fun z ↦ (Tube) (z,ξ z) := by
    filter_upwards [hmem] with z hz'
    exact graphPolygonTransportedTubeMap_source_eq G φ labels hn d₀ A hp ξ hz'
  have hMain := frame_cylindricalPolygonResidual_eq_tube
    (harmonicPolygonSobolevData_valid d₀.val hn δ) Qp U hτ hσ hBij.1 hInvMaps hInv hInv'
    hw hUat (Tube) ξ ((hξ.contDiffAt hmem).differentiableAt (by simp)) hTubeAt hGraph F
    (fun v ↦ DFunLike.congr_fun he v)
  dsimp only at hMain
  rw [hx] at hMain
  change F (cylindricalPolygonResidual (Sₐ) d₀.val Qp τ U w : Fibre) =
    graphPolygonResidualPrincipal G φ labels (u 0) hn d₀ δ P X J hJ q
      (ξ w,fderivWithin ℝ ξ d₀.val.surface w ((Sₐ).first w), fderivWithin ℝ ξ d₀.val.surface w ((Sₐ).second w)) +
      graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ q
  rw [hPrincipal,hFrozen]
  exact hMain

end JainFirst.NativeInterface.V2
