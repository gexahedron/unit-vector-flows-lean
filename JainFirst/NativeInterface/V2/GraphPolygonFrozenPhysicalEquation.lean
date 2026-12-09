module

public import JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
public import JainFirst.NativeInterface.V2.GraphPolygonPhysicalMapJet
public import JainFirst.NativeInterface.V2.HarmonicBlockFeatureRange
public import JainFirst.NativeInterface.V2.HarmonicBlockResidualEnds
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.NativeInterface.V2.GraphPolygonAmbientCoefficientGuard
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonReferenceTube
import all JainFirst.NativeInterface.PolygonFeatureFirstJet
import all JainFirst.NativeInterface.V2.HarmonicBlockResidualFeatures
import all JainFirst.NativeInterface.PolygonPullbackResidual

/-! The actual frozen graph coefficient is the native equation of a constant displacement. -/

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

/-- Freeze the displacement in the physical tube before taking the source derivative. -/
theorem graphPolygonResidualInput_constant_eq_native
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    {p : B} (hp : p ∈ (Mₐ).transportParameters) {w : ℂ} (hw : w ∈ openDisc)
    (v : Fibre) (e : Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) (w,v)))
    (he : e.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun y ↦ (Tube) (w,y)) v) :
    let q := graphPolygonResidualInput hn d₀ δ A p w v
    let Qp := (Geom).polygonData n X ((Mₐ).domain p)
    let U := graphPolygonTransportedTubeMap G φ labels hn d₀ A p (fun _ ↦ v)
    e.symm (cylindricalPolygonResidual (Sₐ) d₀.val Qp ((Mₐ).discTransport p) U w : Fibre) =
      graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ q := by
  dsimp only
  let τ := (Mₐ).discTransport p
  let σ := (Mₐ).discTransportInverse p
  let Qp := (Geom).polygonData n X ((Mₐ).domain p)
  let U := graphPolygonTransportedTubeMap G φ labels hn d₀ A p (fun _ ↦ v)
  let x := (Tube) (w,v)
  let c := (R).clippedSource 0 w
  let q := graphPolygonResidualInput hn d₀ δ A p w v
  let a := graphPolygonResidualTubeInput q
  let dI : Fibre →L[ℝ] Raw := mfderiv Iₛ Iᵣ (sphereProductInclusion D) x
  let F : Fibre ≃L[ℝ] Fibre := e.symm
  let Read := graphPolygonAmbientRead G φ labels (u 0) a
  let Jp : Fibre →L[ℝ] Fibre := (Qp.complexStructure (τ w)).toEndomorphism x
  let b := polygonPartnerCoordinates (Sₐ) d₀.val ((Mₐ).domain p) τ σ w
  let k (v : ℂ) : Fibre := form.hamiltonianVectorField (fun x' ↦ Qp.hamiltonianForm (τ w) x' v) x
  let vₛ := polygonSourceDirection (Sₐ) d₀.val τ w
  let U₀ : ℂ →L[ℝ] Fibre := mfderiv 𝓘(ℝ,ℂ) Iₛ (fun z ↦ (Tube) (z,v)) w
  let J' := harmonicBlockAmbientStructure D hn d₀ P X J hJ ((p,c),(T) a)
  let H := graphPolygonAmbientHorizontal G φ labels (u 0) a
  have hwS := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw
  have hmem : d₀.val.surface ∈ 𝓝 w := mem_of_superset (isOpen_ball.mem_nhds hw)
    (DiscBoundaryExpansion.openDisc_subset_surface d₀.val)
  have hx : U (τ w) = x := graphPolygonTransportedTubeMap_source_eq G φ labels hn d₀ A hp (fun _ ↦ v) hwS
  have hz : (T) a = sphereProductInclusion D x := congrFun (A.transportAmbient_eq_tube G φ labels w) v
  obtain ⟨hRead,hAJ,_⟩ :=
    graphPolygonResidualInput_frame_eq_native G φ labels hn d₀ δ A P J hJ degree X hp hwS v e he
  change (∀ k : Fibre, Read (dI k) = F k) at hRead
  change (∀ k : Fibre, J' (dI k) = dI (Jp k)) at hAJ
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
    graphPolygonAmbientHorizontal_eq_native G φ labels d₀ A hu hw v ((Sₐ).first w)
  have hH₂ : H q.1.2.2.2 = dI (U₀ ((Sₐ).second w)) :=
    graphPolygonAmbientHorizontal_eq_native G φ labels d₀ A hu hw v ((Sₐ).second w)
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
  have hU := graphPolygonTransportedTubeMap_contMDiffOn G φ labels hn d₀ A hu hp
    (ξ := fun _ ↦ v) contDiffOn_const
  have hwo := harmonicSourceTransport_mapsTo_openDisc hn d₀ p hw
  have hUat := (hU.contMDiffAt (mem_of_superset (isOpen_ball.mem_nhds hwo)
    (DiscBoundaryExpansion.openDisc_subset_surface ((Mₐ).domain p)))).mdifferentiableAt (by simp)
  have hGraph : U ∘ τ =ᶠ[𝓝 w] fun z ↦ (Tube) (z,v) := by
    filter_upwards [hmem] with z hz'
    exact graphPolygonTransportedTubeMap_source_eq G φ labels hn d₀ A hp (fun _ ↦ v) hz'
  have hd (a : ℂ) : (polygonReferenceDerivative (I := Iₛ) τ U w a : Fibre) = U₀ a :=
    DFunLike.congr_fun (hGraph.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := Iₛ)) a
  have hPhys := cylindricalPolygonResidual_eq_referenceDerivative
    (harmonicPolygonSobolevData_valid d₀.val hn δ) Qp U hτ hσ hBij.1 hInvMaps hInv hInv' hw hUat
  dsimp only at hPhys
  rw [hx] at hPhys
  let d₁ : Fibre := polygonReferenceDerivative (I := Iₛ) τ U w ((Sₐ).first w)
  let d₂ : Fibre := polygonReferenceDerivative (I := Iₛ) τ U w ((Sₐ).second w)
  have hPhys' : (cylindricalPolygonResidual (Sₐ) d₀.val Qp τ U w : Fibre) =
      (b.1 • d₁ + b.2 • d₂ - k (Complex.I*vₛ)) - Jp (d₁ - k vₛ) := hPhys
  have hd₁ : d₁ = U₀ ((Sₐ).first w) := hd _
  have hd₂ : d₂ = U₀ ((Sₐ).second w) := hd _
  rw [hd₁,hd₂] at hPhys'
  change F (cylindricalPolygonResidual (Sₐ) d₀.val Qp τ U w : Fibre) =
    graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ q
  exact (congrArg (fun a : Fibre ↦ F a) hPhys').trans hFrozen.symm

end JainFirst.NativeInterface.V2
