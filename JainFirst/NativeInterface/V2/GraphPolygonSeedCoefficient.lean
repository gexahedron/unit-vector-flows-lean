module

public import JainFirst.NativeInterface.V2.GraphPolygonHamiltonianParameterCoefficient
public import JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
public import JainFirst.NativeInterface.V2.HarmonicBlockSeedAmbientSmooth
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.NativeInterface.V2.GraphPolygonHamiltonianParameterCoefficient

/-! The genuine affine seed coefficient on the same finite features as the
completed graph polygon section. -/

public noncomputable section

open Function Manifold Matrix Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 3200000

variable {V E O Y : Type} [Fintype E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (labels : Fin (n+1) → Option Floer.V2.Label)

variable (x₀ : Dart E → UnitSphere) (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  (pair : O → O → StripData (sphereProductForm (Dart E)))
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : (sphereProductForm (Dart E)).Compatible J) (X : Fin (n + 1) → O) (κ : ℕ → ℂ → (Dart E → UnitSphere) → Y →L[ℝ] (ℂ →L[ℝ] ℝ))

variable {u : ℂ → Dart E → UnitSphere} (T : GraphPolygonReferenceField d₀.val u)
  {L : O → Set (Dart E → UnitSphere)}
  (degree : ∀ a b, HamiltonianChord (pair a b) (L a) (L b) → ZMod 2)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "P" => (D → UnitSphere)
local notation "Raw" => (D → Vec3)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "B" => (Fin (n-2) → ℝ)
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "Base" => ((B × ℂ) × (Z × (Z × Z)))
local notation "Q" => (Base × Fibre)
local notation "Seed" => (ℕ → ℂ → P → Y →L[ℝ] (ℂ →L[ℝ] ℝ))

@[expose] def graphPolygonSeedParameterCoefficient
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option Floer.V2.Label)
    (x₀ : P) (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
    (pair : O → O → StripData (sphereProductForm (Dart E)))
    (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hJ : (sphereProductForm (Dart E)).Compatible J) (X : Fin (n + 1) → O)
    (κ : Seed) (q : Q) : Y →L[ℝ] (ℝ →L[ℝ] Fibre) :=
  graphPolygonHamiltonianParameterCoefficient G φ labels hn d₀ pair X J hJ x₀
    (harmonicBlockSeedAmbientSlot hn d₀ δ κ false) (harmonicBlockSeedAmbientSlot hn d₀ δ κ true)
    (q.1.1,graphPolygonResidualTubeInput q)

local notation "Ω" => graphPolygonResidualCoefficientGuard G φ labels x₀ hn d₀ δ
local notation "Coeff" => graphPolygonSeedParameterCoefficient G φ labels x₀ hn d₀ δ pair J hJ X κ

theorem contDiffOn_graphPolygonSeedParameterCoefficient {U : Set B} (hU : IsOpen U)
    (hH : ∀ t, ContDiffOn ℝ ∞ (harmonicBlockSeedAmbientSlot hn d₀ δ κ t)
      ((U ×ˢ (univ : Set ℂ)) ×ˢ (sphereProductAmbientOpen D : Set Raw))) :
    ContDiffOn ℝ ∞ (Coeff) ((Ω) ∩ {q | q.1.1.1 ∈ U}) := by
  let W := (Ω) ∩ {q | q.1.1.1 ∈ U}
  let H := (U ×ˢ (univ : Set ℂ)) ×ˢ (sphereProductAmbientOpen D : Set Raw)
  let f (q : Q) := (q.1.1,graphPolygonResidualTubeInput q)
  let S := (graphPolygonHamiltonianTargetValue G φ labels x₀) ⁻¹' H ∩
    Set.prod (harmonicBlockCoefficientGuard hn d₀ δ) (graphPolygonAmbientCoefficientGuard G φ labels x₀)
  have hO : IsOpen H := (hU.prod isOpen_univ).prod (sphereProductAmbientOpen D).isOpen
  have hf : ContDiff ℝ ∞ f := (contDiff_fst.comp contDiff_fst).prodMk
    (contDiff_graphPolygonResidualTubeInput (E := E) (n := n))
  have hMaps : MapsTo f W S := fun _ hq ↦ ⟨⟨⟨hq.2,mem_univ _⟩,hq.1.2.2⟩,hq.1.1,hq.1.2⟩
  exact (contDiffOn_graphPolygonHamiltonianParameterCoefficient G φ labels hn d₀ δ pair X J hJ x₀
    (harmonicBlockSeedAmbientSlot hn d₀ δ κ false) (harmonicBlockSeedAmbientSlot hn d₀ δ κ true)
    hO (hH false) (hH true) (fun _ h ↦ h.2) (W := S) (fun _ h ↦ h.1)
    (fun _ h ↦ h.2.1) (fun _ h ↦ h.2.2)).comp hf.contDiffOn hMaps

local notation "A" => harmonicNormalizedSource hn d₀
local notation "R" => harmonicAffineEndRadii d₀.val hn
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "H" t:max => harmonicBlockSeedAmbientSlot hn d₀ δ κ t
local notation "Tube" => T.tube G φ labels
local notation "Geom" => blockFloerGeometry (L := L) pair J hJ degree

include degree in
/-- The same affine coefficient is the exact intrinsic Hamiltonian action
of the original seed in both physical source slots. -/
theorem graphPolygonSeedParameterCoefficient_eq_native
    {U : Set B} (hU : IsOpen U) {K : Set ℂ} (hK : K ⊆ openDisc)
    (hOff : ∀ p ∈ U, ∀ z ∈ d₀.val.surface, z ∉ K → ∀ x : P, ∀ v : ℂ,
      blockSeedFamilyParameterCLM κ ((A).domain p) ((A).discTransport p z) x v = 0)
    (hHC : ∀ t, ContDiffOn ℝ ∞ (H t)
      ((U ×ˢ (univ : Set ℂ)) ×ˢ (sphereProductAmbientOpen D : Set Raw)))
    {p : B} (hp : p ∈ U) (hpT : p ∈ (A).transportParameters) {w : ℂ} (hw : w ∈ d₀.val.surface)
    (v : Fibre) (hTube : (T.features w,v) ∈ graphPolygonAmbientCoefficientGuard G φ labels (u 0))
    (e : Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) (w,v)))
    (he : e.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun a ↦ (Tube) (w,a)) v)
    (param : Y) (s : ℝ) :
    let q := graphPolygonResidualInput hn d₀ δ T p w v
    let d := (A).domain p
    let z := (A).discTransport p w
    let x := (Tube) (w,v)
    let a := polygonSourceDirection (Sₐ) d₀.val ((A).discTransport p) w
    let J₀ := (((Geom).polygonData n X d).complexStructure z).toEndomorphism x
    let H₀ (b : ℂ) (y : P) := blockSeedFamilyParameterCLM κ d z y b param
    graphPolygonSeedParameterCoefficient G φ labels (u 0) hn d₀ δ pair J hJ X κ q param s =
      s • e.symm (J₀ ((σ).hamiltonianVectorField (H₀ a) x) -
        (σ).hamiltonianVectorField (H₀ (Complex.I * a)) x) := by
  dsimp only
  let c := (R).clippedSource 0 w
  let y := (Tube) (w,v)
  let d := (A).domain p
  let z := (A).discTransport p w
  let a := polygonSourceDirection (Sₐ) d₀.val ((A).discTransport p) w
  let h₀ (b : ℂ) (x : P) := blockSeedFamilyParameterCLM κ d z x b param
  let W := (U ×ˢ (univ : Set ℂ)) ×ˢ (sphereProductAmbientOpen D : Set Raw)
  have hW : IsOpen W := (hU.prod isOpen_univ).prod (sphereProductAmbientOpen D).isOpen
  have hq : ((p,c),sphereProductInclusion D y) ∈ W :=
    ⟨⟨hp,mem_univ _⟩,sphereProductInclusion_mem_ambientOpen D y⟩
  have hD (t : Bool) : DifferentiableAt ℝ (H t) ((p,c),sphereProductInclusion D y) :=
    (((hHC t) _ hq).contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)
  have hOffClipped (t : Bool) (x : P) (hc : c ∉ openDisc) :
      harmonicBlockSeedPhysicalSlot hn d₀ δ κ t (p,c) x = 0 :=
    hOff p hp c ((R).clippedSource_mapsTo_surface le_rfl hw) (fun hk ↦ hc (hK hk)) x _
  have hRead (t : Bool) (x : P) : (H t) ((p,c),sphereProductInclusion D x) param =
      h₀ (if t then Complex.I * a else a) x :=
    DFunLike.congr_fun
      (harmonicBlockSeedRetractionSlot_clipped_eq_native hn d₀ δ κ
        (sphereProductNormalize D) (sphereProductInclusion D) (sphereProductNormalize_inclusion D)
        t p hw x (hOffClipped t x)) param
  have hJc : (harmonicBlockTransportedStructure hn d₀ pair J hJ X (p,c)).toEndomorphism y =
      (((Geom).polygonData n X d).complexStructure z).toEndomorphism y := by
    rw [harmonicBlockTransportedStructure_clipped_eq hn d₀ pair J hJ degree X hpT le_rfl hw,
      harmonicBlockTransportedStructure_eq_native hn d₀ pair J hJ degree X hpT hw]
  have h := graphPolygonHamiltonianParameterCoefficient_eq G φ labels hn d₀ pair X J hJ
    (H false) (H true) T v (p,c) param s hTube e he (hD false) (hD true)
    (K₀ := h₀ a) (K₁ := h₀ (Complex.I * a)) (hRead false) (hRead true)
  change _ = s • e.symm ((harmonicBlockTransportedStructure hn d₀ pair J hJ X (p,c)).toEndomorphism y
    ((σ).hamiltonianVectorField (h₀ a) y) - (σ).hamiltonianVectorField (h₀ (Complex.I * a)) y) at h
  rw [hJc] at h
  exact h

end JainFirst.NativeInterface.V2
