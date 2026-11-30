module

public import JainFirst.NativeInterface.V2.GraphPolygonResidualComplex
public import JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
public import JainFirst.NativeInterface.PolygonFeatureSmooth
import all JainFirst.NativeInterface.V2.GraphPolygonResidualComplex
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual

/-! The actual completed polygon principal part uses the native moved
source slots and the true conjugated almost complex structure. -/

public noncomputable section

open Function Manifold Matrix Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {V E O : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n + 1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)
  {form : SmoothTwoForm (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {L : O → Set (Dart E → UnitSphere)} (P : O → O → StripData form)
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2) (X : Fin (n + 1) → O)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" => (Fin (n-2) → ℝ)
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Mₐ" => harmonicNormalizedSource hn d₀
local notation "R" => harmonicAffineEndRadii d₀.val hn
local notation "Tube" => A.tube G φ labels
local notation "DGeom" => blockFloerGeometry (L := L) P J hJ degree
local notation "Jframe" => graphPolygonResidualComplex G φ labels (u 0) hn d₀ P X J hJ
local notation "Pr" => graphPolygonResidualPrincipal G φ labels (u 0) hn d₀ δ P X J hJ

/-- The finite feature input is smooth on the actual reference surface. -/
theorem contDiffOn_graphPolygonResidualInput (p : B) :
    ContDiffOn ℝ ∞ (fun a : ℂ × Fibre ↦ graphPolygonResidualInput hn d₀ δ A p a.1 a.2)
      (d₀.val.surface ×ˢ (univ : Set Fibre)) := by
  have hC : ContDiffOn ℝ ∞ ((R).clippedSource 0) d₀.val.surface :=
    fun w hw ↦ ((R).clippedSource_contDiffAt 0 hw).contDiffWithinAt
  have hF := contDiffOn_polygonFeatureFirstJet d₀.val (Sₐ)
    (harmonicPolygonSobolevData_valid d₀.val hn δ) A.contDiffOn_features
  have hfst : MapsTo (Prod.fst : ℂ × Fibre → ℂ) (d₀.val.surface ×ˢ univ) d₀.val.surface :=
    fun _ h ↦ h.1
  exact ((contDiffOn_const.prodMk (hC.comp contDiffOn_fst hfst)).prodMk
    (hF.comp contDiffOn_fst hfst)).prodMk contDiffOn_snd

include degree in
/-- The true complex coefficient squares to minus the identity at every actual tube value. -/
theorem graphPolygonResidualComplex_input_sq
    {p : B} (hp : p ∈ (Mₐ).transportParameters) {w : ℂ} (hw : w ∈ d₀.val.surface)
    (v : Fibre) (e : Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) (w,v)))
    (he : e.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun y ↦ (Tube) (w,y)) v) :
    (Jframe) (graphPolygonResidualInput hn d₀ δ A p w v) *
      (Jframe) (graphPolygonResidualInput hn d₀ δ A p w v) = -1 := by
  let q := graphPolygonResidualInput hn d₀ δ A p w v
  let x := (Tube) (w,v)
  let Q := (DGeom).polygonData n X ((Mₐ).domain p)
  let J₀ := (Q.complexStructure ((Mₐ).discTransport p w)).toEndomorphism x
  have hf : (Jframe) q = e.symm.toContinuousLinearMap.comp (J₀.comp e.toContinuousLinearMap) :=
    (graphPolygonResidualInput_frame_eq_native G φ labels hn d₀ δ A P J hJ degree X hp hw v e he).2.2
  have hsq (z : TangentSpace Iₛ x) : J₀ (J₀ z) = -z :=
    (Q.complexStructure ((Mₐ).discTransport p w)).apply_apply _ z
  change (Jframe) q * (Jframe) q = -1
  rw [hf]
  apply ContinuousLinearMap.ext
  intro z
  rw [mul_apply_eq_comp]
  change e.symm (J₀ (e (e.symm (J₀ (e z))))) = -z
  rw [e.apply_symm_apply, hsq, map_neg, e.symm_apply_apply]

/-- The original derivative slots use the complex partner in the actual moving polygon. -/
theorem graphPolygonResidualPrincipal_input_eq
    {p : B} (hp : p ∈ (Mₐ).transportParameters) {w : ℂ} (hw : w ∈ d₀.val.surface)
    (v : Fibre) :
    (Pr) (graphPolygonResidualInput hn d₀ δ A p w v) =
      polygonTubePrincipal (polygonPartnerCoordinates (Sₐ) d₀.val ((Mₐ).domain p)
        ((Mₐ).discTransport p) ((Mₐ).discTransportInverse p) w)
        ((Jframe) (graphPolygonResidualInput hn d₀ δ A p w v)) := by
  rw [graphPolygonResidualPrincipal_eq]
  change polygonTubePrincipal (harmonicTransportedPartner hn d₀ δ (p,(R).clippedSource 0 w)) _ = _
  rw [harmonicTransportedPartner_clipped_eq hn d₀ δ hp le_rfl hw,
    harmonicTransportedPartner_eq_physical hn d₀ δ hp hw]

end JainFirst.NativeInterface.V2
