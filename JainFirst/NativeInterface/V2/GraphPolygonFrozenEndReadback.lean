module

public import JainFirst.NativeInterface.V2.GraphPolygonFrozenPhysicalEquation
public import JainFirst.NativeInterface.V2.GraphPolygonFrozenEndGerm
public import JainFirst.NativeInterface.V2.BlockPolygonSobolev
public import JainFirst.NativeInterface.V2.HarmonicTransportedEndFrame
public import JainFirst.NativeInterface.V2.GraphPolygonActualPrincipal
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.NativeInterface.Sobolev
import all JainFirst.NativeInterface.PolygonCylindricalResidual

/-! Read the exact finite graph coefficients on the original signed end of
the normalized source at fixed domain and arbitrary small fibre displacement. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4 MarkedAffineSplice

set_option maxHeartbeats 750000

variable {V E O : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (F : GraphPolygonReferenceField d₀.val u)
  {form : SmoothTwoForm (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {L : O → Set (Dart E → UnitSphere)}
  (P : O → O → StripData form)
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2)
  (X : Fin (n+1) → O)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Geom" => blockFloerGeometry (L := L) P J hJ degree
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "R" => harmonicAffineEndRadii d₀.val hn
local notation "A" => harmonicNormalizedSource hn d₀
local notation "a" => harmonicNormalizedSourceCenter hn d₀
local notation "Tube" => F.tube G φ labels
local notation "Frozen" => graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ
local notation "Principal" => graphPolygonResidualPrincipal G φ labels (u 0) hn d₀ δ P X J hJ
local notation "Jf" => graphPolygonResidualComplex G φ labels (u 0) hn d₀ P X J hJ
local notation "Input" => graphPolygonResidualInput hn d₀ δ F (a)
local notation "K" => FloerGeometry.polygonData (blockFloerGeometry (L := L) P J hJ degree) n X d₀.val
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1,0) : Point)

variable (i : Fin (n+1))

local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (K) i)
local notation "U" => endHalfStrip (decide (i=0))

/-- The original frozen residual, at every fixed displacement, reads the
same actual end residual on the graph tube. -/
theorem graphPolygonResidualFrozen_center_end
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    {q : Point} (hq : q ∈ interior (U)) (x : Fibre)
    (f : Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) ((e) q,x)))
    (hf : f.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun v ↦ (Tube) ((e) q,v)) x) :
    (Frozen) ((Input) ((e) q) x) = f.symm
      ((K).residualAlong (fun z ↦ (Tube) (z,x)) ((e) q) (fderiv ℝ (e) q ds)) := by
  let w := (e) q
  let f₀ := fun z ↦ (Tube) (z,x)
  let τ := (A).discTransport (a)
  let N := graphPolygonTransportedTubeMap G φ labels hn d₀ F (a) (fun _ ↦ x)
  let K₀ := (Geom).polygonData n X ((A).domain (a))
  have hw : w ∈ openDisc := ((K).endChart i).mapsTo_interior _ hq
  have ha := harmonicNormalizedSource_center_mem hn d₀
  have hF : f.symm (cylindricalPolygonResidual (Sₐ) d₀.val K₀ τ N w : Fibre) =
      (Frozen) ((Input) w x) :=
    graphPolygonResidualInput_constant_eq_native G φ labels hn d₀ δ F
      P J hJ degree X hu ha hw x f hf
  have hCenter : (cylindricalPolygonResidual (Sₐ) d₀.val K₀ τ N w : Fibre) =
      K₀.residualAlong f₀ w ((Sₐ).first w) :=
    graphPolygon_cylindricalResidual_center_constant G φ labels hn d₀ δ F K₀ hw x
  have hFrame : (Sₐ).first w = fderiv ℝ (e) q ds :=
    ((blockFloerGeometry_harmonicSobolev P J hJ degree X d₀.val hn δ).2 i q hq).1
  have hD : (K₀.residualAlong f₀ w (fderiv ℝ (e) q ds) : Fibre) =
      (K).residualAlong f₀ w (fderiv ℝ (e) q ds) := by
    let b (d : PolygonDomain n) : Fibre :=
      ((Geom).polygonData n X d).residualAlong f₀ w (fderiv ℝ (e) q ds)
    exact congrArg b (harmonicNormalizedSource_center hn d₀)
  rw [hCenter,hFrame,hD] at hF
  exact hF.symm

/-- Exactly the original two jet slots occur on a genuine end, with its
original framed family structure. -/
theorem graphPolygonResidualPrincipal_center_end {q : Point} (hq : q ∈ U) (x : Fibre) :
    (Principal) ((Input) ((e) q) x) = polygonTubePrincipal (0,1) ((Jf) ((Input) ((e) q) x)) := by
  have hEq := blockFloerGeometry_chart d₀.val hn P X J hJ degree i hq.2
  have hw := ((K).endChart i).mapsTo_surface hq
  have hInput : ((Input) ((e) q) x).1.1 = ((a),(R).clippedSource 0 ((e) q)) := by
    rfl
  let p := harmonicTransportedPartner hn d₀ δ
  have hP : p (((Input) ((e) q) x).1.1) = (0,1) := by
    refine (congrArg p hInput).trans ?_
    have ha := harmonicNormalizedSource_center_mem hn d₀
    exact (harmonicTransportedPartner_clipped_eq hn d₀ δ ha le_rfl hw).trans
      ((congrArg (fun w ↦ p ((a),w)) hEq).trans (harmonicTransportedPartner_on_chart hn d₀ δ ha i hq))
  rw [graphPolygonResidualPrincipal_eq]
  exact congrArg (fun b ↦ polygonTubePrincipal b ((Jf) ((Input) ((e) q) x))) hP

end JainFirst.NativeInterface.V2
