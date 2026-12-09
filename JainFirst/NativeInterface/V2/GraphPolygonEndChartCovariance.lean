module

public import JainFirst.NativeInterface.V2.GraphPolygonFrozenEndReadback
public import JainFirst.NativeInterface.V2.GraphPolygonActualPrincipal
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndChartFrame
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndChartResidual
public import JainFirst.Floer.V4.PairExistence.ChordFlowTailCR
public import JainFirst.Analysis.SpatialChartCRDifferential
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.NativeInterface.V2.GraphPolygonResidualComplex
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-! The true graph-tube residual has exact off-shell covariance in its
reverse-flow chart, at every displaced point of the local guard. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4 MarkedAffineSplice JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {V E O : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (F : GraphPolygonReferenceField d₀.val u)
  {L : O → Set (Dart E → UnitSphere)}
  (P : O → O → StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : (sphereProductForm (Dart E)).Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2)
  (X : Fin (n+1) → O) (i : Fin (n+1))

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Mₛ" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "J₀" => potentialProductStructure D
local notation "σ" => sphereProductForm D
local notation "Geom" => blockFloerGeometry (L := L) P J hJ degree
local notation "K" => FloerGeometry.polygonData (blockFloerGeometry (L := L) P J hJ degree) n X d₀.val
local notation "Pair" => FloerGeometry.stripDataAtEnd (blockFloerGeometry (L := L) P J hJ degree) X i
local notation "a" => harmonicNormalizedSourceCenter hn d₀
local notation "A" => harmonicNormalizedSource hn d₀
local notation "Tube" => F.tube G φ labels
local notation "Frozen" => graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ
local notation "Jf" => graphPolygonResidualComplex G φ labels (u 0) hn d₀ P X J hJ
local notation "Input" => graphPolygonResidualInput hn d₀ δ F (a)
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1,0) : Point)
local notation "dt" => ((0,1) : Point)
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (K) i)
local notation "U" => endHalfStrip (decide (i=0))

/-- The chart residual and complex operator are the exact transforms of the
native graph coefficients for a frozen fibre displacement. -/
theorem graphPolygonEndChartResidual_covariance
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    {q : Point} (hq : q ∈ interior (U)) (x : Fibre)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ,Fibre) Mₛ Fibre ∞)
    (hψ : chordFlow Pair q.2 0 ((Tube) ((e) q,x)) ∈ ψ.source)
    (axes : D → Vec3)
    (hHeight : chordVectorField Pair = fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight axes))
    (hRound : (Pair).complexStructure.tangentEndomorphism (q.2,(Tube) ((e) q,x)) =
      (J₀).toEndomorphism ((Tube) ((e) q,x)))
    (f : Fibre ≃L[ℝ] TangentSpace Iₛ ((Tube) ((e) q,x)))
    (hf : f.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) Iₛ (fun v ↦ (Tube) ((e) q,v)) x) :
    let Φ := polygonEndChartTube Pair ψ (e) (Tube)
    let B := (J₀).chartPushforward ψ.toOpenPartialHomeomorph
    let j := (Jf) ((Input) ((e) q) x)
    spatialChartCRResidual Φ B ds dt q x = chartFibreFDeriv Φ q x (j ((Frozen) ((Input) ((e) q) x))) ∧
      ∀ b : Fibre, B (Φ (q,x)) (chartFibreFDeriv Φ q x b) = chartFibreFDeriv Φ q x (j b) := by
  dsimp only
  let w := (e) q
  let hω := (sphereProductForm_isSymplectic D).isNondegenerate
  let Φ := polygonEndChartTube Pair ψ (e) (Tube)
  let R := fun x : Fibre ↦ (Frozen) ((Input) w x)
  let j := fun x : Fibre ↦ (Jf) ((Input) w x)
  let B := (J₀).chartPushforward ψ.toOpenPartialHomeomorph
  have hqU := interior_subset hq
  have hws := ((K).endChart i).mapsTo_surface hqU
  let hEnd := blockFloerGeometry_matchesEnds P J hJ degree
  let uₓ := fun z ↦ (Tube) (z,x)
  let yₓ := chordFlowRawEnd Pair (uₓ ∘ (e)) q
  let T : Fibre ≃L[ℝ] Fibre := chordFlowTangentTransport Pair hω yₓ q.2
  let Cψ : Fibre ≃L[ℝ] Fibre := partialChartFrame ψ yₓ hψ
  let Jp : Fibre →L[ℝ] Fibre := (Pair).complexStructure.tangentEndomorphism (q.2,uₓ w)
  let Q₀ := (Geom).polygonData n X ((A).domain (a))
  let Rₓ : Fibre := (K).residualAlong uₓ w (fderiv ℝ (e) q ds)
  let fₓ : Fibre ≃L[ℝ] Fibre := f
  have huₓ : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ uₓ d₀.val.surface := by
    exact (F.contMDiffOn_tube G φ labels hu).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn.contMDiffOn
      (fun _ h ↦ ⟨h,mem_univ _⟩)
  have hPc : chartFibreFDeriv Φ q x =
      Cψ.toContinuousLinearMap.comp (T.symm.toContinuousLinearMap.comp fₓ.toContinuousLinearMap) := by
    rw [chartFibreFDeriv_polygonEndChartTube Pair hω ψ (e) (Tube) q x
      ((F.contMDiff_tube_fibre G φ labels w x).mdifferentiableAt (by simp)) hψ,← hf]
    rfl
  have hRₓ : R x = fₓ.symm Rₓ :=
    graphPolygonResidualFrozen_center_end G φ labels hn d₀ δ F P J hJ degree X i hu hq x f hf
  have hJp : (Q₀.complexStructure ((A).discTransport (a) w)).toEndomorphism (uₓ w) = Jp := by
    let read (d : PolygonDomain n) (p : ℂ) : Fibre →L[ℝ] Fibre :=
      (((Geom).polygonData n X d).complexStructure p).toEndomorphism (uₓ w)
    have hDom := harmonicNormalizedSource_center hn d₀
    have hw₀ : (A).discTransport (a) w = w := harmonicNormalizedSource_center_id hn d₀ hws
    have h : read d₀.val w = Jp := (hEnd n X d₀.val i q hqU (uₓ w)).2
    exact (congrArg₂ read hDom hw₀).trans h
  have hjₓ : j x = fₓ.symm.toContinuousLinearMap.comp (Jp.comp fₓ.toContinuousLinearMap) := by
    have h := (graphPolygonResidualInput_frame_eq_native G φ labels hn d₀ δ F P J hJ degree X
      (harmonicNormalizedSource_center_mem hn d₀) hws x f hf).2.2
    change j x = fₓ.symm.toContinuousLinearMap.comp
      (((Q₀.complexStructure ((A).discTransport (a) w)).toEndomorphism (uₓ w)).comp
        fₓ.toContinuousLinearMap) at h
    rwa [hJp] at h
  have hRecover := chordFlowRawEnd_recover Pair hω (uₓ ∘ (e)) q
  have hRoundₓ (b : TangentSpace Iₛ yₓ) :
      chordFlowPulledStructure Pair hω yₓ q.2 b = (J₀) yₓ b := by
    apply chordFlowPulledStructure_eq_round_at_height Pair axes hHeight q.2 yₓ
    have heq : chordFlow Pair 0 q.2 yₓ = uₓ w := hRecover
    rw [heq]
    exact hRound
  have hPhysical := polygonEndFlow_chartResidual_eq_transverse (Geom) hEnd hω X d₀.val uₓ i huₓ hq
    (J₀) ψ hψ hRoundₓ
  let Jt (m : Mₛ) : Fibre →L[ℝ] Fibre := (Pair).complexStructure.tangentEndomorphism (q.2,m)
  have hTime : Jt (chordFlow Pair 0 q.2 yₓ) = Jp := congrArg Jt hRecover
  have hTransport (b : Fibre) : T.symm (Jp b) = (J₀) yₓ (T.symm b) := by
    have h := hRoundₓ (T.symm b)
    change T.symm (Jt (chordFlow Pair 0 q.2 yₓ) (T (T.symm b))) = _ at h
    rwa [hTime,T.apply_symm_apply] at h
  constructor
  · change spatialChartCRResidual Φ B ds dt q x = Cψ (T.symm (Jp Rₓ)) at hPhysical
    change spatialChartCRResidual Φ B ds dt q x = chartFibreFDeriv Φ q x (j x (R x))
    rw [hPhysical,hPc,hjₓ,hRₓ]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  · intro b
    change B (Φ (q,x)) (chartFibreFDeriv Φ q x b) = chartFibreFDeriv Φ q x (j x b)
    have hΦValue : Φ (q,x) = ψ yₓ := rfl
    rw [hΦValue,hPc,hjₓ]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    rw [hTransport (fₓ b)]
    exact partialChartStructure_apply_frame (J₀) ψ hψ _

end JainFirst.NativeInterface.V2
