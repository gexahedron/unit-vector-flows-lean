module

public import JainFirst.Floer.V4.PolygonCharts.PolygonEndChartFrame
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonReferenceTube
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonTubeUniform
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-! A finite smooth formula for the actual end frame uses only time and
the original finite graph features. The model has exactly the same
vertical differential at every actual tube point. -/

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {V E : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option V2.Label)
  (z₀ : Dart E → UnitSphere)
  (P : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
    𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
    (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "Q" => ((Fin (n+1) → Icc (0 : ℝ) 1) ×
  (D → Matrix.specialOrthogonalGroup (Fin 3) ℝ))
local notation "TimeData" => (ℝ × Z)
local notation "Input" => (TimeData × Fibre)
local notation "Ambient" => graphPolygonTransportAmbient G φ labels z₀

/-- Reverse-flow image of the graph tube in finite feature variables. -/
@[expose] def graphPolygonEndModelPoint (p : Input) : Mₛ :=
  chordFlow P p.1.1 0 (sphereProductNormalize D ((Ambient) (p.1.2,p.2)))

@[expose] def graphPolygonEndModelRawGuard : Set Input :=
  (fun p : Input ↦ (Ambient) (p.1.2,p.2)) ⁻¹' sphereProductAmbientOpen D

private theorem rawGuard_open : IsOpen (graphPolygonEndModelRawGuard G φ labels z₀) :=
  (sphereProductAmbientOpen D).isOpen.preimage
    ((contDiff_graphPolygonTransportAmbient G φ labels z₀).continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

theorem contMDiffOn_graphPolygonEndModelPoint :
    ContMDiffOn 𝓘(ℝ,Input) Iₛ ∞ (graphPolygonEndModelPoint G φ labels z₀ P)
      (graphPolygonEndModelRawGuard G φ labels z₀) := by
  have hRaw : ContDiff ℝ ∞ (fun p : Input ↦ (Ambient) (p.1.2,p.2)) :=
    (contDiff_graphPolygonTransportAmbient G φ labels z₀).comp
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hNorm := (contMDiffOn_sphereProductNormalize D).comp hRaw.contDiffOn.contMDiffOn
    (s := graphPolygonEndModelRawGuard G φ labels z₀) (fun _ h ↦ h)
  have ht : ContMDiff 𝓘(ℝ,Input) 𝓘(ℝ) ∞ (fun p : Input ↦ p.1.1) :=
    (contDiff_fst.comp contDiff_fst).contMDiff
  exact (chordFlow_contMDiff P (sphereProductForm_isSymplectic D).isNondegenerate).comp_contMDiffOn
    ((ht.prodMk (contMDiff_const (c := (0 : ℝ)))).contMDiffOn.prodMk hNorm)

/-- Actual open chart guard for the finite variables and the fixed zero displacement. -/
@[expose] def graphPolygonEndModelGuard : Set TimeData :=
  (fun p : TimeData ↦ (p,(0 : Fibre))) ⁻¹'
    (graphPolygonEndModelRawGuard G φ labels z₀ ∩ (graphPolygonEndModelPoint G φ labels z₀ P) ⁻¹' ψ.source)

theorem isOpen_graphPolygonEndModelGuard : IsOpen (graphPolygonEndModelGuard G φ labels z₀ P ψ) :=
  ((contMDiffOn_graphPolygonEndModelPoint G φ labels z₀ P).continuousOn.isOpen_inter_preimage
    (rawGuard_open G φ labels z₀) ψ.open_source).preimage (continuous_id.prodMk continuous_const)

/-- The finite feature formula for the vertical isomorphism used in the raw jet body. -/
@[expose] def graphPolygonEndModelFrame (p : TimeData) : Fibre →L[ℝ] Fibre :=
  chartFibreFDeriv (ψ ∘ graphPolygonEndModelPoint G φ labels z₀ P) p 0

theorem contDiffOn_graphPolygonEndModelFrame :
    ContDiffOn ℝ ∞ (graphPolygonEndModelFrame G φ labels z₀ P ψ)
      (graphPolygonEndModelGuard G φ labels z₀ P ψ) := by
  let M := graphPolygonEndModelPoint G φ labels z₀ P
  let U := graphPolygonEndModelRawGuard G φ labels z₀ ∩ M ⁻¹' ψ.source
  let f := ψ ∘ M
  have hMo := contMDiffOn_graphPolygonEndModelPoint G φ labels z₀ P
  have hU : IsOpen U := hMo.continuousOn.isOpen_inter_preimage (rawGuard_open G φ labels z₀) ψ.open_source
  have hf : ContDiffOn ℝ ∞ f U :=
    (ψ.contMDiffOn.comp (hMo.mono inter_subset_left) (fun _ h ↦ h.2)).contDiffOn
  let s := graphPolygonEndModelGuard G φ labels z₀ P ψ
  let j : TimeData → Input := fun t ↦ (t,0)
  have hj : ContDiff ℝ ∞ j := contDiff_id.prodMk contDiff_const
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f ∘ j) s :=
    (hf.fderiv_of_isOpen (m := ∞) hU (by simp)).comp hj.contDiffOn (fun _ h ↦ h)
  have hF := hD.clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ TimeData Fibre))
  refine hF.congr ?_
  intro p hp
  exact chartFibreFDeriv_eq_comp_inr ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))

/-- On every actual compact feature value the normalized raw formula is the
original finite graph tube for every displacement. -/
theorem graphPolygonEndModelPoint_eq_rotatedTube (t : ℝ) (a : Q) (x : Fibre) :
    graphPolygonEndModelPoint G φ labels z₀ P ((t,graphPolygonRotationParameters a),x) =
      chordFlow P t 0 (graphPolygonRotatedTube G φ labels z₀ a x) := by
  unfold graphPolygonEndModelPoint
  rw [congrFun (graphPolygonTransportAmbient_eq_rotatedTube G φ labels z₀ a) x]
  exact congrArg (chordFlow P t 0) (sphereProductNormalize_inclusion D _)

theorem graphPolygonEndModel_mem_rawGuard (t : ℝ) (a : Q) (x : Fibre) :
    ((t,graphPolygonRotationParameters a),x) ∈ graphPolygonEndModelRawGuard G φ labels z₀ := by
  change (Ambient) (graphPolygonRotationParameters a,x) ∈ sphereProductAmbientOpen D
  rw [congrFun (graphPolygonTransportAmbient_eq_rotatedTube G φ labels z₀ a) x]
  exact sphereProductInclusion_mem_ambientOpen D _

/-- Every guarded feature value of the actual compact finite graph family
gives an invertible vertical end frame. -/
theorem graphPolygonEndModelFrame_isInvertible (t : ℝ) (a : Q)
    (hψ : graphPolygonEndModelPoint G φ labels z₀ P ((t,graphPolygonRotationParameters a),0) ∈ ψ.source) :
    (graphPolygonEndModelFrame G φ labels z₀ P ψ (t,graphPolygonRotationParameters a)).IsInvertible := by
  let T : ℂ × Fibre → Mₛ := fun p ↦ graphPolygonRotatedTube G φ labels z₀ a p.2
  let e : ℝ × ℝ → ℂ := fun _ ↦ 0
  let q : ℝ × ℝ := (0,t)
  have hEq : (fun x : Fibre ↦ ψ (graphPolygonEndModelPoint G φ labels z₀ P ((t,
        graphPolygonRotationParameters a),x))) = fun x ↦ polygonEndChartTube P ψ e T (q,x) := by
    funext x
    exact congrArg ψ (graphPolygonEndModelPoint_eq_rotatedTube G φ labels z₀ P t a x)
  have hψ' : chordFlow P q.2 0 (T (e q,0)) ∈ ψ.source :=
    (graphPolygonEndModelPoint_eq_rotatedTube G φ labels z₀ P t a 0) ▸ hψ
  let y := chordFlow P q.2 0 (T (e q,0))
  let C := partialChartFrame ψ y hψ'
  let A := chordFlowTangentTransport P (sphereProductForm_isSymplectic D).isNondegenerate y q.2
  obtain ⟨r,_,hr,_,_,f,hf,_⟩ := exists_graphPolygonRotatedTube_radius G φ labels z₀
  let f₀ := f a 0 (mem_ball_self hr)
  have h := hf a 0 (mem_ball_self hr)
  have hT : MDifferentiableAt 𝓘(ℝ,Fibre) Iₛ (fun x ↦ T (e q,x)) 0 :=
    (contMDiff_graphPolygonRotatedTube G φ labels z₀ a 0).mdifferentiableAt (by simp)
  refine ⟨f₀.trans (A.symm.trans C),?_⟩
  unfold graphPolygonEndModelFrame
  change (f₀.trans (A.symm.trans C)).toContinuousLinearMap =
    fderiv ℝ (fun x : Fibre ↦ ψ (graphPolygonEndModelPoint G φ labels z₀ P
      ((t,graphPolygonRotationParameters a),x))) 0
  rw [hEq]
  change (f₀.trans (A.symm.trans C)).toContinuousLinearMap =
    chartFibreFDeriv (polygonEndChartTube P ψ e T) q 0
  rw [chartFibreFDeriv_polygonEndChartTube P (sphereProductForm_isSymplectic D).isNondegenerate
    ψ e T q 0 hT hψ',← h]
  rfl

/-- Factor the literal polygon end frame through the time and original
bounded graph feature values. -/
theorem graphPolygonEndModelFrame_eq_chartFibre
    {d : PolygonDomain n} {u : ℂ → Dart E → UnitSphere} (F : GraphPolygonReferenceField d u)
    (e : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    graphPolygonEndModelFrame G φ labels (u 0) P ψ (q.2,F.features (e q)) =
      chartFibreFDeriv (polygonEndChartTube P ψ e (F.tube G φ labels)) q 0 := by
  have h : (fun x : Fibre ↦ ψ (graphPolygonEndModelPoint G φ labels (u 0) P
      ((q.2,F.features (e q)),x))) = fun x ↦ polygonEndChartTube P ψ e (F.tube G φ labels) (q,x) := by
    funext x
    unfold graphPolygonEndModelPoint polygonEndChartTube
    rw [congrFun (F.transportAmbient_eq_tube G φ labels (e q)) x]
    exact congrArg (fun y : Mₛ ↦ ψ (chordFlow P q.2 0 y)) (sphereProductNormalize_inclusion D _)
  exact congrArg (fun f : Fibre → Fibre ↦ fderiv ℝ f 0) h

end JainFirst.Floer.V4
