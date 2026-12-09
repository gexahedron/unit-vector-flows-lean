module

public import JainFirst.NativeInterface.V2.GraphPolygonEndChartCovariance
public import JainFirst.NativeInterface.V2.GraphPolygonResidualModel
public import JainFirst.NativeInterface.V2.GraphPolygonResidualComplex
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndChartResidual
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndChartFrame
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndFlowRound
public import JainFirst.Native.StripAnalysis.GeometricHalfStripTailModel
public import JainFirst.Native.StripAnalysis.StripChartJetAtZero
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.NativeInterface.V2.GraphPolygonResidualComplex
import all JainFirst.Native.BlockF2ActualEndCoefficients
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-! Conjugate the original graph-polygon end coefficient by the actual
vertical chart differential. Each of its three raw slots is retained. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4 MarkedAffineSplice JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField stripChartZerothOrder stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6100000
set_option synthInstance.maxHeartbeats 75000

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
local notation "Principal" => graphPolygonResidualPrincipal G φ labels (u 0) hn d₀ δ P X J hJ
local notation "LC" => graphPolygonResidualLinearCoefficient G φ labels (u 0) hn d₀ δ P X J hJ
local notation "Jf" => graphPolygonResidualComplex G φ labels (u 0) hn d₀ P X J hJ
local notation "Input" => graphPolygonResidualInput hn d₀ δ F (a)
local notation "Guard" => graphPolygonResidualCoefficientGuard G φ labels (u 0) hn d₀ δ
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1,0) : Point)
local notation "dt" => ((0,1) : Point)
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (K) i)
local notation "U" => endHalfStrip (decide (i=0))

/-- The chart symbol on an actual open round tail intertwines the original
finite graph coefficient at the zero. The normalizing output factor is
the graph complex structure followed by the actual vertical chart frame. -/
theorem graphPolygonEndChartJetSymbol_intertwines
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    {q : Point} (hq : q ∈ interior (U))
    (hGuard : (Input) ((e) q) 0 ∈ (Guard))
    (hZero : (Frozen) ((Input) ((e) q) 0) = 0)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ,Fibre) Mₛ Fibre ∞)
    (hψ : chordFlowRawEnd Pair (u ∘ (e)) q ∈ ψ.source)
    (axes : D → Vec3)
    (hHeight : chordVectorField Pair = fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight axes))
    {O₀ : Set (ℝ × Mₛ)} (hO₀ : IsOpen O₀) (hNear : (q.2,u ((e) q)) ∈ O₀)
    (hRound : ∀ p ∈ O₀, (Pair).complexStructure.tangentEndomorphism p = (J₀).toEndomorphism p.2)
    (v : Fibre × Fibre × Fibre) :
    let Φ := polygonEndChartTube Pair ψ (e) (Tube)
    let C := fun z : Point ↦ chartFibreFDeriv Φ z 0
    stripEndChartJetSymbol (J₀) ψ (chordFlowRawEnd Pair (u ∘ (e))) q (stripFibreJetField C q v) =
      C q ((Jf) ((Input) ((e) q) 0) ((LC) ((Input) ((e) q) 0) v)) := by
  dsimp only
  let w := (e) q
  let hω := (sphereProductForm_isSymplectic D).isNondegenerate
  let Φ := polygonEndChartTube Pair ψ (e) (Tube)
  let C := fun z : Point ↦ chartFibreFDeriv Φ z 0
  let R := fun x : Fibre ↦ (Frozen) ((Input) w x)
  let j := fun x : Fibre ↦ (Jf) ((Input) w x)
  let B := (J₀).chartPushforward ψ.toOpenPartialHomeomorph
  let y := chordFlowRawEnd Pair (u ∘ (e))
  have hqU := interior_subset hq
  have hw := ((K).endChart i).mapsTo_interior q hq
  have hws := ((K).endChart i).mapsTo_surface hqU
  have hwsN : d₀.val.surface ∈ 𝓝 w := mem_of_superset (isOpen_ball.mem_nhds hw)
    (DiscBoundaryExpansion.openDisc_subset_surface d₀.val)
  have hT0 : (Tube) (w,0) = u w := F.tube_zero G φ labels hws
  have hψ₀ : chordFlow Pair q.2 0 ((Tube) (w,0)) ∈ ψ.source := by
    rw [hT0]
    exact hψ
  have hΦ : ContDiffAt ℝ ∞ Φ (q,(0 : Fibre)) := by
    apply contDiffAt_polygonEndChartTube Pair hω ψ (e) (Tube)
    · exact ((K).endChart i).smooth.contDiffAt (mem_interior_iff_mem_nhds.mp hq)
    · exact (F.contMDiffOn_tube G φ labels hu).contMDiffAt
        (prod_mem_nhds hwsN univ_mem)
    · exact hψ₀
  have hB : DifferentiableAt ℝ B (Φ (q,0)) :=
    ((contDiffOn_partialChartStructure (J₀) ψ).contDiffAt
      (ψ.open_target.mem_nhds (ψ.map_source hψ₀))).differentiableAt (by simp)
  have hInput : ContDiff ℝ ∞ (fun x : Fibre ↦ (Input) w x) := by
    change ContDiff ℝ ∞ (fun x : Fibre ↦ (((Input) w (0 : Fibre)).1,x))
    exact contDiff_const.prodMk contDiff_id
  have hRG : ContDiffAt ℝ ∞ (Frozen) ((Input) w 0) :=
    (contDiffOn_graphPolygonResidualFrozen G φ labels (u 0) hn d₀ δ P X J hJ).contDiffAt
      ((isOpen_graphPolygonResidualCoefficientGuard G φ labels (u 0) hn d₀ δ).mem_nhds hGuard)
  have hjG : ContDiffAt ℝ ∞ (Jf) ((Input) w 0) :=
    (contDiffOn_graphPolygonResidualComplex G φ labels (u 0) hn d₀ δ P X J hJ).contDiffAt
      ((isOpen_graphPolygonResidualCoefficientGuard G φ labels (u 0) hn d₀ δ).mem_nhds hGuard)
  have hR : DifferentiableAt ℝ R 0 := (hRG.comp 0 hInput.contDiffAt).differentiableAt (by simp)
  have hj : DifferentiableAt ℝ j 0 := (hjG.comp 0 hInput.contDiffAt).differentiableAt (by simp)
  obtain ⟨r,_,hr,_,_,f,hf,_⟩ := F.exists_tube_radius G φ labels
  have hr₀ : (0 : Fibre) ∈ ball 0 r := mem_ball_self hr
  have hjSq (b : Fibre) : j 0 (j 0 b) = -b := by
    have h := graphPolygonResidualComplex_input_sq G φ labels hn d₀ δ F P J hJ degree X
      (harmonicNormalizedSource_center_mem hn d₀) hws (0 : Fibre)
      (f w 0 hr₀) (hf w 0 hr₀)
    exact DFunLike.congr_fun h b
  have hLoc (x : Fibre) (hx : x ∈ ball 0 r)
      (hxψ : chordFlow Pair q.2 0 ((Tube) (w,x)) ∈ ψ.source)
      (hxR : (q.2,(Tube) (w,x)) ∈ O₀) :
      spatialChartCRResidual Φ B ds dt q x = chartFibreFDeriv Φ q x (j x (R x)) ∧
      ∀ b : Fibre, B (Φ (q,x)) (chartFibreFDeriv Φ q x b) = chartFibreFDeriv Φ q x (j x b) :=
    graphPolygonEndChartResidual_covariance G φ labels hn d₀ δ F P J hJ degree X i hu hq x
      ψ hxψ axes hHeight (hRound _ hxR) (f w x hx) (hf w x hx)
  have hY : ContinuousAt (fun x : Fibre ↦ chordFlow Pair q.2 0 ((Tube) (w,x))) 0 := by
    have hs : ContMDiff Iₛ Iₛ ∞ (chordFlow Pair q.2 0) :=
      (chordFlow_contMDiff Pair hω).comp ((contMDiff_const (c := (q.2,(0 : ℝ)))).prodMk contMDiff_id)
    exact (hs.continuous.comp (F.contMDiff_tube_fibre G φ labels w).continuous).continuousAt
  have hRY : ContinuousAt (fun x : Fibre ↦ (q.2,(Tube) (w,x))) 0 :=
    continuousAt_const.prodMk (F.contMDiff_tube_fibre G φ labels w).continuous.continuousAt
  have hRQ : (q.2,(Tube) (w,0)) ∈ O₀ := by rw [hT0]; exact hNear
  have hCov : spatialChartCRResidual Φ B ds dt q =ᶠ[𝓝 (0 : Fibre)]
      fun x ↦ chartFibreFDeriv Φ q x (j x (R x)) := by
    filter_upwards [isOpen_ball.mem_nhds hr₀,
      hY.preimage_mem_nhds (ψ.open_source.mem_nhds hψ₀),
      hRY.preimage_mem_nhds (hO₀.mem_nhds hRQ)] with x hx hxc hxr
    exact (hLoc x hx hxc hxr).1
  have h := stripCRJetCoefficient_transport_pushed_residual_at_zero
    (hΦ.of_le (by simp)) hB hj hR hZero hCov hjSq (hLoc 0 hr₀ hψ₀ hRQ).2 v
  have hwEq : (fun z ↦ Φ (z,(0 : Fibre))) =ᶠ[𝓝 q] ψ ∘ y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hq] with z hz
    have hTs := F.tube_zero G φ labels (((K).endChart i).mapsTo_surface hz)
    change ψ (chordFlow Pair z.2 0 ((Tube) ((e) z,0))) =
      ψ (chordFlow Pair z.2 0 (u ((e) z)))
    rw [hTs]
  have hOpen : q ∈ Floer.openStrip := ((mem_interior_endHalfStrip_iff _ _).1 hq).2
  have hZ : stripEndChartZerothOrder (J₀) ψ y q =
      (fderiv ℝ B (Φ (q,0))).flip (chartBaseFDeriv Φ q 0 dt) := by
    unfold stripEndChartZerothOrder stripChartZerothOrder chartBaseFDeriv
    rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hOpen),← hwEq.fderiv_eq,← hwEq.self_of_nhds]
    apply ContinuousLinearMap.ext
    intro z
    rfl
  have hLC : (LC) ((Input) w 0) v = v.2.2 - j 0 v.2.1 + fderiv ℝ R 0 v.1 := by
    have hP : (Principal) ((Input) w 0) = polygonTubePrincipal (0,1) (j 0) :=
      graphPolygonResidualPrincipal_center_end G φ labels hn d₀ δ F P J hJ degree X i hqU 0
    have hR' : fiberHadamardFactor (Frozen) ((Input) w 0) = fderiv ℝ R 0 := by
      change fiberHadamardFactor (Frozen) (((Input) w 0).1,(0 : Fibre)) = fderiv ℝ R 0
      exact fiberHadamardFactor_zero (Frozen) _
    change (Principal) ((Input) w 0) v + fiberHadamardFactor (Frozen) ((Input) w 0) v.1 = _
    rw [hP,hR']
    simp only [polygonTubePrincipal_apply,zero_smul,one_smul,sub_eq_add_neg]
    ac_rfl
  change stripCRJetCoefficient (B ((ψ ∘ y) q)) (stripEndChartZerothOrder (J₀) ψ y q)
      (stripFibreJetField C q v) =
    C q (j 0 ((LC) ((Input) w 0) v))
  rw [hLC,hZ,← hwEq.self_of_nhds]
  exact h

end JainFirst.NativeInterface.V2
