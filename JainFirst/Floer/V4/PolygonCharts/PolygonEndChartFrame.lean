module

public import JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
public import JainFirst.Analysis.SpatialChartMixedDifferential
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! The true vertical frame of a polygon end is the derivative of its
actual tube under reverse chord flow and the simultaneous chart. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

variable {E H M V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} (B : StripData form)

local notation "Point" => (ℝ × ℝ)
local notation "Iᵛ" => 𝓘(ℝ,V)
local notation "Iʷ" => 𝓘(ℝ,W)
local notation "Ź" => 𝓘(ℝ,Point × V)
local notation "Ū" => 𝓘(ℝ,ℂ × V)

/-- The actual polygon tube restricted to the end, in the prescribed
Hamiltonian flow-off coordinates. -/
@[expose] def polygonEndChartTube (ψ : PartialDiffeomorph I Iʷ M W ∞)
    (e : Point → ℂ) (T : ℂ × V → M) : Point × V → W :=
  fun p ↦ ψ (chordFlow B p.1.2 0 (T (e p.1,p.2)))

omit [I.Boundaryless] in
/-- A genuine open chart guard allows the local smooth polygon tube to be
used with its full ordinary derivatives at an interior point of the end. -/
theorem contDiffAt_polygonEndChartTube (hform : form.IsNondegenerate)
    (ψ : PartialDiffeomorph I Iʷ M W ∞) (e : Point → ℂ) (T : ℂ × V → M)
    {q : Point} {x : V} (he : ContDiffAt ℝ ∞ e q)
    (hT : ContMDiffAt Ū I ∞ T (e q,x))
    (hψ : chordFlow B q.2 0 (T (e q,x)) ∈ ψ.source) :
    ContDiffAt ℝ ∞ (polygonEndChartTube B ψ e T) (q,x) := by
  have he' : ContDiffAt ℝ ∞ (fun p : Point × V ↦ (e p.1,p.2)) (q,x) :=
    (he.comp (q,x) contDiffAt_fst).prodMk contDiffAt_snd
  have hT' := hT.comp (q,x) he'.contMDiffAt
  have ht : ContDiffAt ℝ ∞ (fun p : Point × V ↦ p.1.2) (q,x) :=
    contDiffAt_snd.comp (q,x) contDiffAt_fst
  have ht' : ContMDiffAt Ź 𝓘(ℝ) ∞ (fun p : Point × V ↦ p.1.2) (q,x) := ht.contMDiffAt
  have hz' : ContMDiffAt Ź 𝓘(ℝ) ∞ (fun _ : Point × V ↦ (0 : ℝ)) (q,x) := contMDiffAt_const
  have hp := ht'.prodMk hz'
  have hFlow := (chordFlow_contMDiff B hform).contMDiffAt.comp (q,x)
    (hp.prodMk hT')
  have hChart := ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hψ)
  exact (hChart.comp (q,x) hFlow).contDiffAt

omit [I.Boundaryless] in
/-- The vertical derivative is the literal composition of the native
tube differential, reverse flow, and the prescribed chart. -/
theorem chartFibreFDeriv_polygonEndChartTube [T2Space W] (hform : form.IsNondegenerate)
    (ψ : PartialDiffeomorph I Iʷ M W ∞) (e : Point → ℂ) (T : ℂ × V → M)
    (q : Point) (x : V)
    (hT : MDifferentiableAt Iᵛ I (fun a ↦ T (e q,a)) x)
    (hψ : chordFlow B q.2 0 (T (e q,x)) ∈ ψ.source) :
    let v := chordFlow B q.2 0 (T (e q,x))
    let E := chordFlowTangentTransport B hform v q.2
    chartFibreFDeriv (polygonEndChartTube B ψ e T) q x =
      (partialChartFrame ψ v hψ).toContinuousLinearMap.comp
        (E.symm.toContinuousLinearMap.comp (mfderiv Iᵛ I (fun a ↦ T (e q,a)) x)) := by
  dsimp only
  let y := T (e q,x)
  let v := chordFlow B q.2 0 y
  let F := chordFlowTangentTransport B hform v q.2
  have hFlow : ContMDiff I I ∞ (chordFlow B q.2 0) :=
    (chordFlow_contMDiff B hform).comp
      ((contMDiff_const (c := (q.2,(0 : ℝ)))).prodMk contMDiff_id)
  have hRecover : chordFlow B 0 q.2 v = y := by
    change chordFlow B 0 q.2 (chordFlow B q.2 0 y) = y
    rw [chordFlow_trans B hform,chordFlow_self]
  have hF : mfderiv I I (chordFlow B q.2 0) y = F.symm.toContinuousLinearMap := by
    ext z
    have h := chordFlowTangentTransport_symm_apply B hform v q.2 z
    rw [hRecover] at h
    exact h.symm
  have h₁ := (hFlow y).mdifferentiableAt (by simp)
  have h₂ := ψ.mdifferentiableAt (by simp) hψ
  have hder := h₂.hasMFDerivAt.comp x (h₁.hasMFDerivAt.comp x hT.hasMFDerivAt)
  have h : HasFDerivAt (fun a : V ↦ polygonEndChartTube B ψ e T (q,a))
      ((mfderiv I Iʷ ψ v).comp ((mfderiv I I (chordFlow B q.2 0) y).comp
        (mfderiv Iᵛ I (fun a ↦ T (e q,a)) x))) x := hasMFDerivAt_iff_hasFDerivAt.mp hder
  change chartFibreFDeriv (polygonEndChartTube B ψ e T) q x =
    (partialChartFrame ψ v hψ).toContinuousLinearMap.comp
      (F.symm.toContinuousLinearMap.comp (mfderiv Iᵛ I (fun a ↦ T (e q,a)) x))
  rw [chartFibreFDeriv,partialChartFrame_toContinuousLinearMap,← hF]
  exact h.fderiv

variable {F K N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace K N]

/-- In the adapted chart the reverse-flow differential reads the actual
embedded tangent as the fixed trace plane, on either edge time. -/
theorem polygonEndFlowChartFrame_mem_plane (hform : form.IsSymplectic)
    {ι : N → M} (hι : hform.isNondegenerate.IsLagrangianEmbedding J ι) (a : N) (t : ℝ)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (Q : Submodule ℝ E) (hQ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow B 0 t ⁻¹' range ι) Q)
    (hψ : chordFlow B t 0 (ι a) ∈ ψ.source) (z : TangentSpace I (ι a)) :
    let v := chordFlow B t 0 (ι a)
    let U := chordFlowTangentTransport B hform.isNondegenerate v t
    partialChartFrame ψ v hψ (U.symm z) ∈ Q ↔ z ∈ (mfderiv J I ι a).range := by
  dsimp only
  let v := chordFlow B t 0 (ι a)
  let U := chordFlowTangentTransport B hform.isNondegenerate v t
  let f := chordFlow B t 0 ∘ ι
  let C := partialChartFrame ψ v hψ
  have hrevRange : range f = chordFlow B 0 t ⁻¹' range ι := by
    ext w
    constructor
    · rintro ⟨b,rfl⟩
      change chordFlow B 0 t (chordFlow B t 0 (ι b)) ∈ range ι
      rw [chordFlow_trans B hform.isNondegenerate,chordFlow_self]
      exact mem_range_self b
    · rintro ⟨b,hb⟩
      change ι b = chordFlow B 0 t w at hb
      refine ⟨b,?_⟩
      change chordFlow B t 0 (ι b) = w
      rw [hb,chordFlow_trans B hform.isNondegenerate,chordFlow_self]
  have hLag := chordFlowReverse_lagrangianEmbedding B hform hι t
  have hImage : ψ.toOpenPartialHomeomorph.IsImage (range f) Q := hrevRange ▸ hQ
  have hPlane : (mfderiv J I f a).range.map C.toLinearMap = Q :=
    adaptedChart_frame_tangent hLag.isSmoothEmbedding hψ hImage
  have hFlow : ContMDiff I I ∞ (chordFlow B t 0) :=
    (chordFlow_contMDiff B hform.isNondegenerate).comp
      ((contMDiff_const (c := (t,(0 : ℝ)))).prodMk contMDiff_id)
  have hRec : chordFlow B 0 t v = ι a := by
    change chordFlow B 0 t (chordFlow B t 0 (ι a)) = ι a
    rw [chordFlow_trans B hform.isNondegenerate,chordFlow_self]
  have hFrame : mfderiv I I (chordFlow B t 0) (ι a) = U.symm.toContinuousLinearMap := by
    ext w
    have h := chordFlowTangentTransport_symm_apply B hform.isNondegenerate v t w
    rw [hRec] at h
    exact h.symm
  have hRange : (mfderiv J I f a).range =
      (mfderiv J I ι a).range.map U.symm.toLinearMap := by
    rw [show f = chordFlow B t 0 ∘ ι by rfl,
      mfderiv_comp a ((hFlow (ι a)).mdifferentiableAt (by simp))
        ((hι.isImmersion.contMDiff a).mdifferentiableAt (by simp)),
      hFrame,ContinuousLinearMap.toLinearMap_comp,LinearMap.range_comp]
    rfl
  change C (U.symm z) ∈ Q ↔ z ∈ (mfderiv J I ι a).range
  rw [← hPlane,hRange,← Submodule.map_comp]
  constructor
  · rintro ⟨y,hy,he⟩
    have hh : C (U.symm y) = C (U.symm z) := he
    exact (U.symm.injective (C.injective hh)) ▸ hy
  · intro hz
    exact ⟨z,hz,rfl⟩

end JainFirst.Floer.V4
