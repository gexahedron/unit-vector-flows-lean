module

public import JainFirst.NativeInterface.PolygonWindowRawJet
public import JainFirst.NativeInterface.PolygonMeasureDensity
public import JainFirst.NativeInterface.PolygonSmoothCore
public import TauCeti.Analysis.Sobolev.GraphStep.Basic

/-! Every completed polygon state has its original weak derivative on any
compact physical window. The result uses the closed weak graph and the
literal weighted smooth-core generators. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] {n : ℕ} {d : Domain n} {S : SobolevData} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Fin (n + 1) → ℂ → Submodule ℝ V}

local notation "Jet" => (V × V × V)
local notation "EulerJet" => (V × (ℂ →L[ℝ] V))
local notation "Raw" => Lp Jet p S.measure
local notation "W" => PolygonW1p S d F p

theorem polygonWindowVolume_absolutelyContinuous (hS : S.Valid d) (Ω : Opens ℂ)
    (hΩ : (Ω : Set ℂ) ⊆ Floer.openDisc) :
    (volume : Measure ℂ).restrict Ω ≪ S.measure :=
  (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hΩ le_rfl)).trans
    (polygonVolume_absolutelyContinuous hS)

/-- The literal completed polygon jet carries the local weak equation
for its value and ordinary derivative slots in physical coordinates. -/
theorem polygonW1p_hasWeakFDeriv_window (hS : S.Valid d) (Ω : Opens ℂ)
    (hΩ : (Ω : Set ℂ) ⊆ Floer.openDisc) {K : Set ℂ} (hK : IsCompact K)
    (hKd : K ⊆ d.surface) (hΩK : (Ω : Set ℂ) ⊆ K) (v : W) :
    HasWeakFDerivOn volume Ω
      (fun w ↦ (polygonEuclideanJetCoefficient S w (v.val w)).1)
      (fun w ↦ (polygonEuclideanJetCoefficient S w (v.val w)).2) := by
  let ν := (volume : Measure ℂ).restrict Ω
  obtain ⟨J, hJ⟩ := exists_polygonWindowRawJet (V := V) (p := p) hS Ω hΩ hK hKd hΩK
  let V₀ := ContinuousLinearMap.fst ℝ V (ℂ →L[ℝ] V)
  let D₀ := ContinuousLinearMap.snd ℝ V (ℂ →L[ℝ] V)
  let value := (V₀.compLpL p ν).comp J
  let deriv := (D₀.compLpL p ν).comp J
  have hVal (f : Raw) : value f =ᵐ[ν] fun w ↦ (polygonEuclideanJetCoefficient S w (f w)).1 := by
    filter_upwards [V₀.coeFn_compLpL (J f), hJ f] with w hw hz
    change (V₀.compLpL p ν (J f)) w = _
    rw [hw, hz]
    rfl
  have hDeriv (f : Raw) : deriv f =ᵐ[ν] fun w ↦ (polygonEuclideanJetCoefficient S w (f w)).2 := by
    filter_upwards [D₀.coeFn_compLpL (J f), hJ f] with w hw hz
    change (D₀.compLpL p ν (J f)) w = _
    rw [hw, hz]
    rfl
  let graph : Raw →L[ℝ] WeakDerivStepJetLp volume Ω p Raw V :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ _).prod deriv)
  let G := (weakDerivStepSubmodule volume Ω p value).toSubmodule.comap graph.toLinearMap
  have hG : IsClosed (G : Set Raw) :=
    (weakDerivStepSubmodule volume Ω p value).isClosed.preimage graph.continuous
  have hWeak (a : Raw) :
      a ∈ G ↔ HasWeakFDerivOn volume Ω (value a) (deriv a) :=
    mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn value (graph a)
  have hCore : polygonCore S d F p ⊆ G := by
    intro a ha
    obtain ⟨ξ, hξ, _, _, hraw⟩ := ha
    have hAO := polygonWindowVolume_absolutelyContinuous hS Ω hΩ
    have hRead : (fun w ↦ polygonEuclideanJetCoefficient S w (a w)) =ᵐ[ν]
        fun w ↦ (ξ w, fderiv ℝ ξ w) := by
      filter_upwards [hAO.ae_eq hraw, ae_restrict_mem Ω.isOpen.measurableSet]
        with w hξw hw
      have hds := DiscBoundaryExpansion.openDisc_subset_surface d
      have hn := mem_of_superset (isOpen_ball.mem_nhds (hΩ hw)) hds
      rw [hξw, polygonEuclideanJetCoefficient_weightedJet hS ξ (hds (hΩ hw)),
        fderivWithin_of_mem_nhds hn]
    have he₁ := (hVal a).trans (hRead.fun_comp Prod.fst)
    have he₂ := (hDeriv a).trans (hRead.fun_comp Prod.snd)
    have hξO : ContDiffOn ℝ 1 ξ (Ω : Set ℂ) := (hξ.of_le (by simp)).mono (hΩK.trans hKd)
    exact (hWeak a).2 (((hξO.hasWeakFDerivOn_fderiv (μ := volume) (Ω := Ω)).congr_ae
      he₁.symm).congr_ae_deriv he₂.symm)
  have hSpan : Submodule.span ℝ (polygonCore S d F p) ≤ G := Submodule.span_le.2 hCore
  have hv : v.val ∈ G := (Submodule.topologicalClosure_minimal _ hSpan hG) v.property
  exact (((hWeak _).1 hv).congr_ae (hVal v.val)).congr_ae_deriv (hDeriv v.val)

end JainFirst.NativeInterface
