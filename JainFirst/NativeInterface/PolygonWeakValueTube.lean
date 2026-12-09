module

public import JainFirst.NativeInterface.PolygonWeakJet
public import JainFirst.NativeInterface.PolygonValueTube
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! The actual continuous polygon displacement represents the same local
weak field as the literal completed raw jet. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {n : ℕ} {d : Domain n} {S : SobolevData} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Fin (n + 1) → ℂ → Submodule ℝ E}
  (T : PolygonValueTube (I := I) (M := M) d S F p)

local notation "W" => PolygonW1p S d F p
local notation "Jet" => (E × E × E)
local notation "EulerJet" => (E × (ℂ →L[ℝ] E))

omit [CompleteSpace E] in
/-- On every compact physical window, both the native value reader and the
reconstructed Euclidean first jet give the same actual value in (L^p). -/
theorem valueAt_ae_window (hS : S.Valid d) (Ω : Opens ℂ)
    (hΩ : (Ω : Set ℂ) ⊆ Floer.openDisc) {K : Set ℂ} (hK : IsCompact K)
    (hKd : K ⊆ d.surface) (hΩK : (Ω : Set ℂ) ⊆ K) (v : W) :
    T.valueAt v =ᵐ[volume.restrict Ω] fun w ↦
      (polygonEuclideanJetCoefficient S w (v.val w)).1 := by
  let ν := (volume : Measure ℂ).restrict Ω
  let μ : Measure Ω := (volume : Measure ℂ).comap (Subtype.val : Ω → ℂ)
  have hm : MeasurableSet (Ω : Set ℂ) := Ω.isOpen.measurableSet
  have hme : MeasurableEmbedding (Subtype.val : Ω → ℂ) := MeasurableEmbedding.subtype_coe hm
  let : IsFiniteMeasure μ := ⟨by
    rw [show μ univ = (volume : Measure ℂ) (Ω : Set ℂ) by
      rw [Measure.comap_apply _ hme.injective (fun _ h ↦ hme.measurableSet_image.2 h) _ MeasurableSet.univ,
        image_univ, Subtype.range_coe]]
    exact (measure_mono hΩK).trans_lt (hK.measure_lt_top (μ := (volume : Measure ℂ)))⟩
  let γ : C(Ω, d.surface) := ⟨Set.inclusion (hΩK.trans hKd), continuous_inclusion _⟩
  let R : (d.surface →ᵇ E) →L[ℝ] (Ω →ᵇ E) :=
    { toFun := fun f ↦ f.compContinuous γ
      map_add' := fun a b ↦ by ext w; rfl
      map_smul' := fun r a ↦ by ext w; rfl
      cont := BoundedContinuousFunction.continuous_compContinuous γ }
  let L : Lp E p ν ≃ₗᵢ[ℝ] Lp E p μ := Lp.comapSubtypeEquivₗᵢ ℝ volume hm
  let A := (BoundedContinuousFunction.toLp p μ ℝ).comp (R.comp T.read)
  let globalValue := L.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp A
  have hGV (a : W) : globalValue a =ᵐ[ν] T.valueAt a := by
    apply (ae_restrict_iff_subtype hm).2
    have he := Lp.coeFn_comapSubtypeEquivₗᵢ (𝕜 := ℝ) hm (globalValue a)
    change L (L.symm (A a)) =ᵐ[μ] fun z : Ω ↦ globalValue a z.val at he
    rw [LinearIsometryEquiv.apply_symm_apply] at he
    have hA := BoundedContinuousFunction.coeFn_toLp p μ ℝ (R (T.read a))
    exact he.symm.trans (hA.trans (ae_of_all _ fun z ↦
      (T.valueAt_eq (hKd (hΩK z.property)) a).symm))
  obtain ⟨J, hJ⟩ := exists_polygonWindowRawJet (V := E) (p := p) hS Ω hΩ hK hKd hΩK
  let V₀ := ContinuousLinearMap.fst ℝ E (ℂ →L[ℝ] E)
  let rawValue := (V₀.compLpL p ν).comp (J.comp (W).subtypeL)
  have hRV (a : W) : rawValue a =ᵐ[ν] fun w ↦
      (polygonEuclideanJetCoefficient S w (a.val w)).1 := by
    filter_upwards [V₀.coeFn_compLpL (J a.val), hJ a.val] with w hw hz
    change (V₀.compLpL p ν (J a.val)) w = _
    rw [hw, hz]
    rfl
  let eqs : Set W := {a | globalValue a = rawValue a}
  have hClosed : IsClosed eqs := isClosed_eq globalValue.continuous rawValue.continuous
  have hdense := denseRange_polygonRepresentedInclusion S d F p
  have hEq : range (polygonRepresentedInclusion S d F p) ⊆ eqs := by
    rintro _ ⟨a, rfl⟩
    rcases a.property with ⟨hξ, hRaw⟩
    let b := a.val.2
    change globalValue b = rawValue b
    apply Lp.ext
    have hAC := polygonWindowVolume_absolutelyContinuous hS Ω hΩ
    filter_upwards [hGV b, hRV b, hAC.ae_eq hRaw, ae_restrict_mem hm]
      with w hv hr hj hw
    let hws := hKd (hΩK hw)
    rw [hv, hr, T.valueAt_eq hws, T.read_realizes _ _ hξ hRaw ⟨w, hws⟩, hj,
      polygonEuclideanJetCoefficient_weightedJet hS a.val.1 hws]
  have he : v ∈ eqs := closure_minimal hEq hClosed (hdense v)
  exact (hGV v).symm.trans ((show globalValue v = rawValue v from he) ▸ hRV v)

/-- Every completed state, including a nonsmooth zero, has its genuine
weak physical derivative on the original punctured surface. -/
theorem valueAt_hasWeakFDeriv_window (hS : S.Valid d) (Ω : Opens ℂ)
    (hΩ : (Ω : Set ℂ) ⊆ Floer.openDisc) {K : Set ℂ} (hK : IsCompact K)
    (hKd : K ⊆ d.surface) (hΩK : (Ω : Set ℂ) ⊆ K) (v : W) :
    HasWeakFDerivOn volume Ω (T.valueAt v)
      (fun w ↦ (polygonEuclideanJetCoefficient S w (v.val w)).2) :=
  (polygonW1p_hasWeakFDeriv_window hS Ω hΩ hK hKd hΩK v).congr_ae
    (T.valueAt_ae_window hS Ω hΩ hK hKd hΩK v).symm

end JainFirst.NativeInterface.PolygonValueTube
