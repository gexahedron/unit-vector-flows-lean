module

public import JainFirst.Floer.GraphDiscPiTube
public import JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.GraphDiscPiTube
import all JainFirst.Floer.GraphDiscPiDomain
import all JainFirst.Floer.RoundDiscProductSection
import TauCeti.Geometry.Manifold.MFDeriv.Pi

/-!
# Nonlinear CR sections on the whole finite graph completion

Both the source splitting and the target assembly are literal maps on
the original completed functions.  The assembled residual is identified
with the actual manifold Cauchy--Riemann expression, in the product of
the given physical frames.  No product-section existence is assumed.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {ι E : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

section Lp

variable {α : Type} [MeasurableSpace α] (ν : Measure α)

/-- Insert each actual factor Lp function in its own coordinate and sum. -/
def graphDiscPiLpJoinL : (ι → Lp E p ν) →L[ℝ] Lp (ι → E) p ν :=
  ∑ i, ((ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i).compLpL p ν).comp
    (ContinuousLinearMap.proj i)

/-- The assembled Lp representative is the literal finite family a.e. -/
theorem graphDiscPiLpJoinL_ae (v : ι → Lp E p ν) :
    graphDiscPiLpJoinL (ι := ι) (E := E) (p := p) ν v =ᵐ[ν] fun z i ↦ v i z := by
  let a (i : ι) := (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i).compLpL p ν (v i)
  have ha (i : ι) : a i =ᵐ[ν] fun z ↦
      (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i) (v i z) :=
    (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i).coeFn_compLpL (v i)
  simp only [graphDiscPiLpJoinL, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  change (∑ i, a i : Lp (ι → E) p ν) =ᵐ[ν] _
  filter_upwards [Lp.coeFn_finsetSum Finset.univ a, Filter.eventually_all.2 ha] with z hz hi
  rw [hz]
  funext j
  simp only [Finset.sum_apply, hi]
  simp

/-- Read every coordinate of the same original Lp target. -/
def graphDiscPiLpSplitL : Lp (ι → E) p ν →L[ℝ] ι → Lp E p ν :=
  ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj i).compLpL p ν

omit [DecidableEq ι] in
theorem graphDiscPiLpSplitL_ae (v : Lp (ι → E) p ν) (i : ι) :
    graphDiscPiLpSplitL (ι := ι) (E := E) (p := p) ν v i =ᵐ[ν] fun z ↦ v z i :=
  (ContinuousLinearMap.proj i : (ι → E) →L[ℝ] E).coeFn_compLpL v

/-- The actual Lp target and its finite coordinate readers are inverse. -/
def graphDiscPiLpEquiv : Lp (ι → E) p ν ≃L[ℝ] ι → Lp E p ν :=
  ContinuousLinearEquiv.equivOfInverse (graphDiscPiLpSplitL (ι := ι) (E := E) (p := p) ν) (graphDiscPiLpJoinL (ι := ι) (E := E) (p := p) ν)
    (by
      intro v
      apply Lp.ext
      filter_upwards [graphDiscPiLpJoinL_ae ν (graphDiscPiLpSplitL (ι := ι) (E := E) (p := p) ν v),
        Filter.eventually_all.2 (graphDiscPiLpSplitL_ae ν v)] with z hz hi
      rw [hz]
      exact funext hi)
    (by
      intro v
      funext i
      apply Lp.ext
      filter_upwards [graphDiscPiLpSplitL_ae ν (graphDiscPiLpJoinL (ι := ι) (E := E) (p := p) ν v) i,
        graphDiscPiLpJoinL_ae ν v] with z hz hv
      rw [hz, hv])

end Lp

variable (P : ι → ℂ → Submodule ℝ E)

local notation "G" => graphDiscPiDomainEquiv (p := p) P

/-- The nonlinear finite-product section on the original raw-jet closure. -/
def graphDiscPiResidual (f : (i : ι) → W(P i) → Lp E p μ) :
    W(graphDiscPiPlanes P) → Lp (ι → E) p μ :=
  fun x ↦ graphDiscPiLpJoinL (ι := ι) (E := E) (p := p) μ (fun i ↦ f i (G x i))

theorem graphDiscPiResidual_ae (f : (i : ι) → W(P i) → Lp E p μ)
    (x : W(graphDiscPiPlanes P)) :
    graphDiscPiResidual P f x =ᵐ[μ] fun z i ↦ f i (G x i) z :=
  graphDiscPiLpJoinL_ae μ _

theorem graphDiscPiResidual_zero (f : (i : ι) → W(P i) → Lp E p μ)
    (h0 : ∀ i, f i 0 = 0) : graphDiscPiResidual P f 0 = 0 := by
  unfold graphDiscPiResidual
  simp only [(G).map_zero, Pi.zero_apply, h0]
  exact (graphDiscPiLpJoinL (ι := ι) (E := E) (p := p) μ).map_zero

/-- Smoothness is obtained from the constructed source readers and target
sum, on any actual neighbourhood retained by the finite product tube. -/
theorem graphDiscPiResidual_contDiffOn {s : (i : ι) → Set W(P i)}
    {U : Set W(graphDiscPiPlanes P)} {f : (i : ι) → W(P i) → Lp E p μ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (s i))
    (hU : ∀ x ∈ U, ∀ i, G x i ∈ s i) :
    ContDiffOn ℝ ∞ (graphDiscPiResidual P f) U := by
  apply (graphDiscPiLpJoinL (ι := ι) (E := E) (p := p) μ).contDiff.comp_contDiffOn
  apply contDiffOn_pi.2
  intro i
  exact (hf i).comp
    (((ContinuousLinearMap.proj i).comp (G).toContinuousLinearMap).contDiff.contDiffOn)
    (fun x hx ↦ hU x hx i)

section Physical

variable {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]

local notation "Iπ" => ModelWithCorners.pi (fun _ : ι ↦ I)

/-- The genuine tangent frame of the indexed manifold, obtained from the
given factor frames through the model casts and the finite Pi equivalence. -/
def graphDiscPiFrame (u : ℂ → ι → M)
    (b : ∀ i z, TangentSpace I (u z i) ≃L[ℝ] E) (z : ℂ) :
    TangentSpace Iπ (u z) ≃L[ℝ] (ι → E) :=
  (tangentSpaceCastModel Iπ _).trans
    (ContinuousLinearEquiv.piCongrRight fun i ↦
      (tangentSpaceCastModel I (u z i)).symm.trans (b i z))

omit [DecidableEq ι] in
@[simp] theorem graphDiscPiFrame_apply (u : ℂ → ι → M)
    (b : ∀ i z, TangentSpace I (u z i) ≃L[ℝ] E) (z : ℂ)
    (v : TangentSpace Iπ (u z)) (i : ι) :
    graphDiscPiFrame u b z v i = b i z (v i) := rfl

omit [DecidableEq ι] in
/-- The within-disc derivative is read componentwise on the full-measure
open disc, using the true manifold Pi derivative. -/
theorem graphDiscPi_mfderivWithin_component (u : ℂ → ι → M) {z : ℂ}
    (hz : z ∈ openDisc)
    (hu : ∀ i, MDifferentiableAt 𝓘(ℝ, ℂ) I (fun w ↦ u w i) z)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) (i : ι) :
    mfderivWithin 𝓘(ℝ, ℂ) Iπ u closedDisc z v i =
      mfderivWithin 𝓘(ℝ, ℂ) I (fun w ↦ u w i) closedDisc z v := by
  have hn : closedDisc ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  simp only [mfderivWithin_of_mem_nhds hn]
  rw [TauCeti.mfderiv_pi hu]
  rfl

variable [IsManifold I ∞ M]

omit [DecidableEq ι] in
/-- Coordinatewise action of an actual product almost complex structure
implies equality with the literal manifold CR expression in the assembled
frame.  This is a calculation of that expression, not a section hypothesis. -/
theorem graphDiscPi_physicalResidual
    (A : ι → SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure Iπ (ι → M))
    (hJ : ∀ (y : ι → M) (v : TangentSpace Iπ y) i, J y v i = A i (y i) (v i))
    (u : ℂ → ι → M) (b : ∀ i z, TangentSpace I (u z i) ≃L[ℝ] E)
    {z : ℂ} (hz : z ∈ openDisc)
    (hu : ∀ i, MDifferentiableAt 𝓘(ℝ, ℂ) I (fun w ↦ u w i) z) :
    roundDiscPhysicalResidual u z (graphDiscPiFrame u b z) J =
      fun i ↦ roundDiscPhysicalResidual (fun w ↦ u w i) z (b i z) (A i) := by
  funext i
  let ν := (tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm
  let X : ι → E := mfderivWithin 𝓘(ℝ, ℂ) Iπ u closedDisc z (ν Complex.I)
  let Y : ι → E := mfderivWithin 𝓘(ℝ, ℂ) Iπ u closedDisc z (ν 1)
  let Z : ι → E := J (u z) Y
  change b i z (X i - Z i : E) = _
  have hZ : Z i = (A i (u z i) (Y i) : E) := hJ (u z) Y i
  have hX := graphDiscPi_mfderivWithin_component u hz hu (ν Complex.I) i
  have hY := graphDiscPi_mfderivWithin_component u hz hu (ν 1) i
  change X i = _ at hX
  change Y i = _ at hY
  rw [hZ, hX, hY, roundDiscPhysicalResidual]

/-- Every factor's physical AE equality yields the genuine physical
section of the entire original graph source with the same maps and frames. -/
theorem graphDiscPiResidual_ae_physical
    (A : ι → SmoothAlmostComplexStructure I M)
    (J : SmoothAlmostComplexStructure Iπ (ι → M))
    (hJ : ∀ (y : ι → M) (v : TangentSpace Iπ y) i, J y v i = A i (y i) (v i))
    (m : (i : ι) → W(P i) → ℂ → M)
    (b : ∀ i x z, TangentSpace I (m i x z) ≃L[ℝ] E)
    (f : (i : ι) → W(P i) → Lp E p μ) (x : W(graphDiscPiPlanes P))
    (hm : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (m i (G x i)) closedDisc)
    (hf : ∀ i, f i (G x i) =ᵐ[μ] fun z ↦
      roundDiscPhysicalResidual (m i (G x i)) z (b i (G x i) z) (A i)) :
    graphDiscPiResidual P f x =ᵐ[μ] fun z ↦
      roundDiscPhysicalResidual (graphDiscPiMap m x) z
        (graphDiscPiFrame (graphDiscPiMap m x) (fun i ↦ b i (G x i)) z) J := by
  have ho : ∀ᵐ z ∂μ, z ∈ openDisc := by
    unfold surfaceMeasure
    exact ae_restrict_mem isOpen_ball.measurableSet
  filter_upwards [graphDiscPiResidual_ae P f x, Filter.eventually_all.2 hf, ho]
    with z hz hi ho
  rw [hz, graphDiscPi_physicalResidual A J hJ _ _ ho]
  · exact funext fun i ↦ hi i
  · intro i
    exact ((hm i).contMDiffAt
      (mem_of_superset (isOpen_ball.mem_nhds ho) ball_subset_closedBall)).mdifferentiableAt (by simp)

end Physical

end JainFirst.NativeInterface.V2
