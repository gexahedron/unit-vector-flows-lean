module

public import JainFirst.Pairwise.TrineSpatialGluingCoefficients
public import JainFirst.Pairwise.TrineSpatialIndexHeightNativePair
public import JainFirst.Native.StripAnalysis.StripDirectionalParametrix
public import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
import all JainFirst.Native.StripAnalysis.StripDirectionalGauge
import all JainFirst.Native.StripAnalysis.StripDirectionalParametrix
import all JainFirst.NativeInterface.V2.Application
import all Mathlib.Analysis.Normed.Operator.Fredholm.Open
import all Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Actual directional right inverses for prescribed-height trine strips

The literal physical coefficient operator at weight zero is Fredholm by
the height-gauge calculation. Its scalar directional perturbations remain
Fredholm in an actual positive interval. Surjectivity then follows from
regularity at the original positive weight by the dense directional
conjugation map. The interval is selected after the strip; no uniform
spectral range or small inverse-norm inequality is assumed.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp (Fibre × Fibre × Fibre →L[ℝ] Fibre) ∞ μ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem exists_scalar_fredholm_interval
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L V : E →L[ℝ] F) (hL : L.IsFredholm) :
    ∃ r > (0 : ℝ), ∀ a : ℝ, |a| < r → (L - a • V).IsFredholm := by
  have hA : Continuous (fun a : ℝ ↦ L - a • V) := by fun_prop
  have ht : Tendsto (fun a : ℝ ↦ L - a • V) (𝓝 0) (𝓝 L) := by
    simpa only [zero_smul, sub_zero] using hA.tendsto 0
  have hf : ∀ᶠ a : ℝ in 𝓝 0, (L - a • V).IsFredholm :=
    ht.eventually hL.eventually_nhds
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hf
  exact ⟨r, hr, fun a ha ↦ hBall (by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using ha)⟩

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
local notation "P" => trineSpatialPlanes u.map T (trineSpatialStripEdges u)
local notation "C" => trineSpatialResidualLinearCoefficients u.map D
local notation "b₀" => trineSpatialResidualJetAt u.map T

/-- A positive interval of directional operators, including both closed
endpoints, has genuine bounded right inverses. The coefficient is exactly
the derivative of the original physical strip equation. Its Fredholmness
and the allowed interval are conclusions of the geometric hypotheses. -/
theorem exists_trineSpatial_height_directional_rightInverse
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ (k : Bool × Bool), ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
    (hCert : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap u.map) i)
      (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    {δ : ℝ} (hδ : 0 < δ) (hReg : TrineSpatialRegularity u T δ) :
    ∃ (M : Symbol) (ρ : ℝ), 0 < ρ ∧ ρ ≤ δ ∧
      (∀ᵐ z ∂μ, ∀ q : Fibre × Fibre × Fibre,
        M z q = q.2.1 + (C (b₀ z)).1 q.2.2 + (C (b₀ z)).2 q.1) ∧
      ∀ a : ℝ, |a| ≤ ρ →
        (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).IsFredholm ∧
        ∃ Q : StripLp (E := Fibre) 4 →L[ℝ] StripW1p 0 P 4,
          (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).comp Q =
            ContinuousLinearMap.id ℝ _ := by
  obtain ⟨k, ha, R, _, κ, hκ, hIndex⟩ :=
    exists_trineSpatial_heightPairModelIndex u u T T ε hε hπ hH hRound
      hCert hCert hγ hγ hDecay hDecay
  have hFredModel := (hIndex 0 le_rfl hκ).1
  rw [R.planes_eq_heightImagePlanes] at hFredModel
  have hRnd (out : Bool) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
      (w : TangentSpace I₃ (globalArcEndPoint (k out).1 (k out).2)) :
      D.complexStructure.tangentEndomorphism (t, globalArcEndPoint (k out).1 (k out).2) w =
        triangleProductStructure (globalArcEndPoint (k out).1 (k out).2) w := by
    obtain ⟨_, _, hp, hJ⟩ := hRound (k out)
    exact hJ t (Ioo_subset_Icc_self ht) _ hp w
  obtain ⟨M, hM, hFred, _⟩ := exists_trineSpatial_heightCoefficient_fredholm u T
    ε hH hCert hγ hDecay k ha hRnd R.frame R.smooth R.complex R.plateau hFredModel
  have hOnto := trineSpatial_heightCoefficient_surjective u T hCert hγ hDecay
    (fun out ↦ globalArcEndPoint (k out).1 (k out).2) ha hδ hReg M hM
  have hPrincipal : ∀ᵐ z ∂μ, ∀ v : Fibre, M z (0, v, 0) = v := by
    filter_upwards [hM] with z hz
    intro v
    simpa only [map_zero, add_zero] using hz (0, v, 0)
  let : CompleteSpace (StripW1p 0 P 4) := Submodule.topologicalClosure.completeSpace _
  obtain ⟨r, hr, hSmall⟩ := exists_scalar_fredholm_interval
    (stripJetOperator 0 P 4 M) (stripGrowingValueL 0 P 4) hFred
  let ρ := min δ (r / 2)
  have hρ : 0 < ρ := lt_min hδ (half_pos hr)
  have hρδ : ρ ≤ δ := min_le_left _ _
  refine ⟨M, ρ, hρ, hρδ, hM, fun a haρ ↦ ?_⟩
  have har : |a| < r := (haρ.trans (min_le_right _ _)).trans_lt (half_lt_self hr)
  have hFa : (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).IsFredholm := by
    rw [stripJetOperator_directional_eq_sub]
    exact hSmall a har
  exact ⟨hFa, exists_stripDirectional_rightInverse δ a (haρ.trans hρδ) P 4
    (by norm_num) M hPrincipal hFa hOnto⟩

end JainFirst.Pairwise.TrineAmbient
