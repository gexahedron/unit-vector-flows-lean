module

public import JainFirst.Pairwise.CobordismFixedBoundaryNormedJointSection
public import JainFirst.Native.StripAnalysis.RelativeSardSmalePullback
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.NativeInterface.V2.Strips

/-! Local regular values of the original weighted joint section on its
own completed state carrier. This does not identify all such zeros
with actual smooth native strips or claim their global coverage. -/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "dt" => ((0, 1) : Point)
local instance normedLocalRegularityFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} {u : Strip A input output}
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  {C : CobordismFixedBoundarySpatialSectionData A T δ planes}
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]

local notation "State" => StripW1p δ planes 4
local notation "Range" => StripLp (E := E) 4

local notation "Domain" => State × Λ

namespace CobordismFixedBoundaryNormedJointSection

variable {B : Λ → StripData form} {a₀ : Λ}
variable {paramSection : Λ → StripLp (E := E) 4}
variable {paramDerivative : Λ →L[ℝ] StripLp (E := E) 4}
variable
  {K : Set (ℝ × M)} {margin : ℝ} (J : CobordismFixedBoundaryNormedJointSection u C B a₀ paramSection paramDerivative K margin)

/-- Outside one closed nowhere-dense parameter set, every nearby completed
zero of the same original joint section has an onto state derivative.
The neighborhood is in the original weighted state and parameter norms. -/
theorem exists_localRegularParameters
    (_hFred : C.linearization.IsFredholm) (_hOn : Surjective (C.linearization.coprod paramDerivative)) :
    ∃ V : Set Domain, IsOpen V ∧ ((0 : State), a₀) ∈ V ∧
      V ⊆ (C.S.fullBoundedValue ⁻¹' ball 0 J.radius) ×ˢ univ ∧
      ∃ Bad : Set Λ, IsClosed Bad ∧ IsNowhereDense Bad ∧
        ∀ q : Domain, q ∈ V → J.sectionMap q = 0 → q.2 ∉ Bad →
          Surjective (fderiv ℝ (fun b ↦ J.sectionMap (b,q.2)) q.1) := by
  let S : Set Domain := (C.S.fullBoundedValue ⁻¹' ball 0 J.radius) ×ˢ univ
  let z : Domain := (0,a₀)
  have hzS : z ∈ S := ⟨J.zero_mem_slice,mem_univ _⟩
  have hS : IsOpen S := J.open_slice.prod isOpen_univ
  have hz : J.sectionMap z = (0 : Range) := by
    change J.sectionMap (0,a₀) = 0
    rw [J.state_reference 0 J.zero_mem_slice,
      CobordismFixedBoundarySpatialSectionData.sectionMap, SpatialStripTube.spatialSection_zero]
  let w : {q : Domain | J.sectionMap q = 0} := ⟨z,hz⟩
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : CompleteSpace State := Submodule.topologicalClosure.completeSpace _
  have hCont : ContDiffAt ℝ ∞ J.sectionMap z := J.joint_smooth.contDiffAt (hS.mem_nhds hzS)
  have hD : fderiv ℝ J.sectionMap z = C.linearization.coprod paramDerivative := J.joint_derivative.fderiv
  have hF : ((fderiv ℝ J.sectionMap z).comp (ContinuousLinearMap.inl ℝ State Λ)).IsFredholm := by
    rw [hD, ContinuousLinearMap.coprod_comp_inl]
    exact _hFred
  obtain ⟨Q,hQ,Bad,hBad,hTest⟩ :=
    exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl w hCont hF (hD.symm ▸ _hOn) (by simp)
  have hQ' : Q ∈ Filter.comap (Subtype.val : {q : Domain | J.sectionMap q = 0} → Domain) (𝓝 z) := by
    rw [nhds_subtype_eq_comap] at hQ
    exact hQ
  obtain ⟨U,hU,hUQ⟩ := Filter.mem_comap.1 hQ'
  obtain ⟨N,hNU,hN,hzN⟩ := _root_.mem_nhds_iff.1 hU
  refine ⟨N ∩ S,hN.inter hS,⟨hzN,hzS⟩,inter_subset_right,closure Bad,isClosed_closure,
    hBad.closure,?_⟩
  intro q hq hZero hAvoid
  let wq : {q : Domain | J.sectionMap q = 0} := ⟨q,hZero⟩
  have hh : wq ∈ Q := hUQ (hNU hq.1)
  have hDiff : DifferentiableAt ℝ J.sectionMap q :=
    (J.joint_smooth.contDiffAt (hS.mem_nhds hq.2)).differentiableAt (by simp)
  rw [JainFirst.fderiv_fixedParameter hDiff]
  by_contra hn
  exact hAvoid (subset_closure (hTest wq hh hn))

/-- A nearby actual solution that has its original smooth state
representative is regular in that same weighted slice outside the same
local exceptional set. This does not assume a replacement state map. -/
theorem exists_localRegularParameters_on_representedStrips
    (_hFred : C.linearization.IsFredholm) (_hOn : Surjective (C.linearization.coprod paramDerivative)) :
    ∃ V : Set Domain, IsOpen V ∧ ((0 : State), a₀) ∈ V ∧
      ∃ Bad : Set Λ, IsClosed Bad ∧ IsNowhereDense Bad ∧
        ∀ q : Domain, q ∈ V → q.2 ∉ Bad →
        ∀ ξ : Point → E, ContDiffOn ℝ ∞ ξ closedStrip →
          ((q.1.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ) →
          (∀ z ∈ openStrip, stripResidual (B q.2) (C.S.map q.1) z = 0) →
          Surjective (fderiv ℝ (fun b ↦ J.sectionMap (b,q.2)) q.1) := by
  obtain ⟨V,hV,h₀,hVS,Bad,hBc,hBd,hRegular⟩ := J.exists_localRegularParameters _hFred _hOn
  refine ⟨V,hV,h₀,Bad,hBc,hBd,?_⟩
  intro q hq hGood ξ hξ hjet hNative
  apply hRegular q hq _ hGood
  apply Lp.ext
  filter_upwards [J.actual_smooth_residual q.1 (hVS hq).1 ξ hξ hjet q.2,
    Lp.coeFn_zero E 4 μ, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hqz hZero hz
  rw [hqz,hNative z hz,map_zero,smul_zero,hZero]
  rfl

end CobordismFixedBoundaryNormedJointSection

end JainFirst.Pairwise
