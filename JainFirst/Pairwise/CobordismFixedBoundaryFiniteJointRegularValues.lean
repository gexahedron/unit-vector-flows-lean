module

public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointParameterProjection
public import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import all JainFirst.NativeInterface.V2.StripSpaces

/-!
# Regular parameter values of one actual fixed-boundary weighted zero chart

The local parameter map is the literal projection of the original
section's zero set. Its critical values are exactly the parameters with a
non-surjective state derivative at an actual zero in this chart
neighborhood. Finite-dimensional Morse--Sard makes this exceptional set Haar
null, without a second-countability hypothesis on the ambient weighted
state space or any global claim about perturbation selection.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory MeasureTheory.Measure Metric Set TauCeti
  TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 100000

namespace CobordismFixedBoundaryFiniteJointZeroChart

variable {X P Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : X × P → Y} {D : X × P →L[ℝ] Y} {U : Set (X × P)} {hzero : f 0 = 0}
  (Z : CobordismFixedBoundaryFiniteJointZeroChart f D U hzero)

/-- Values of the original parameter projection at critical coordinates in
the verified open part of the actual zero chart. -/
def criticalValues : Set P :=
  Z.parameterProjection '' (Z.tangentTarget ∩ {k | ¬ Surjective (fderiv ℝ Z.parameterProjection k)})

/-- Sard is applied to the single actual smooth chart, not to the
nonlinear map on the infinite-dimensional weighted ambient space. -/
theorem measure_criticalValues_eq_zero [FiniteDimensional ℝ D.ker]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [IsAddHaarMeasure μ] : μ Z.criticalValues = 0 := by
  exact TauCeti.addHaar_image_criticalPoints_eq_zero (U := Z.tangentTarget)
    (f := Z.parameterProjection) (n := ∞) μ
    (fun _ hk ↦ Z.parameterProjection_smooth.contDiffAt
      (Z.chart.open_target.mem_nhds hk.1)) (by simp)

end CobordismFixedBoundaryFiniteJointZeroChart

open Floer NativeInterface.V2

local instance finiteJointRegularValuesFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
  {n : ℕ}

local notation "State" => StripW1p δ planes 4
local notation "Raw" => StripLp (E := E) 4
local notation "Domain" => (State × (Fin n → ℝ))

local instance finiteJointRegularValuesModelComplete : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E
local instance finiteJointRegularValuesStateComplete : CompleteSpace State :=
  Submodule.topologicalClosure.completeSpace _

namespace CobordismFixedBoundaryFiniteJointSection

variable {B : (Fin n → ℝ) → StripData form} {P : (Fin n → ℝ) → StripLp (E := E) 4}
  {L : (Fin n → ℝ) →L[ℝ] StripLp (E := E) 4} {K : Set (ℝ × M)} {margin : ℝ}
  (J : CobordismFixedBoundaryFiniteJointSection u C B P L K margin)

/-- A bad parameter has an actual zero with non-surjective state
derivative in the indicated original weighted region. -/
def exceptionalParameters (V : Set Domain) : Set (Fin n → ℝ) :=
  {p | ∃ b : State, (b,p) ∈ V ∧ J.sectionMap (b,p) = 0 ∧
    ¬ Surjective (J.actualStateDerivative (b,p))}

/-- In the actual finite-joint zero chart the tangent model at each
coordinate is linearly isomorphic to the kernel of the actual joint
linearization there. The coordinate derivative of the parameter
projection is exactly the physical parameter component under that
identification. -/
theorem exists_actual_parameterProjection_derivative
    {V : Set Domain}
    (Z : CobordismFixedBoundaryFiniteJointZeroChart J.sectionMap (C.linearization.coprod L)
      V J.sectionMap_zero)
    [FiniteDimensional ℝ (C.linearization.coprod L).ker]
    (hV : V ⊆ J.jointRegion)
    (hReg : ∀ q ∈ V, (J.actualJointDerivative q).IsFredholm ∧
      Surjective (J.actualJointDerivative q) ∧
      (J.actualJointDerivative q).index = C.linearization.index + (n : ℤ))
    (hDim : (Module.finrank ℝ (C.linearization.coprod L).ker : ℤ) =
      C.linearization.index + (n : ℤ))
    {k : (C.linearization.coprod L).ker} (hk : k ∈ Z.tangentTarget) :
    let q := Z.ambientInverse k
    let A₁ := J.actualStateDerivative q
    let A₂ := J.actualParameterDerivative q
    ∃ e : (C.linearization.coprod L).ker ≃L[ℝ] (A₁.coprod A₂).ker,
      (∀ v, ((e v : (A₁.coprod A₂).ker) : Domain) = fderiv ℝ Z.ambientInverse k v) ∧
      HasFDerivAt Z.parameterProjection ((A₁.parameterProj A₂).comp e.toContinuousLinearMap) k ∧
      (Surjective (fderiv ℝ Z.parameterProjection k) ↔ Surjective A₁) := by
  let q := Z.ambientInverse k
  let A₀ := J.actualJointDerivative q
  let A₁ := J.actualStateDerivative q
  let A₂ := J.actualParameterDerivative q
  have hq : q ∈ V := Z.ambientInverse_mem k hk.1
  obtain ⟨hFred,hOn,hIndex⟩ := hReg q hq
  have hq' : q ∈ J.jointRegion := hV hq
  have hBase : HasFDerivAt J.sectionMap A₀ q := (J.hasStrictFDerivAt_section q hq').hasFDerivAt
  have hS : A₁ = A₀.comp (ContinuousLinearMap.inl ℝ State (Fin n → ℝ)) :=
    (J.hasFDerivAt_stateSlice q hq').unique
      (hBase.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2))
  have hP : A₂ = A₀.comp (ContinuousLinearMap.inr ℝ State (Fin n → ℝ)) :=
    (J.hasFDerivAt_parameterSlice q hq').unique
      (hBase.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2))
  have hCop : A₁.coprod A₂ = A₀ := by
    rw [hS, hP, ContinuousLinearMap.coprod_comp_inl_inr]
  have hFred' : (A₁.coprod A₂).IsFredholm := hCop.symm ▸ hFred
  let _ : FiniteDimensional ℝ (A₁.coprod A₂).ker := hFred'.finite_ker
  have hOn' : Surjective (A₁.coprod A₂) := hCop.symm ▸ hOn
  have hI : (A₁.coprod A₂).index = C.linearization.index + (n : ℤ) := hCop.symm ▸ hIndex
  have hd : (Module.finrank ℝ (A₁.coprod A₂).ker : ℤ) = C.linearization.index + (n : ℤ) :=
    ((A₁.coprod A₂).index_of_surjective hOn').symm.trans hI
  have hDer : HasFDerivAt J.sectionMap (A₁.coprod A₂) q :=
    hCop.symm ▸ hBase
  have hEqDim : Module.finrank ℝ (C.linearization.coprod L).ker =
      Module.finrank ℝ (A₁.coprod A₂).ker := by
    exact_mod_cast (hDim.trans hd.symm)
  exact Z.exists_parameterProjection_derivative hk hDer hOn' hEqDim

/-- All exceptional parameters in the selected original ambient
neighborhood are precisely the critical values of its one zero chart. -/
theorem exceptionalParameters_eq_criticalValues {V U : Set Domain}
    (Z : CobordismFixedBoundaryFiniteJointZeroChart J.sectionMap (C.linearization.coprod L)
      V J.sectionMap_zero)
    (hU : Subtype.val ⁻¹' U = Z.chart.symm '' Z.tangentTarget)
    (hCriterion : ∀ k ∈ Z.tangentTarget,
      Surjective (fderiv ℝ Z.parameterProjection k) ↔
        Surjective (J.actualStateDerivative (Z.ambientInverse k))) :
    J.exceptionalParameters U = Z.criticalValues := by
  ext p
  constructor
  · rintro ⟨b,hb,hzero,hbad⟩
    let z : ↥{q | J.sectionMap q = 0} := ⟨(b,p),hzero⟩
    have hz : z ∈ Z.chart.symm '' Z.tangentTarget := by
      rw [← hU]
      exact hb
    obtain ⟨k,hk,heq⟩ := hz
    have he : Z.ambientInverse k = (b,p) := congrArg Subtype.val heq
    refine ⟨k, ⟨hk,fun hs ↦ hbad ?_⟩, congrArg Prod.snd he⟩
    simpa only [he] using (hCriterion k hk).1 hs
  · rintro ⟨k,⟨hk,hbad⟩,hp⟩
    let q := Z.ambientInverse k
    have hq : (q.1,p) = q := Prod.ext rfl hp.symm
    have hqU : q ∈ U := by
      change Z.chart.symm k ∈ Subtype.val ⁻¹' U
      rw [hU]
      exact ⟨k,hk,rfl⟩
    have hq₀ : J.sectionMap q = 0 := (Z.chart.symm k).property
    refine ⟨q.1, ?_, ?_, ?_⟩
    · rw [hq]
      exact hqU
    · rw [hq]
      exact hq₀
    · rw [hq]
      exact fun hs ↦ hbad ((hCriterion k hk).2 hs)

/-- For one actual, already supported finite family whose joint
linearization is onto at the reference strip, there is an original
weighted neighborhood in which almost every parameter is regular at
every zero. The exceptional set is the exact critical value image of the
same finite-dimensional chart; no other solutions or family are used. -/
theorem exists_actual_localRegularValues
    (μ : Measure (Fin n → ℝ)) [IsAddHaarMeasure μ]
    (hFred : C.linearization.IsFredholm) (hOn : Surjective (C.linearization.coprod L)) :
    ∃ V : Set Domain, V ⊆ J.jointRegion ∧
      ∃ (Z : CobordismFixedBoundaryFiniteJointZeroChart J.sectionMap
        (C.linearization.coprod L) V J.sectionMap_zero) (U : Set Domain),
      IsOpen U ∧ (0 : Domain) ∈ U ∧ U ⊆ V ∧
      Subtype.val ⁻¹' U = Z.chart.symm '' Z.tangentTarget ∧
      (∀ k ∈ Z.tangentTarget, Surjective (fderiv ℝ Z.parameterProjection k) ↔
        Surjective (J.actualStateDerivative (Z.ambientInverse k))) ∧
      J.exceptionalParameters U = Z.criticalValues ∧ μ (J.exceptionalParameters U) = 0 ∧
      ∀ᵐ p ∂μ, ∀ b : State, (b,p) ∈ U → J.sectionMap (b,p) = 0 →
        Surjective (J.actualStateDerivative (b,p)) := by
  obtain ⟨V,_,_,hV,hReg,hFin,hDim,⟨Z⟩⟩ := J.exists_actual_regularZeroChart hFred hOn
  let _ : FiniteDimensional ℝ (C.linearization.coprod L).ker := hFin
  obtain ⟨U,hU,hU₀,hUV,hDomain⟩ := Z.exists_ambient_tangentNeighborhood
  have hCriterion (k : (C.linearization.coprod L).ker) (hk : k ∈ Z.tangentTarget) :
      Surjective (fderiv ℝ Z.parameterProjection k) ↔
        Surjective (J.actualStateDerivative (Z.ambientInverse k)) := by
    obtain ⟨_,_,_,h⟩ := J.exists_actual_parameterProjection_derivative Z hV
      (fun q hq ↦ ⟨(hReg q hq).1,(hReg q hq).2.1,(hReg q hq).2.2.1⟩) hDim hk
    exact h
  have hMatch := J.exceptionalParameters_eq_criticalValues Z hDomain hCriterion
  have hNull : μ (J.exceptionalParameters U) = 0 := by
    rw [hMatch]
    exact Z.measure_criticalValues_eq_zero μ
  refine ⟨V,hV,Z,U,hU,hU₀,hUV,hDomain,hCriterion,hMatch,hNull,ae_iff.2 ?_⟩
  refine measure_mono_null ?_ hNull
  intro p hp
  by_contra hn
  apply hp
  intro b hb hzero
  by_contra hs
  exact hn ⟨b,hb,hzero,hs⟩

end CobordismFixedBoundaryFiniteJointSection

end JainFirst.Pairwise
