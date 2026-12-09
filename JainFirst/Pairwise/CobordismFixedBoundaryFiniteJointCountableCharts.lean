module

public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointNearbyDerivative
public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointRegularAt
public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointSeparable
import Mathlib.LinearAlgebra.Isomorphisms
import all JainFirst.NativeInterface.V2.StripSpaces

/-!
# Countably many original regular charts for one finite compatible family

The one original joint equation is unchanged at every centre. Its open
onto-Fredholm region is intrinsic to its actual derivative, and its
literal zeros there are covered by countably many original
implicit-function charts. The exceptional set is one countable union in
the same finite parameter space, not a union across different families.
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

/-- Inclusion of the state slice has finite cokernel equal to the one
finite parameter space, with the original product topology. -/
private theorem fixedBoundary_finiteJoint_inl_isFredholm
    {X P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    (ContinuousLinearMap.inl ℝ X P).IsFredholm := by
  let _ : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  let l := ContinuousLinearMap.inl ℝ X P
  let r := ContinuousLinearMap.snd ℝ X P
  have hRange : l.range = r.ker := by
    simpa only [l,r,ContinuousLinearMap.coe_inl,ContinuousLinearMap.coe_snd] using
      LinearMap.range_inl ℝ X P
  have hSur : Surjective (LinearMap.snd ℝ X P) := LinearMap.snd_surjective
  let _ : FiniteDimensional ℝ ((X × P) ⧸ l.range) := by
    have H : FiniteDimensional ℝ ((X × P) ⧸ (LinearMap.snd ℝ X P).ker) :=
      ((LinearMap.snd ℝ X P).quotKerEquivOfSurjective hSur).symm.finiteDimensional
    rw [hRange]
    simpa only [r,ContinuousLinearMap.coe_snd] using H
  have hi : Injective l := by
    intro x y heq
    simpa only [l,ContinuousLinearMap.inl_apply] using congrArg Prod.fst heq
  have hc : IsClosed (l.range : Set (X × P)) := by
    rw [hRange]
    exact r.isClosed_ker
  exact ContinuousLinearMap.IsFredholm.of_injective hi hc

open Floer NativeInterface.V2

local instance finiteJointCountableChartsFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

local instance finiteJointCountableChartsModelComplete : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E
local instance finiteJointCountableChartsStateComplete : CompleteSpace State :=
  Submodule.topologicalClosure.completeSpace _

namespace CobordismFixedBoundaryFiniteJointSection

variable {B : (Fin n → ℝ) → StripData form} {P : (Fin n → ℝ) → StripLp (E := E) 4}
  {L : (Fin n → ℝ) →L[ℝ] StripLp (E := E) 4} {K : Set (ℝ × M)} {margin : ℝ}
  (J : CobordismFixedBoundaryFiniteJointSection u C B P L K margin)

/-- The entire onto-Fredholm locus of this fixed actual joint derivative
within the region where the original weighted equation is smooth. -/
@[expose] def jointRegularRegion : Set Domain :=
  {q | q ∈ J.jointRegion ∧ (J.actualJointDerivative q).IsFredholm ∧
    Surjective (J.actualJointDerivative q)}

/-- The exact zero subset inside the actual joint-regular region. -/
@[expose] def jointRegularZeroSet : Set Domain :=
  {q | q ∈ J.jointRegularRegion ∧ J.sectionMap q = 0}

theorem isOpen_jointRegularRegion : IsOpen J.jointRegularRegion := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  let D := J.actualJointDerivative q
  have hF : D.IsFredholm := hq.2.1
  have hf : HasStrictFDerivAt J.sectionMap D q := J.hasStrictFDerivAt_section q hq.1
  let hr : D.range = ⊤ := LinearMap.range_eq_top.2 hq.2.2
  let hk : D.ker.ClosedComplemented := hF.closedComplemented_ker
  let Θ := hf.implicitCoordSource hr hk
  let G : Set (Domain →L[ℝ] Raw) := {Q | Q.IsFredholm ∧ Q.index = D.index}
  let N := J.jointRegion ∩ J.actualJointDerivative ⁻¹' G
  have hN : IsOpen N :=
    J.actualJointDerivative_smooth.continuousOn.isOpen_inter_preimage J.isOpen_jointRegion
      (isOpen_setOf_isFredholm_index_eq D.index)
  refine mem_nhds_iff.2 ⟨N ∩ Θ, ?_,
    hN.inter (hf.isOpen_implicitCoordSource hr hk),
    ⟨⟨hq.1,hF,rfl⟩,hf.mem_implicitCoordSource hr hk⟩⟩
  intro p hp
  have hpR : p ∈ J.jointRegion := hp.1.1
  exact ⟨hpR,hp.1.2.1,hf.surjective_of_mem_implicitCoordSource hr hk hp.2
    (J.hasStrictFDerivAt_section p hpR).hasFDerivAt⟩

/-- The state slice derivative is the literal state restriction of this
same joint Fréchet derivative at all verified points. -/
theorem actualStateDerivative_eq_comp_fderiv (q : Domain) (hq : q ∈ J.jointRegion) :
    J.actualStateDerivative q = (fderiv ℝ J.sectionMap q).comp
      (ContinuousLinearMap.inl ℝ State (Fin n → ℝ)) := by
  have hF : HasFDerivAt J.sectionMap (fderiv ℝ J.sectionMap q) q :=
    ((J.contDiffAt_section q hq).differentiableAt (by simp)).hasFDerivAt
  exact (J.hasFDerivAt_stateSlice q hq).unique
    (hF.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2))

/-- The joint-regular subset has Fredholm actual state slices, derived
from finite codimension rather than imposed as a further restriction. -/
theorem actualStateDerivative_isFredholm_of_mem_jointRegularRegion
    (q : Domain) (hq : q ∈ J.jointRegularRegion) : (J.actualStateDerivative q).IsFredholm := by
  rw [J.actualStateDerivative_eq_comp_fderiv q hq.1, (J.hasStrictFDerivAt_section q hq.1).hasFDerivAt.fderiv]
  exact hq.2.1.comp fixedBoundary_finiteJoint_inl_isFredholm

private theorem fixedBoundary_finiteJoint_exists_originalChart_at
    (z : ↥J.jointRegularZeroSet) :
    Nonempty (CobordismFixedBoundaryFiniteJointRegularAtChart J.sectionMap
      (J.actualJointDerivative z.1) z.1 z.2.2 J.jointRegularRegion) := by
  let q : Domain := z.1
  let D := J.actualJointDerivative q
  let D₁ := D.comp (ContinuousLinearMap.inl ℝ State (Fin n → ℝ))
  let D₂ := D.comp (ContinuousLinearMap.inr ℝ State (Fin n → ℝ))
  have hCop : D₁.coprod D₂ = D := ContinuousLinearMap.coprod_comp_inl_inr D
  have hq : q ∈ J.jointRegularRegion := z.2.1
  have hFred : (D₁.coprod D₂).IsFredholm := hCop.symm ▸ hq.2.1
  have hOn : Surjective (D₁.coprod D₂) := hCop.symm ▸ hq.2.2
  have hf : HasStrictFDerivAt J.sectionMap (D₁.coprod D₂) (q.1,q.2) :=
    hCop.symm ▸ J.hasStrictFDerivAt_section q hq.1
  have hSmooth : ContDiffOn ℝ ∞ J.sectionMap J.jointRegularRegion :=
    J.section_smooth_on_region.mono fun _ hr ↦ hr.1
  have hChart : Nonempty (CobordismFixedBoundaryFiniteJointRegularAtChart J.sectionMap
      (D₁.coprod D₂) q z.2.2 J.jointRegularRegion) :=
    cobordismFixedBoundary_finiteJoint_regularAtChart J.isOpen_jointRegularRegion hq hSmooth
      hf z.2.2 hFred hOn
  rw [hCop] at hChart
  exact hChart

/-- The local implicit chart is for the same original joint zero subtype,
at an arbitrary point of its joint-regular region. -/
def jointRegularChartAt (z : ↥J.jointRegularZeroSet) :
    CobordismFixedBoundaryFiniteJointRegularAtChart J.sectionMap
      (J.actualJointDerivative z.1) z.1 z.2.2 J.jointRegularRegion :=
  Classical.choice (fixedBoundary_finiteJoint_exists_originalChart_at J z)

/-- The original ambient neighborhoods of a countable subfamily of the
actual charts cover precisely the regular zero subset after restricting
to the original zeros. The common parameter space does not depend on
the chosen chart centres. -/
theorem exists_countable_actual_jointRegularZeroCharts :
    ∃ S : Set ↥J.jointRegularZeroSet, S.Countable ∧
      J.jointRegularZeroSet =
        ⋃ z ∈ S, (J.jointRegularChartAt z).neighborhood ∩ {q | J.sectionMap q = 0} := by
  let _ : SecondCountableTopology Domain :=
    cobordismFixedBoundary_finiteJointWeightedDomain_secondCountable δ planes n
  let V := fun z : ↥J.jointRegularZeroSet ↦ (J.jointRegularChartAt z).neighborhood
  obtain ⟨S,hS,hUnion⟩ := TopologicalSpace.isOpen_iUnion_countable V
    (fun z ↦ (J.jointRegularChartAt z).neighborhood_open)
  refine ⟨S,hS,?_⟩
  ext q
  constructor
  · intro hq
    let z : ↥J.jointRegularZeroSet := ⟨q,hq⟩
    have hu : q ∈ ⋃ z, V z :=
      mem_iUnion.2 ⟨z,(J.jointRegularChartAt z).neighborhood_center⟩
    rw [← hUnion] at hu
    obtain ⟨w,hw,hqw⟩ := mem_iUnion₂.1 hu
    exact mem_iUnion₂.2 ⟨w,hw,hqw,hq.2⟩
  · intro hq
    obtain ⟨z,_,hz,hzero⟩ := mem_iUnion₂.1 hq
    exact ⟨(J.jointRegularChartAt z).neighborhood_subset hz,hzero⟩

/-- Exceptional values are the parameters of actual zeros in the
joint-regular part where the state derivative is not onto. -/
@[expose] def jointRegularExceptionalParameters : Set (Fin n → ℝ) :=
  {p | ∃ b : State, (b,p) ∈ J.jointRegularZeroSet ∧
    ¬ Surjective (J.actualStateDerivative (b,p))}

/-- For this one fixed family, the full exceptional set on the exact
joint-regular zero subset is the union of the local critical images of
one countable chart cover, and is Haar-null. -/
theorem exists_countable_actual_jointRegularZeroExceptionalCover
    (μ : Measure (Fin n → ℝ)) [IsAddHaarMeasure μ] :
    ∃ S : Set ↥J.jointRegularZeroSet, S.Countable ∧
      J.jointRegularZeroSet =
        (⋃ z ∈ S, (J.jointRegularChartAt z).neighborhood ∩ {q | J.sectionMap q = 0}) ∧
      J.jointRegularExceptionalParameters = (⋃ z ∈ S, (J.jointRegularChartAt z).criticalValues) ∧
      μ J.jointRegularExceptionalParameters = 0 ∧
      ∀ᵐ p ∂μ, ∀ b : State, (b,p) ∈ J.jointRegularZeroSet →
        Surjective (J.actualStateDerivative (b,p)) := by
  obtain ⟨S,hS,hCover⟩ := J.exists_countable_actual_jointRegularZeroCharts
  have hImage : J.jointRegularExceptionalParameters = ⋃ z ∈ S, (J.jointRegularChartAt z).criticalValues := by
    ext p
    constructor
    · rintro ⟨b,hb,hbad⟩
      have hb' := hb
      rw [hCover] at hb'
      obtain ⟨z,hz,hN,hzero⟩ := mem_iUnion₂.1 hb'
      refine mem_iUnion₂.2 ⟨z,hz,((J.jointRegularChartAt z).mem_criticalValues_iff p).2
        ⟨b,hN,hzero,?_⟩⟩
      simpa only [← J.actualStateDerivative_eq_comp_fderiv _ hb.1.1] using hbad
    · intro hp
      obtain ⟨z,_,hpz⟩ := mem_iUnion₂.1 hp
      obtain ⟨b,hb,hzero,hbad⟩ := ((J.jointRegularChartAt z).mem_criticalValues_iff p).1 hpz
      have hR : (b,p) ∈ J.jointRegularRegion := (J.jointRegularChartAt z).neighborhood_subset hb
      refine ⟨b,⟨hR,hzero⟩,?_⟩
      simpa only [J.actualStateDerivative_eq_comp_fderiv _ hR.1] using hbad
  have hNull : μ J.jointRegularExceptionalParameters = 0 := by
    rw [hImage]
    refine (measure_biUnion_null_iff hS).2 fun z _ ↦ ?_
    let _ : FiniteDimensional ℝ (J.actualJointDerivative z.1).ker := z.2.1.2.1.finite_ker
    exact (J.jointRegularChartAt z).measure_criticalValues_eq_zero μ
  refine ⟨S,hS,hCover,hImage,hNull,ae_iff.2 ?_⟩
  refine measure_mono_null ?_ hNull
  intro p hp
  by_contra hn
  apply hp
  intro b hb
  by_contra hbad
  exact hn ⟨b,hb,hbad⟩

end CobordismFixedBoundaryFiniteJointSection

end JainFirst.Pairwise
