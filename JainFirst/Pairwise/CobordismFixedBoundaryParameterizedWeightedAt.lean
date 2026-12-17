module

public import JainFirst.Pairwise.CobordismFixedBoundaryParameterizedWeightedDerivative
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily

/-! The exact weighted parameter derivative at a current point of one
fixed normed-parameter family, using its literal original native chart. -/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "dt" => ((0, 1) : Point)
local instance parameterWeightedAtFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Use one already chosen physical family at the current parameter.
The literal compactified strip, end paths, chart and positive weight
are not changed by translating the parameter coordinate. -/
theorem exists_cobordismFixedBoundary_parameterized_weightedDerivative_at
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (direction : (ℝ × M) → P →L[ℝ] (E →L[ℝ] E)) (B : P → StripData form) (a₀ : P)
    (hBH : ∀ a, (B a).hamiltonian = A.hamiltonian)
    (hBs : JointStripComplexSmooth (fun a ↦ (B a).complexStructure))
    (hVel : ∀ q : ℝ × M, HasFDerivAt
      (fun a ↦ (show E →L[ℝ] E from (B a).complexStructure.tangentEndomorphism q))
      (direction q) a₀)
    {K : Set (ℝ × M)} (hK : IsClosed K)
    (hFix : ∀ a q, (a = a₀ ∨ q ∉ K) →
      (B a).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q)
    (hEnd : ∀ (out : Bool) (t : ChordInterval),
      (t.val, (if out then output else input).val t) ∉ K) :
    ∃ (P₀ : P → StripLp (E := E) 4) (L : P →L[ℝ] StripLp (E := E) 4),
      P₀ a₀ = C.sectionMap 0 ∧ ContDiff ℝ ∞ P₀ ∧ HasFDerivAt P₀ L a₀ ∧
      (∀ a, P₀ a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        (F.frame (stripParameter z.1, chordParameter z.2)).symm (stripResidual (B a) u.map z)) ∧
      ∀ a, L a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        (F.frame (stripParameter z.1, chordParameter z.2)).symm
          (direction (z.2, stripMap u.map z) a
            (show E from mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z dt)) := by
  let B' (a : P) := B (a + a₀)
  have hB'Smooth : JointStripComplexSmooth (fun a ↦ (B' a).complexStructure) := by
    have hshift : ContDiff ℝ ∞ (fun a : P ↦ a + a₀) := contDiff_id.add contDiff_const
    exact hBs.comp ((hshift.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hV (q : ℝ × M) : HasFDerivAt
      (fun a ↦ (show E →L[ℝ] E from (B' a).complexStructure.tangentEndomorphism q))
      (direction q) 0 := by
    have hd := (hasFDerivAt_id (𝕜 := ℝ) (0 : P)).add_const a₀
    have hp : HasFDerivAt
        (fun a ↦ (show E →L[ℝ] E from (B a).complexStructure.tangentEndomorphism q))
        (direction q) ((0 : P) + a₀) := by simpa only [zero_add] using hVel q
    have hm := hp.comp 0 hd
    simpa only [B', ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using hm
  obtain ⟨Q,L,hQ0,hQ,hLd,hRead,hLRead⟩ :=
    exists_cobordismFixedBoundary_parameterized_weightedDerivative_of_family u C hZero direction B'
      (fun a ↦ hBH (a + a₀)) hB'Smooth hV hK
      (fun a q ha ↦ hFix (a + a₀) q (ha.imp (fun e ↦ by simp [e]) id)) hEnd
  let P₀ (a : P) := Q (a - a₀)
  refine ⟨P₀,L,by simpa only [P₀, sub_self] using hQ0,
    hQ.comp (contDiff_id.sub contDiff_const),?_,?_,hLRead⟩
  · have hd : HasFDerivAt (fun z : P ↦ z - a₀) (ContinuousLinearMap.id ℝ P) a₀ :=
      (hasFDerivAt_id (𝕜 := ℝ) a₀).sub_const a₀
    have hp : HasFDerivAt Q L (a₀ - a₀) := by simpa only [sub_self] using hLd
    have hm := hp.comp (f := fun z : P ↦ z - a₀) a₀ hd
    simpa only [P₀, ContinuousLinearMap.comp_id, Function.comp_def] using hm
  · intro a
    simpa only [P₀, B', sub_add_cancel] using hRead (a - a₀)

end JainFirst.Pairwise
