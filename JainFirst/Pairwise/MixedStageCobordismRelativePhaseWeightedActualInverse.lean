module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedZeroTopology
public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedSectionZero
import Mathlib.Topology.ContinuousMap.Compact

/-! Compact-open nearby true, same-boundary and same-ended, fixed zero-H
strips are continuously recovered in one and the same original weighted
section. This is the actual-direction inverse; it does not assert that
every completed weak zero represents a regular smooth solution. -/

public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 150000

local notation "Square" => ChordInterval × ChordInterval

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  (F : CobordismFixedBoundaryAmbientFrame i u.map)
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}

local notation "Point" => ℝ × ℝ
local notation "Maps" => C(Square,M)
local notation "planes[" h₀ "," h₁ "]" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁

local instance mixedStageCobordismRelativePhaseWeightedActualInverseExponent : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

/-- On an open compactified-map neighbourhood of the reference strip,
all original same-pair/chord solutions lift continuously to the native
weighted norm and have a unique original completed zero there. Neither
norm-smallness nor regularity of all completed zeros is assumed. -/
theorem exists_mixedStageCobordismRelativePhaseWeightedActualInverse
    (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁)
    {δ rate : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ < rate)
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes[h₀,h₁])
    (hFred : C.linearization.IsFredholm)
    (x : Bool → M)
    (hEnds : ∀ (v : Strip A input output) (b : Bool),
      CobordismFixedBoundaryEndReadoutJets I (stripMap v.map) (x b) b rate) :
    ∃ (O : Set Maps), IsOpen O ∧ u.map ∈ O ∧
      ∃ read : {m : Maps // m ∈ O ∧ ∃ v : Strip A input output, v.map = m} →
          StripW1p δ planes[h₀,h₁] 4,
        Continuous read ∧
        ∀ m, read m ∈ C.S.region ∧ C.S.map (read m) = m.val ∧ C.sectionMap (read m) = 0 ∧
          ∀ b : StripW1p δ planes[h₀,h₁] 4, b ∈ C.S.region →
            C.S.map b = m.val → C.sectionMap b = 0 → read m = b := by
  obtain ⟨V,hV,hV0,hEmbed⟩ :=
    exists_mixedStageCobordismRelativePhaseWeightedZeroTopology F T C u.smooth hδ₀ hFred
  obtain ⟨ε,hε,hSolve⟩ := exists_mixedStageCobordismRelativePhaseWeightedSectionZero
    u F hZero hRange₀ hRange₁ h₀ h₁ hδ₀ hδ C x hEnds
  let c : C(M,W) := ⟨i,i.contMDiff.continuous⟩
  let O := V ∩ c.comp ⁻¹' ball (c.comp u.map) ε
  have hO : IsOpen O := hV.inter (isOpen_ball.preimage (ContinuousMap.continuous_postcomp c))
  have hO0 : u.map ∈ O := ⟨hV0,mem_ball_self hε⟩
  let A₀ : Set Maps := {m | m ∈ O ∧ ∃ v : Strip A input output, v.map = m}
  let S := {b : StripW1p δ planes[h₀,h₁] 4 // b ∈ C.S.region ∧ C.S.map b ∈ V ∧ C.sectionMap b = 0}
  let physical (b : S) := C.S.map b.val
  have hMap (m : A₀) : ∃ b : S, physical b = m.val := by
    obtain ⟨v,hv⟩ := m.property.2
    have hεm : c.comp v.map ∈ ball (c.comp u.map) ε := hv.symm ▸ m.property.1.2
    have hClose (q : Square) : ‖i (v.map q) - i (u.map q)‖ < ε := by
      have hh := (ContinuousMap.dist_apply_le_dist (f := c.comp v.map) (g := c.comp u.map) q).trans_lt
        (mem_ball.mp hεm)
      change dist (i (v.map q)) (i (u.map q)) < ε at hh
      simpa only [dist_eq_norm] using hh
    obtain ⟨b,hb,hbmap,hZero⟩ := hSolve v hClose
    have hEq := hbmap.trans hv
    exact ⟨⟨b,hb,hEq.symm ▸ m.property.1.1,hZero⟩,hEq⟩
  let lift (m : A₀) : S := Classical.choose (hMap m)
  have hLift (m : A₀) : physical (lift m) = m.val := Classical.choose_spec (hMap m)
  have hEq : physical ∘ lift = (Subtype.val : A₀ → Maps) := funext hLift
  have hInd : IsEmbedding physical := hEmbed
  have hCont : Continuous lift := hInd.isInducing.continuous_iff.2 (hEq.symm ▸ continuous_subtype_val)
  refine ⟨O,hO,hO0,Subtype.val ∘ lift,continuous_subtype_val.comp hCont,?_⟩
  intro m
  refine ⟨(lift m).property.1,hLift m,(lift m).property.2.2,?_⟩
  intro b hb hbm hz
  let b' : S := ⟨b,hb,hbm.symm ▸ m.property.1.1,hz⟩
  exact congrArg Subtype.val (hInd.injective ((hLift m).trans hbm.symm) : lift m = b')

end JainFirst.Pairwise
