module

public import JainFirst.Unconditional.CrossBlock.Interface
public import JainFirst.Unconditional.CrossBlock.Energy.StripIndexFormula
public import JainFirst.Pairwise.TrineSpatialRelativeChainThom
public import JainFirst.Pairwise.SignedSquareEndpointGauge
public import JainFirst.Floer.StripQuotientClass
import all JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslovCore
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube

/-!
# The full index along an actual matched chain of the fixed cylinder

The actual strip minus the levels of a matched chain with the same exterior chords is a closed labelled
class (`closedChainClass`); full endpoint matching closes it, nothing is assumed about it. Its full native
determinant Maslov number is the source index minus the total chain index (`chainIndex_eq_maslov`). The
proof is the trine relative-chain pattern on the fixed cylinder: the per-strip formula
`exists_stripChordSquare_index` gives each level a determinant square with fixed chord faces and an end
correction depending only on the chord point; the chord faces cancel along the matched chain
(`squareVerticalChain_telescope`), the Thom winding of the closed class is the difference of the square
windings (`closedLabelledThomWinding_signedSquare_sub_sum`), and the end corrections telescope.
Stationary levels are allowed. The identity holds for every selection of the original section families.

`relativeChainEnergyIndex_of_chainEnergy` reduces `RelativeChainEnergyIndex` to the energy identity of the
same closed class, `u.energy - c.energy = π * C.maslov (closedChainClass u c)`, which is not proved here.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold unitInterval

namespace JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.StripAnalysis
open JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.TrineThomChain

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

/-! ### The closed source-minus-chain class -/

section Closed

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} {A : StripData form} {L₀ L₁ : Set M}

/-- The literal signed endpoint chain of a complete chord. -/
def chordEndChain (x : HamiltonianChord A L₀ L₁) :
    (polygonComplex (TopCat.of M) (stripLabels L₀ L₁)).X 1 :=
  signedChordEndChain (stripLabels L₀ L₁) false true x.val x.property.1 x.property.2.1

/-- The class of an actual strip has the input-minus-output chord chain as boundary. -/
theorem strip_boundary_eq_chordEndChain_sub {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) :
    PolygonClass.boundary (X := TopCat.of M) (stripLabels L₀ L₁) u.polygonClass =
      chordEndChain input - chordEndChain output := by
  rw [u.polygonClass_eq_signedSquareClass, signedSquareClass_boundary_eq_endChain_sub]
  have hi : signedSquareEnd u.map 1 = input.val := ContinuousMap.ext u.atInput
  have ho : signedSquareEnd u.map 0 = output.val := ContinuousMap.ext u.atOutput
  simp only [hi, ho, chordEndChain]

/-- The source minus the levels of a matched chain with the same exterior chords is closed. -/
theorem closedChainClass_boundary {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) (c : MatchedChain A L₀ L₁ input output) :
    PolygonClass.boundary (X := TopCat.of M) (stripLabels L₀ L₁)
      (u.polygonClass - ∑ i, (c.level i).polygonClass) = 0 := by
  rw [map_sub, map_sum, strip_boundary_eq_chordEndChain_sub]
  have hs : (∑ i, PolygonClass.boundary (X := TopCat.of M) (stripLabels L₀ L₁) (c.level i).polygonClass) =
      ∑ i, (chordEndChain (c.inputs i) - chordEndChain (c.outputs i)) :=
    Finset.sum_congr rfl fun i _ ↦ strip_boundary_eq_chordEndChain_sub (c.level i)
  rw [hs, sum_end_differences (fun i ↦ chordEndChain (c.outputs i)) (fun i ↦ chordEndChain (c.inputs i))
    (fun i ↦ congrArg chordEndChain (c.matched i)), c.input_eq, c.output_eq, sub_self]

/-- **The closed source-minus-chain class.** -/
def closedChainClass {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) (c : MatchedChain A L₀ L₁ input output) :
    (PolygonClass.boundary (X := TopCat.of M) (stripLabels L₀ L₁)).ker :=
  ⟨u.polygonClass - ∑ i, (c.level i).polygonClass, closedChainClass_boundary u c⟩

end Closed

/-! ### The index identity on the fixed cylinder -/

variable (D : Type) [Fintype D]
local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "DetCore" D:max => mixedStageCobordismRelativeDeterminantCore D
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance chainIndexExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {R : ℝ} (hR : 0 < R) (profile : ℝ → ℝ)
  (P : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (rest : Set (D → UnitSphere))
  (hj₀ : range j₀ = (cobordismFixedBoundaryLower profile P))
  (hj₁ : range j₁ = (cobordismFixedBoundaryUpper hR rest))
  (C : MixedStageCobordismRelativeSections D
    (stripLabels (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)))
  (hC₀ : ∀ x (hx : j₀ x ∈ (cobordismFixedBoundaryLower profile P)),
    C.plane false ⟨j₀ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₀ x)
  (hC₁ : ∀ x (hx : j₁ x ∈ (cobordismFixedBoundaryUpper hR rest)),
    C.plane true ⟨j₁ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
  {A : StripData (nativeForm D)} {r η : ℝ}

include hC₀ hC₁ in
/-- **Index along an actual matched chain.** For every selection of the original physical section
families, every actual strip `u` and every matched chain `c` of actual strips with the same two exterior
chords (stationary levels allowed), the source index minus the total chain index is the full native
determinant Maslov number of the closed source-minus-chain class. -/
theorem chainIndex_eq_maslov
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hTrans : ∀ (g : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
        (cobordismFixedBoundaryUpper hR rest)) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hj₀ hj₁ A r η)
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
      (cobordismFixedBoundaryUpper hR rest)}
    (u : Strip A input output)
    (c : MatchedChain A (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)
      input output) :
    levelIndex D j₀ j₁ hj₀ hj₁ selection u - chainIndex D j₀ j₁ hj₀ hj₁ selection c =
      C.maslov (closedChainClass u c) := by
  classical
  let n := Module.finrank ℂ (Fₘ D) - 1
  have hn : n + 1 = Module.finrank ℂ (Fₘ D) := Nat.sub_add_cancel Module.finrank_pos
  obtain ⟨q, hq⟩ := exists_chordAngles D j₀ j₁ n («σ» := nativeForm D) (hω D).isNondegenerate hL₀ hL₁
  have hSq {a b : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
      (cobordismFixedBoundaryUpper hR rest)} (w : Strip A a b) :=
    exists_stripChordSquare_index D j₀ j₁ hR profile P rest hj₀ hj₁ C hC₀ hC₁ hZero hL₀ hL₁ hTrans hn q hq
      w (selection w)
  obtain ⟨f, hpf, hf₀, hf₁, hfl, hfr, hfI⟩ := hSq u
  choose g hpg hg₀ hg₁ hgl hgr hgI using fun i ↦ hSq (c.level i)
  -- the closed class and its Thom winding
  have hclass : (closedChainClass u c).val =
      signedSquareClass (stripLabels (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest))
        false true u.map u.atLower u.atUpper -
      ∑ i, signedSquareClass (stripLabels (cobordismFixedBoundaryLower profile P)
        (cobordismFixedBoundaryUpper hR rest)) false true (c.level i).map
          (c.level i).atLower (c.level i).atUpper := by
    change u.polygonClass - ∑ i, (c.level i).polygonClass = _
    rw [u.polygonClass_eq_signedSquareClass]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (c.level i).polygonClass_eq_signedSquareClass
  have hleft (t : I) : TopPair.Hom.fst f (0, t) = TopPair.Hom.fst (g 0) (0, t) := by
    rw [hfl, hgl, c.output_eq]
  have hright (t : I) : TopPair.Hom.fst f (1, t) = TopPair.Hom.fst (g (Fin.last c.length)) (1, t) := by
    rw [hfr, hgr, c.input_eq]
  have hmatch (i : Fin c.length) (t : I) :
      TopPair.Hom.fst (g i.castSucc) (1, t) = TopPair.Hom.fst (g i.succ) (0, t) := by
    rw [hgr, hgl, c.matched i]
  have hends := squareVerticalChain_telescope (Y := TopCat.of (DetCore D).TotalSpace)
    (TopPair.Hom.fst f).hom (fun i ↦ (TopPair.Hom.fst (g i)).hom) hleft hright hmatch
  have hW := closedLabelledThomWinding_signedSquare_sub_sum (X := TopCat.of (Xₘ D)) (DetCore D)
    (stripLabels (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest))
    (fun b p ↦ C.value b p) C.continuous_value C.ne_zero false true u.map (fun i ↦ (c.level i).map)
    u.atLower u.atUpper (fun i ↦ (c.level i).atLower) (fun i ↦ (c.level i).atUpper)
    (closedChainClass u c) hclass f g hpf hpg hf₀ hf₁ hg₀ hg₁ hends
  have hMaslov : C.maslov (closedChainClass u c) =
      complexLineSectionWinding f orientedSquareRelativeClass -
        ∑ i, complexLineSectionWinding (g i) orientedSquareRelativeClass := by
    unfold MixedStageCobordismRelativeSections.maslov
    exact hW
  -- the end corrections telescope
  let K (x : Xₘ D) : ℝ := chordCorrection C q x
  have hK : (∑ i, (K ((c.inputs i).val chordStart) - K ((c.outputs i).val chordStart))) =
      K (input.val chordStart) - K (output.val chordStart) := by
    rw [sum_end_differences (fun i ↦ K ((c.outputs i).val chordStart))
      (fun i ↦ K ((c.inputs i).val chordStart))
      (fun i ↦ by rw [c.matched i]), c.input_eq, c.output_eq]
  have hSum : (∑ i, (levelIndex D j₀ j₁ hj₀ hj₁ selection (c.level i) : ℝ) * (2 * Real.pi)) =
      (∑ i, (complexLineSectionWinding (g i) orientedSquareRelativeClass : ℝ) * (2 * Real.pi)) -
        (K (input.val chordStart) - K (output.val chordStart)) := by
    rw [← hK, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h := hgI i
    change (levelIndex D j₀ j₁ hj₀ hj₁ selection (c.level i) : ℝ) * (2 * Real.pi) = _ at h
    rw [h]
    ring
  have hSrc := hfI
  change (levelIndex D j₀ j₁ hj₀ hj₁ selection u : ℝ) * (2 * Real.pi) = _ at hSrc
  have hReal : ((levelIndex D j₀ j₁ hj₀ hj₁ selection u - chainIndex D j₀ j₁ hj₀ hj₁ selection c : ℤ) : ℝ) =
      ((complexLineSectionWinding f orientedSquareRelativeClass -
        ∑ i, complexLineSectionWinding (g i) orientedSquareRelativeClass : ℤ) : ℝ) := by
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    apply mul_right_cancel₀ hpi.ne'
    unfold chainIndex
    push_cast
    rw [sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul, hSum, hSrc]
    ring
  rw [hMaslov]
  exact_mod_cast hReal

/-- **Reduction of the action to the energy identity of the same closed class.** -/
theorem relativeChainEnergyIndex_of_chainEnergy
    (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hj₀ hj₁ A r η)
    (hIndex : ∀ {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
        (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output)
      (c : MatchedChain A (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)
        input output),
      levelIndex D j₀ j₁ hj₀ hj₁ selection u - chainIndex D j₀ j₁ hj₀ hj₁ selection c =
        C.maslov (closedChainClass u c))
    (hEnergy : ∀ {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
        (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output)
      (c : MatchedChain A (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)
        input output),
      u.energy - c.energy = Real.pi * (C.maslov (closedChainClass u c) : ℝ)) :
    RelativeChainEnergyIndex D j₀ j₁ hj₀ hj₁ selection := by
  intro input output u c
  rw [hEnergy u c, hIndex u c]

end JainFirst.Unconditional.CrossBlock
