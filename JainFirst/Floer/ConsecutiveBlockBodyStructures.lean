module

public import JainFirst.Floer.ConsecutiveBlockStructures
public import JainFirst.Floer.ConsecutiveBlockBodyProjective
public import JainFirst.Floer.ConsecutiveBlockBodySeparation
public import JainFirst.Floer.SimplexMaskStructures
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.Floer.ConsecutiveBlockBodySupport
import all JainFirst.Floer.AffinePreparedPairStructures
import all JainFirst.Floer.SimplexMaskStructures

/-! Actual compatible body freedom and literal preservation of the forced angular data. -/

open Complex Set TauCeti
open scoped BigOperators ContDiff Manifold

public noncomputable section

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  [Fintype ι]

/-- On disjoint actual masks the unit weight keeps its assigned compatible structure exactly. -/
theorem simplexMaskStructure_eq_of_unit (h₀ : form.Compatible J₀)
    (J : ι → SmoothAlmostComplexStructure I M) (hJ : ∀ i, form.Compatible (J i))
    (a : ι → ℝ) (ha : ∀ i, a i ∈ Icc 0 1)
    (hSep : ∀ i j, i ≠ j → a i ≠ 0 → a j = 0) (i : ι) (hi : a i = 1) :
    simplexMaskStructure h₀ J hJ a ha = J i := by
  classical
  have hi' : a i ≠ 0 := by rw [hi]; exact one_ne_zero
  have hZero (j : ι) (hj : j ≠ i) : a j = 0 := hSep i j hj.symm hi'
  have hSum : ∑ j, a j = 1 := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj ↦ hZero j hj)]
    exact hi
  unfold simplexMaskStructure
  apply compatibleStructureBlend_eq_single (i := some i)
  · rw [simplexMaskWeight_eq_of_disjoint _ hSep]
    exact hi
  · intro j hj
    rw [simplexMaskWeight_eq_of_disjoint _ hSep]
    cases j with
    | none => simp only [Option.elim_none,hSum,sub_self]
    | some j => exact hZero j (fun he ↦ hj (congrArg some he))

end JainFirst.Floer

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {n : ℕ} (P : O → O → StripData form) (X : Fin (n+1) → O) (h₀ : form.Compatible J₀)
  (J : ℂ → SmoothAlmostComplexStructure I M) (hJ : ∀ q, form.Compatible (J q))
  (d : PolygonDomain n)

local notation "Index" => ConsecutiveMarkBlock n ⊕ ConsecutiveMarkBlock n

/-- The angular pair path or the chosen compatible body profile in its dimensionless chart. -/
def blockBodyStructureCandidate (z : ℂ) (i : Index) : SmoothAlmostComplexStructure I M :=
  i.elim (fun B ↦ (blockPairData P X B).complexStructure.freezeSmooth (affineNeckTime d B.first z))
    (fun B ↦ J (blockCoreCoordinate (finiteCoordinate d) B (outputHalfPlaneCoordinate d z)))

omit [FiniteDimensional ℝ E] in
include hJ in
theorem blockBodyStructureCandidate_compatible (z : ℂ) (i : Index) :
    form.Compatible (blockBodyStructureCandidate P X J d z i) := by
  cases i with
  | inl B => exact AffineEndRadii.freeze_compatible _ _
  | inr B => exact hJ _

def blockBodyStructureMask (d : PolygonDomain n) (z : ℂ) (i : Index) : ℝ :=
  i.elim (fun B ↦ blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z))
    (fun B ↦ blockBodyWeight (finiteCoordinate d) B (outputHalfPlaneCoordinate d z))

theorem blockBodyStructureMask_mem_Icc (z : ℂ) (i : Index) :
    blockBodyStructureMask d z i ∈ Icc 0 1 := by
  cases i with
  | inl B =>
    exact ⟨blockMask_nonneg _ _ _,blockMask_le_one _ _ _⟩
  | inr B =>
    unfold blockBodyStructureMask
    rw [Sum.elim_inr,← projectiveBlockBodyWeight_real _ _ _ (coordinate_strictMono d)]
    exact projectiveBlockBodyWeight_mem_Icc _ _ _

theorem blockBodyStructureMask_disjoint {z : ℂ} (hz : z ∈ d.surface) :
    ∀ i j : Index, i ≠ j → blockBodyStructureMask d z i ≠ 0 → blockBodyStructureMask d z j = 0 := by
  have hx := coordinate_strictMono d
  have hNe (i : Fin n) := outputHalfPlaneCoordinate_ne_mark d hz i
  intro i j hij hi
  cases i with
  | inl B =>
    cases j with
    | inl C =>
      exact blockMask_eq_zero_of_ne_active hx hNe (fun h ↦ hij (congrArg Sum.inl h)) hi
    | inr C =>
      by_contra hc
      exact hi (blockMask_eq_zero_of_body_active hx hc)
  | inr B =>
    cases j with
    | inl C => exact blockMask_eq_zero_of_body_active hx hi
    | inr C =>
      exact blockBodyWeight_eq_zero_of_ne_active hx (fun h ↦ hij (congrArg Sum.inr h)) hi

/-- Compatible body perturbations use the same angular paths on the same marked source. -/
def blockBodyStructure (z : ℂ) : SmoothAlmostComplexStructure I M :=
  simplexMaskStructure h₀ (blockBodyStructureCandidate P X J d z)
    (blockBodyStructureCandidate_compatible P X J hJ d z) (blockBodyStructureMask d z)
    (blockBodyStructureMask_mem_Icc d z)

theorem blockBodyStructure_compatible (z : ℂ) :
    form.Compatible (blockBodyStructure P X h₀ J hJ d z) := by
  unfold blockBodyStructure
  exact simplexMaskStructure_compatible _ _ _ _ _

theorem blockBodyStructure_cayley {z : ℂ} (hz : z ∈ d.surface) (x : M) :
    (J₀.almostComplexStructureAt x).cayley
      ((blockBodyStructure P X h₀ J hJ d z).almostComplexStructureAt x) =
      ∑ i : Index, blockBodyStructureMask d z i •
        (J₀.almostComplexStructureAt x).cayley
          ((blockBodyStructureCandidate P X J d z i).almostComplexStructureAt x) := by
  unfold blockBodyStructure
  exact simplexMaskStructure_cayley_of_disjoint _ _ _ _ _ (blockBodyStructureMask_disjoint d hz) x

/-- The base angular structure is preserved wherever every active body profile keeps the reference. -/
theorem blockBodyStructure_eq_base {z : ℂ} (hz : z ∈ d.surface)
    (h : ∀ B, blockBodyWeight (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) ≠ 0 →
      J (blockCoreCoordinate (finiteCoordinate d) B (outputHalfPlaneCoordinate d z)) = J₀) :
    blockBodyStructure P X h₀ J hJ d z = blockStructure P X h₀ d z := by
  apply compatibleStructure_eq_of_cayley_eq h₀ (blockBodyStructure_compatible P X h₀ J hJ d z)
    (blockStructure_compatible P X h₀ d z)
  intro x
  rw [blockBodyStructure_cayley P X h₀ J hJ d hz x,Fintype.sum_sum_type,blockStructure_cayley P X h₀ d hz x]
  have he : (∑ B : ConsecutiveMarkBlock n, blockBodyStructureMask d z (Sum.inr B) •
      (J₀.almostComplexStructureAt x).cayley
        ((blockBodyStructureCandidate P X J d z (Sum.inr B)).almostComplexStructureAt x)) = 0 := by
    apply Finset.sum_eq_zero
    intro B _
    simp only [blockBodyStructureMask,blockBodyStructureCandidate,Sum.elim_inr]
    by_cases hB : blockBodyWeight (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = 0
    · rw [hB,zero_smul]
    · rw [h B hB,AlmostComplexStructure.cayley_self,smul_zero]
  rw [he,add_zero]
  simp only [blockBodyStructureMask,blockBodyStructureCandidate,Sum.elim_inl]

theorem blockBodyStructure_eq_neck {z : ℂ} (hz : z ∈ d.surface)
    (B : ConsecutiveMarkBlock n)
    (hB : blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = 1) :
    blockBodyStructure P X h₀ J hJ d z =
      (blockPairData P X B).complexStructure.freezeSmooth (affineNeckTime d B.first z) := by
  unfold blockBodyStructure
  exact simplexMaskStructure_eq_of_unit _ _ _ _ _ (blockBodyStructureMask_disjoint d hz) (Sum.inl B) hB

/-- The compatible seed is the exact structure on the inner full-block body. -/
theorem blockBodyStructure_eq_seed {z : ℂ} (hz : z ∈ d.surface) (hn : 1 ≤ n)
    (hzCore : ‖blockCoreCoordinate (finiteCoordinate d) (ConsecutiveMarkBlock.entire hn)
      (outputHalfPlaneCoordinate d z) - Complex.I‖ ≤ 1 / 8) :
    blockBodyStructure P X h₀ J hJ d z =
      J (blockCoreCoordinate (finiteCoordinate d) (ConsecutiveMarkBlock.entire hn)
        (outputHalfPlaneCoordinate d z)) := by
  have hMask : blockBodyStructureMask d z (Sum.inr (ConsecutiveMarkBlock.entire hn)) = 1 := by
    simp only [blockBodyStructureMask,Sum.elim_inr,blockBodyWeight,blockExteriorWeight_entire hn,
      blockCoreBump_one hzCore,mul_one]
  unfold blockBodyStructure
  exact simplexMaskStructure_eq_of_unit _ _ _ _ _ (blockBodyStructureMask_disjoint d hz) (Sum.inr _) hMask

theorem blockBodyStructure_eq_base_on_real {z : ℂ} (hz : z ∈ d.surface)
    (hw : (outputHalfPlaneCoordinate d z).im ≤ 0) :
    blockBodyStructure P X h₀ J hJ d z = blockStructure P X h₀ d z :=
  blockBodyStructure_eq_base P X h₀ J hJ d hz fun _ hB ↦
    (hB (blockBodyWeight_eq_zero_of_im_nonpos (coordinate_strictMono d) hw)).elim

end JainFirst.NativeInterface.V2

