module

public import JainFirst.Unconditional.ContinuationLevelClass.NativeContinuousCoefficientSlowCuts
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalSlowGrowingFrontierCuts
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalReadyParentConvergence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! An explicit construction state for coefficient-class postorder cuts.

The cut is always the entire physical circle or signed boundary
rectangle belonging to the same original node and radius. A state stores
continuous squares, growing/slow schedules, their actual cap and exterior
errors, both full end paths, and the exact processed-node coefficient sum.
It contains no next-cut callback and no equation for modified squares.
-/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology BigOperators

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer Floer.V4 StripCompactness ContinuationBubbles StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

local notation "CI" => ChordInterval
local notation "Sq" => CI × CI
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

variable {E H M Wret ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Wret] [NormedSpace ℝ Wret]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lo hi : Set M} {loRoot hiRoot : ι → Set M} {lower upper : CI → Set M} {input output : C(CI,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {data : ι → ContinuationData form} {site : ι → R2}
  {filled : ι → M} {K' : ι → Set M}
  {δ₀ δ : ℝ} {NSeed N L₀ : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ NSeed} {P : PhysicalAffinePacking u δ N}
  {Q₀ : FrozenPayloadPackingTrimmed data site loRoot hiRoot K' P₀}
  {Q : FrozenPayloadPackingTrimmed data site loRoot hiRoot K' P}
  {R : FrozenPayloadTrimmedPackingRetains Q₀ Q}
  {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}

/-- The full physical cut, including its seam, in the original strip.
The nonnegative width will be the original absolute scale times radius. -/
def originalNodeFullPhysicalCut (edge : Option Bool) (c : ℂ) (width : ℝ) : Set ℂ :=
  {z | z.im ∈ Icc (0:ℝ) 1 ∧
    match edge with
    | none => dist z c ≤ width
    | some false =>
        (stripParameter z.re,chordParameter z.im) ∈
          Icc (stripParameter (c.re-width)) (stripParameter (c.re+width)) ×ˢ
            Iic (chordParameter width)
    | some true =>
        (stripParameter z.re,chordParameter z.im) ∈
          Icc (stripParameter (c.re-width)) (stripParameter (c.re+width)) ×ˢ
            Ici (chordParameter (1-width))}

/-- The same original node cut on a supplied strict physical clock. -/
def originalForestPhysicalCut
    (actual : FrozenPayloadPackingActualMaps level a R)
    (σ : ℕ → ℕ) (radius : Fin N → ℕ → ℝ) (j : Fin N) (n : ℕ) : Set ℂ :=
  originalNodeFullPhysicalCut (actual.shapes.shape j).edge
    (P.center j (σ n)) (radius j n*|P.scale j (σ n)|)

/-- The bounded data carried by the postorder construction. All classes
are the literal forward coefficient pushforwards. The original source,
forest, parent map and full end paths remain fixed. -/
structure CoefficientForestCutState
    (actual : FrozenPayloadPackingActualMaps level a R)
    (T : OriginalRescaledMatchedBubbleTrees P
      (fun z ↦ ⟨data z,site z,loRoot z,hiRoot z,filled z⟩))
    (hLo : ∀ r,loRoot r ⊆ lo) (hHi : ∀ r,hiRoot r ⊆ hi)
    (hOriginalLo : ∀ n x,(u n).map (x,0) ∈ lo)
    (hOriginalHi : ∀ n x,(u n).map (x,1) ∈ hi)
    (done : Finset (Fin N)) (σ : ℕ → ℕ) where
  clock_strict : StrictMono σ
  processed_closed : ∀ j ∈ done,∀ child,T.forest.IsParent j child → child ∈ done
  square : ℕ → C(Sq,M)
  lower_mem : ∀ n x,square n (x,0) ∈ lo
  upper_mem : ∀ n x,square n (x,1) ∈ hi
  radius : Fin N → ℕ → ℝ
  radius_nonneg : ∀ j n,0 ≤ radius j n
  radius_grows : ∀ j,
    (j ∈ done ∧ ∀ parent,T.forest.IsParent parent j → parent ∉ done) →
    Tendsto (radius j) atTop atTop
  physical_small : ∀ j,
    (j ∈ done ∧ ∀ parent,T.forest.IsParent parent j → parent ∉ done) →
    Tendsto (fun n ↦ radius j n*|P.scale j (σ n)|) atTop (𝓝 0)
  parent_small : ∀ j,
    (j ∈ done ∧ ∀ ancestor,T.forest.IsParent ancestor j → ancestor ∉ done) →
    ∀ parent q,T.forest.parent j = some (parent,q) →
    Tendsto (fun n ↦ radius j n*|P.scale j (σ n)|/|P.scale parent (σ n)|)
      atTop (𝓝 0)
  incomparable_small : ∀ j,
    (j ∈ done ∧ ∀ parent,T.forest.IsParent parent j → parent ∉ done) →
    ∀ other,j ≠ other →
    ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) j other →
    ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) other j →
    Tendsto (fun n ↦ radius j n*
      max |P.scale j (σ n)| |P.scale other (σ n)|/
        dist (P.center j (σ n)) (P.center other (σ n))) atTop (𝓝 0)
  error : ℕ → ℝ
  error_nonneg : ∀ n,0 ≤ error n
  error_zero : Tendsto error atTop (𝓝 0)
  caps : ∀ᶠ n in atTop,∀ j,
    (j ∈ done ∧ ∀ parent,T.forest.IsParent parent j → parent ∉ done) →
    ∀ z ∈ originalForestPhysicalCut actual σ radius j n,
      dist (signedStripPhysicalMap (square n) (L z))
        (T.forest.bubble j).attachmentValue ≤ error n
  exterior : ∀ᶠ n in atTop,∀ z : ℂ,L z ∈ Floer.closedStrip →
    (∀ j,(j ∈ done ∧ ∀ parent,T.forest.IsParent parent j → parent ∉ done) →
      z ∉ originalForestPhysicalCut actual σ radius j n) →
    dist (signedStripPhysicalMap (square n) (L z))
      (stripMap (u (P.subsequence (σ n))).map (L z)) ≤ error n
  disjoint : ∀ᶠ n in atTop,
    {j | j ∈ done ∧ ∀ parent,T.forest.IsParent parent j → parent ∉ done}.Pairwise
      (fun j k ↦ Disjoint (originalForestPhysicalCut actual σ radius j n)
        (originalForestPhysicalCut actual σ radius k n))
  ends : ∀ n t,square n (0,t) = (u (P.subsequence (σ n))).map (0,t) ∧
    square n (1,t) = (u (P.subsequence (σ n))).map (1,t)
  class_eq : ∀ n,
    signedSquareClass (stripLabels lo hi) false true
      (u (P.subsequence (σ n))).map
      (hOriginalLo (P.subsequence (σ n))) (hOriginalHi (P.subsequence (σ n))) =
    signedSquareClass (stripLabels lo hi) false true (square n) (lower_mem n) (upper_mem n) +
      ∑ j ∈ done,T.coefficientNodeClass hLo hHi j

namespace CoefficientForestCutState

variable {actual : FrozenPayloadPackingActualMaps level a R}
  {T : OriginalRescaledMatchedBubbleTrees P
    (fun z ↦ ⟨data z,site z,loRoot z,hiRoot z,filled z⟩)}
  {hLo : ∀ r,loRoot r ⊆ lo} {hHi : ∀ r,hiRoot r ⊆ hi}
  {hOriginalLo : ∀ n x,(u n).map (x,0) ∈ lo}
  {hOriginalHi : ∀ n x,(u n).map (x,1) ∈ hi}

/-- The initial state is the literal original square, with no processed
node, no frontier and zero error. -/
def initial (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    CoefficientForestCutState actual T hLo hHi hOriginalLo hOriginalHi ∅ σ where
  clock_strict := hσ
  processed_closed := by intro j hj; exact (Finset.notMem_empty j hj).elim
  square := fun n ↦ (u (P.subsequence (σ n))).map
  lower_mem := fun n ↦ hOriginalLo (P.subsequence (σ n))
  upper_mem := fun n ↦ hOriginalHi (P.subsequence (σ n))
  radius := fun _ _ ↦ 0
  radius_nonneg := fun _ _ ↦ le_rfl
  radius_grows := by intro j hj; exact (Finset.notMem_empty j hj.1).elim
  physical_small := by intro j hj; exact (Finset.notMem_empty j hj.1).elim
  parent_small := by intro j hj; exact (Finset.notMem_empty j hj.1).elim
  incomparable_small := by intro j hj; exact (Finset.notMem_empty j hj.1).elim
  error := fun _ ↦ 0
  error_nonneg := fun _ ↦ le_rfl
  error_zero := tendsto_const_nhds
  caps := Eventually.of_forall fun _ j hj ↦ (Finset.notMem_empty j hj.1).elim
  exterior := Eventually.of_forall fun _ _ _ _ ↦ le_of_eq (dist_self _)
  disjoint := Eventually.of_forall fun _ j hj ↦ (Finset.notMem_empty j hj.1).elim
  ends := fun _ _ ↦ ⟨rfl,rfl⟩
  class_eq := by
    intro n
    simp only [Finset.sum_empty,add_zero]

/-- Strict refinement retains the same processed original nodes,
physical cut formulas, full ends and exact class sum. -/
def refine {done : Finset (Fin N)} {σ : ℕ → ℕ}
    (S : CoefficientForestCutState actual T hLo hHi hOriginalLo hOriginalHi done σ)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    CoefficientForestCutState actual T hLo hHi hOriginalLo hOriginalHi done (σ ∘ τ) where
  clock_strict := S.clock_strict.comp hτ
  processed_closed := S.processed_closed
  square := S.square ∘ τ
  lower_mem := fun n ↦ S.lower_mem (τ n)
  upper_mem := fun n ↦ S.upper_mem (τ n)
  radius := fun j ↦ S.radius j ∘ τ
  radius_nonneg := fun j n ↦ S.radius_nonneg j (τ n)
  radius_grows := fun j hj ↦ (S.radius_grows j hj).comp hτ.tendsto_atTop
  physical_small := fun j hj ↦ (S.physical_small j hj).comp hτ.tendsto_atTop
  parent_small := fun j hj parent q hp ↦
    (S.parent_small j hj parent q hp).comp hτ.tendsto_atTop
  incomparable_small := fun j hj other hNe hForward hBack ↦
    (S.incomparable_small j hj other hNe hForward hBack).comp hτ.tendsto_atTop
  error := S.error ∘ τ
  error_nonneg := fun n ↦ S.error_nonneg (τ n)
  error_zero := S.error_zero.comp hτ.tendsto_atTop
  caps := hτ.tendsto_atTop.eventually S.caps
  exterior := hτ.tendsto_atTop.eventually S.exterior
  disjoint := hτ.tendsto_atTop.eventually S.disjoint
  ends := fun n ↦ S.ends (τ n)
  class_eq := fun n ↦ S.class_eq (τ n)

end CoefficientForestCutState

end JainFirst.Unconditional.ContinuationLevelClass
