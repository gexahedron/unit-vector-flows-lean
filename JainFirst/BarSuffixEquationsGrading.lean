module

public import JainFirst.ParityBarSuffix
public import JainFirst.HochschildBarGrading
public import TauCeti.Algebra.Module.GradedModule.DirectSum
public import TauCeti.Algebra.Module.GradedModule.Shift
import all JainFirst.ParityBarSuffix
import all JainFirst.ParityBarPaths
import all JainFirst.HochschildBarGrading
import TauCeti.Algebra.Module.GradedModule.Quotient

/-!
# The homogeneous suffix module

The suffix module inherits the suspended word grading with one additional shift.
For a suffix with `n` endomorphisms this is the sum of the input parities minus `n`.
The construction uses the checked grading on tensor words and an injective inclusion,
and proves that homogeneous suffix tensors span the actual finite suffix module.
-/

public noncomputable section

open TauCeti
open scoped BigOperators TensorProduct DirectSum

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

variable {K : Type w} [Field K] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (X A Y : O)

/-- A pure suffix, regarded as an element of its finite suffix module. -/
def suffixPure {N : ℕ} (n : Fin (N + 1))
    (x : BarPaths.Tuple (Q := Q) (label X A Y) (suffixPath (n.val + 1))) :
    suffixes (Q := Q) X A Y N :=
  ⟨embedSuffix X A Y n.val (PiTensorProduct.tprod K x),
    (le_iSup (fun i : Fin (N + 1) ↦ LinearMap.range (embedSuffix X A Y i.val)) n)
      ⟨_, rfl⟩⟩

/-- The componentwise parity grading of the tagged arrows. -/
def taggedEdgeGrading : InternalGrading K (BarPaths.Edges (Q := Q) (label X A Y)) (ZMod 2) :=
  (InternalGrading.directSum (fun e : Fin 3 × Fin 3 ↦
    Q.grading (label X A Y e.1) (label X A Y e.2))).map
      DFinsupp.linearEquivFunOnFintype

/-- Tagging a homogeneous arrow preserves its parity. -/
theorem edgeIn_mem_taggedEdgeGrading (e : Fin 3 × Fin 3) (p : ZMod 2)
    (x : BarPaths.EdgeHom (Q := Q) (label X A Y) e)
    (hx : x ∈ (Q.grading (label X A Y e.1) (label X A Y e.2)).piece p) :
    BarPaths.edgeIn (label X A Y) e x ∈ (taggedEdgeGrading X A Y).piece p := by
  unfold taggedEdgeGrading
  rw [InternalGrading.map_piece]
  apply Submodule.mem_map.mpr
  refine ⟨DirectSum.lof K _ (fun e : Fin 3 × Fin 3 ↦
    BarPaths.EdgeHom (Q := Q) (label X A Y) e) e x, ?_, ?_⟩
  · simpa only [InternalGrading.directSum_piece] using
      InternalGrading.lof_mem_directSumPiece
        (fun e : Fin 3 × Fin 3 ↦ Q.grading (label X A Y e.1) (label X A Y e.2))
        p e ⟨x, hx⟩
  · ext f
    by_cases hf : f = e
    · subst f
      simp [BarPaths.edgeIn, DFinsupp.linearEquivFunOnFintype, DirectSum.lof_eq_of]
    · simp [BarPaths.edgeIn, DFinsupp.linearEquivFunOnFintype, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne _ _ _ hf, Pi.single_eq_of_ne hf]

/-- Include finite suffixes into unreduced tagged tensor words. -/
def suffixFullInclusion (N : ℕ) : suffixes (Q := Q) X A Y N →ₗ[K]
    TensorWords K (BarPaths.Edges (Q := Q) (label X A Y)) :=
  TensorWords.reducedInclusion K _ ∘ₗ (suffixes X A Y N).subtype

/-- The inclusion of suffixes into unreduced tensor words is injective. -/
theorem suffixFullInclusion_injective (N : ℕ) :
    Function.Injective (suffixFullInclusion (Q := Q) X A Y N) :=
  (TensorWords.reducedInclusion_injective K _).comp Subtype.val_injective

/-- A pure suffix is included as the same tagged pure tensor. -/
theorem suffixFullInclusion_pure {N : ℕ} (n : Fin (N + 1))
    (x : BarPaths.Tuple (Q := Q) (label X A Y) (suffixPath (n.val + 1))) :
    suffixFullInclusion X A Y N (suffixPure X A Y n x) =
      TensorWords.of K _ (n.val + 1)
        (PiTensorProduct.tprod K (BarPaths.letters (label X A Y) (suffixPath (n.val + 1)) x)) := by
  change TensorWords.reducedInclusion K _ (embedSuffix X A Y n.val
    (PiTensorProduct.tprod K x)) = _
  rw [embedSuffix_tprod, BarPaths.word, TensorWords.reducedInclusion_of]

/-- Pure suffix tensors whose arrows are each homogeneous. -/
def homogeneousSuffixes (N : ℕ) : Set (suffixes (Q := Q) X A Y N) :=
  {z | ∃ (n : Fin (N + 1))
    (x : BarPaths.Tuple (Q := Q) (label X A Y) (suffixPath (n.val + 1)))
    (g : Fin (n.val + 1) → ZMod 2),
    (∀ j, x j ∈ (Q.grading _ _).piece (g j)) ∧ z = suffixPure X A Y n x}

private theorem suffixPure_sum_homogeneous {N : ℕ} (n : Fin (N + 1))
    (x : BarPaths.Tuple (Q := Q) (label X A Y) (suffixPath (n.val + 1))) :
    suffixPure X A Y n x = ∑ g : Fin (n.val + 1) → ZMod 2,
      suffixPure X A Y n (fun j ↦ JainFirst.HochschildBar.pieceProj
        (Q.grading _ _) (g j) (x j)) := by
  apply Subtype.ext
  change embedSuffix X A Y n.val (PiTensorProduct.tprod K x) = _
  conv_lhs => rw [show x = fun j ↦ ∑ p, JainFirst.HochschildBar.pieceProj
      (Q.grading _ _) p (x j) from funext fun j ↦
        (JainFirst.HochschildBar.sum_pieceProj (Q.grading _ _) (x j)).symm]
  rw [MultilinearMap.map_sum (PiTensorProduct.tprod K), map_sum]
  simp only [Submodule.coe_sum]
  rfl

/-- Homogeneous pure suffixes span the entire finite suffix module. -/
theorem span_homogeneousSuffixes (N : ℕ) :
    Submodule.span K (homogeneousSuffixes (Q := Q) X A Y N) = ⊤ := by
  let T := Submodule.span K (homogeneousSuffixes (Q := Q) X A Y N)
  have hpure (n : Fin (N + 1))
      (x : BarPaths.Tuple (Q := Q) (label X A Y) (suffixPath (n.val + 1))) :
      suffixPure X A Y n x ∈ T := by
    rw [suffixPure_sum_homogeneous]
    exact Submodule.sum_mem _ fun g _ ↦ Submodule.subset_span
      ⟨n, _, g, fun j ↦ JainFirst.HochschildBar.pieceProj_mem _ _ _, rfl⟩
  have hle : suffixes (Q := Q) X A Y N ≤ T.comap (projectSuffixes X A Y N) := by
    apply iSup_le
    intro n
    rintro _ ⟨z, rfl⟩
    change projectSuffixes X A Y N (embedSuffix X A Y n.val z) ∈ T
    induction z using PiTensorProduct.induction_on with
    | smul_tprod a x =>
      simp only [map_smul]
      apply Submodule.smul_mem T a
      change projectSuffixes X A Y N (suffixPure X A Y n x).val ∈ T
      rw [projectSuffixes_coe]
      exact hpure n x
    | add x y hx hy =>
      simp only [map_add]
      exact Submodule.add_mem T hx hy
  apply top_unique
  intro z _
  have hz := hle z.property
  change projectSuffixes X A Y N z.val ∈ T at hz
  rwa [projectSuffixes_coe] at hz

private def shiftedWordGrading :
    InternalGrading K (TensorWords K (BarPaths.Edges (Q := Q) (label X A Y))) (ZMod 2) :=
  (JainFirst.HochschildBar.wordGrading (taggedEdgeGrading X A Y)).shift 1

private theorem full_pure_homogeneous {N : ℕ} (n : Fin (N + 1))
    (x : BarPaths.Tuple (Q := Q) (label X A Y) (suffixPath (n.val + 1)))
    (g : Fin (n.val + 1) → ZMod 2) (hx : ∀ j, x j ∈ (Q.grading _ _).piece (g j)) :
    suffixFullInclusion X A Y N (suffixPure X A Y n x) ∈
      (shiftedWordGrading X A Y).piece (JainFirst.HochschildBar.suspDeg g - 1) := by
  rw [suffixFullInclusion_pure]
  dsimp only [shiftedWordGrading]
  rw [InternalGrading.shift_piece, sub_add_cancel]
  exact JainFirst.HochschildBar.of_tprod_mem_wordGrading (taggedEdgeGrading X A Y)
    (BarPaths.letters (label X A Y) (suffixPath (n.val + 1)) x) g fun j ↦
      edgeIn_mem_taggedEdgeGrading X A Y
        (BarPaths.edge (suffixPath (n.val + 1)) j) (g j) (x j) (hx j)

private theorem range_suffixFullInclusion_homogeneous (N : ℕ) :
    DirectSum.SetLike.IsHomogeneous (shiftedWordGrading (Q := Q) X A Y).piece
      (LinearMap.range (suffixFullInclusion X A Y N)) := by
  let f := suffixFullInclusion (Q := Q) X A Y N
  have hspan : Submodule.span K (f '' homogeneousSuffixes X A Y N) = LinearMap.range f := by
    rw [← Submodule.map_span, span_homogeneousSuffixes, Submodule.map_top]
  rw [← hspan]
  apply InternalGrading.isHomogeneous_span
  rintro _ ⟨z, ⟨n, x, g, hx, rfl⟩, rfl⟩
  exact ⟨_, full_pure_homogeneous X A Y n x g hx⟩

/-- The parity grading on the actual finite suffix module, with all endomorphisms suspended. -/
def suffixGrading (N : ℕ) : InternalGrading K (suffixes (Q := Q) X A Y N) (ZMod 2) where
  piece p := ((shiftedWordGrading X A Y).piece p).comap (suffixFullInclusion X A Y N)
  isInternal := DirectSum.isInternal_comap (shiftedWordGrading X A Y).piece _
    (suffixFullInclusion X A Y N) (suffixFullInclusion_injective X A Y N)
    (fun _ _ ↦ Iff.rfl) fun p z ↦
      range_suffixFullInclusion_homogeneous X A Y N p ⟨z, rfl⟩

/-- A homogeneous pure suffix has parity given by the suspended tuple with one shift removed. -/
theorem suffixPure_mem_suffixGrading {N : ℕ} (n : Fin (N + 1))
    (x : BarPaths.Tuple (Q := Q) (label X A Y) (suffixPath (n.val + 1)))
    (g : Fin (n.val + 1) → ZMod 2) (hx : ∀ j, x j ∈ (Q.grading _ _).piece (g j)) :
    suffixPure X A Y n x ∈
      (suffixGrading X A Y N).piece (JainFirst.HochschildBar.suspDeg g - 1) :=
  full_pure_homogeneous X A Y n x g hx

private theorem homogeneous_of_span {M E : Type*} [AddCommMonoid M] [Module K M]
    [AddCommMonoid E] [Module K E] (G : InternalGrading K M (ZMod 2))
    (H : InternalGrading K E (ZMod 2)) (f : M →ₗ[K] E) (r : ZMod 2)
    (S : Set M) (hspan : Submodule.span K S = ⊤)
    (hS : ∀ x ∈ S, ∃ p, x ∈ G.piece p ∧ f x ∈ H.piece (p + r)) :
    TauCeti.LinearMap.IsHomogeneous f G.piece H.piece r := by
  let := Module.addCommMonoidToAddCommGroup K (M := M)
  let := Module.addCommMonoidToAddCommGroup K (M := E)
  apply TauCeti.LinearMap.isHomogeneous_def.mpr
  intro p x hx
  let P := JainFirst.HochschildBar.pieceProj G p
  let R := JainFirst.HochschildBar.pieceProj H (p + r)
  have he : R ∘ₗ f = f ∘ₗ P := by
    apply (Submodule.linearMap_eq_iff_of_span_eq_top _ _ hspan).mpr
    rintro ⟨y, hy⟩
    obtain ⟨q, hq, hfq⟩ := hS y hy
    simp only [LinearMap.comp_apply, P, R,
      JainFirst.HochschildBar.pieceProj_of_mem G hq,
      JainFirst.HochschildBar.pieceProj_of_mem H hfq]
    by_cases h : q = p
    · simp only [h, ite_true]
    · rw [ite_eq_right h, ite_eq_right (fun he ↦ h (add_right_cancel he)), map_zero]
  have he' : R (f x) = f x := by
    simpa only [LinearMap.comp_apply, P,
      JainFirst.HochschildBar.pieceProj_of_mem G hx, ite_true] using
        LinearMap.congr_fun he x
  rw [← he']
  exact JainFirst.HochschildBar.pieceProj_mem H _ _

private theorem full_word_homogeneous {n : ℕ} (hn : 0 < n) (p : Fin (n + 1) → Fin 3)
    (x : BarPaths.Tuple (Q := Q) (label X A Y) p) (g : Fin n → ZMod 2)
    (hx : ∀ j, x j ∈ (Q.grading _ _).piece (g j)) :
    TensorWords.reducedInclusion K _ (BarPaths.word (label X A Y) hn p x) ∈
      (shiftedWordGrading X A Y).piece (JainFirst.HochschildBar.suspDeg g - 1) := by
  rw [BarPaths.word, TensorWords.reducedInclusion_of]
  dsimp only [shiftedWordGrading]
  rw [InternalGrading.shift_piece, sub_add_cancel]
  exact JainFirst.HochschildBar.of_tprod_mem_wordGrading (taggedEdgeGrading X A Y)
    (BarPaths.letters (label X A Y) p x) g fun j ↦
      edgeIn_mem_taggedEdgeGrading X A Y (BarPaths.edge p j) (g j) (x j) (hx j)

private theorem suspDeg_eq_sub {n : ℕ} (g : Fin n → ZMod 2) :
    JainFirst.HochschildBar.suspDeg g = (∑ j, g j) - (n : ZMod 2) := by
  rw [JainFirst.HochschildBar.suspDeg, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

variable [CharP K 2] (C : AInfinityCategory Q)

private theorem suffixDifferential_pure_mem {N : ℕ} (n : Fin (N + 1))
    (x : BarPaths.Tuple (Q := Q) (label X A Y) (suffixPath (n.val + 1)))
    (g : Fin (n.val + 1) → ZMod 2) (hx : ∀ j, x j ∈ (Q.grading _ _).piece (g j)) :
    suffixDifferential X A Y C N (suffixPure X A Y n x) ∈
      (suffixGrading X A Y N).piece (JainFirst.HochschildBar.suspDeg g - 1 + 1) := by
  change TensorWords.reducedInclusion K _ (BarPaths.differential C (label X A Y)
    (embedSuffix X A Y n.val (PiTensorProduct.tprod K x))) ∈
      (shiftedWordGrading X A Y).piece _
  rw [embedSuffix_tprod, BarPaths.differential_word, map_sum]
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  let a := t.toBlock
  have hg := BarPaths.sum_collapsedDegrees a g
  have hdeg : JainFirst.HochschildBar.suspDeg (BarPaths.collapsedDegrees a g) - 1 =
      JainFirst.HochschildBar.suspDeg g - 1 + 1 := by
    rw [suspDeg_eq_sub, suspDeg_eq_sub, hg]
    abel
  rw [← hdeg]
  exact full_word_homogeneous X A Y _ _ _ (BarPaths.collapsedDegrees a g)
    (BarPaths.collapse_mem_piece C _ _ x g hx a)

set_option maxHeartbeats 800000 in
/-- The suffix differential raises the parity of the actual suffix grading by one. -/
theorem suffixDifferential_isHomogeneous (N : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (suffixDifferential X A Y C N)
      (suffixGrading X A Y N).piece (suffixGrading X A Y N).piece (1 : ZMod 2) := by
  refine homogeneous_of_span (K := K) (suffixGrading (Q := Q) X A Y N)
    (suffixGrading (Q := Q) X A Y N) (suffixDifferential X A Y C N) 1
    (homogeneousSuffixes (Q := Q) X A Y N) (span_homogeneousSuffixes X A Y N) ?_
  rintro z ⟨n, x, g, hx, rfl⟩
  exact ⟨_, suffixPure_mem_suffixGrading X A Y n x g hx,
    suffixDifferential_pure_mem X A Y C n x g hx⟩

omit [CharP K 2] in
/-- Projection to the final arrow preserves the suspended suffix parity. -/
theorem suffixOutput_isHomogeneous (N : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (suffixOutput (Q := Q) X A Y N)
      (suffixGrading X A Y N).piece (Q.grading A Y).piece (0 : ZMod 2) := by
  refine homogeneous_of_span (K := K) (suffixGrading (Q := Q) X A Y N)
    (Q.grading A Y) (suffixOutput X A Y N) 0
    (homogeneousSuffixes X A Y N) (span_homogeneousSuffixes X A Y N) ?_
  rintro z ⟨n, x, g, hx, rfl⟩
  refine ⟨_, suffixPure_mem_suffixGrading X A Y n x g hx, ?_⟩
  by_cases hn : n.val = 0
  · rcases n with ⟨n, hN⟩
    dsimp at hn
    subst n
    have hdeg : JainFirst.HochschildBar.suspDeg g - 1 = g 0 := by
      simp [JainFirst.HochschildBar.suspDeg]
    rw [hdeg, add_zero]
    change (ReducedTensorWords.letter K _ (embedSuffix X A Y 0
      (PiTensorProduct.tprod K x))) (1, 2) ∈ (Q.grading A Y).piece (g 0)
    rw [embedSuffix_tprod, BarPaths.word_one, ReducedTensorWords.letter_ofLetter]
    simpa [BarPaths.edgeIn, suffixPath] using hx (0 : Fin 1)
  · have hout : suffixOutput X A Y N (suffixPure X A Y n x) = 0 := by
      change (ReducedTensorWords.letter K _ (embedSuffix X A Y n.val
        (PiTensorProduct.tprod K x))) (1, 2) = 0
      rw [embedSuffix_tprod, BarPaths.word, ReducedTensorWords.letter_apply,
        ReducedTensorWords.component_of_of_ne, map_zero]
      · rfl
      · intro he
        have := congrArg Subtype.val he
        change n.val + 1 = 1 at this
        omega
    rw [hout]
    exact Submodule.zero_mem _

end JainFirst.AInfinityCategory.TwoSidedBar
