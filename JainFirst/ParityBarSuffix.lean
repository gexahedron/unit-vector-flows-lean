module

public import JainFirst.ParityTwoSidedBar
public import Mathlib.LinearAlgebra.Basis.Defs
import all JainFirst.ParityBarPaths
import all JainFirst.ParityTwoSidedBar
import all JainFirst.CurvedAInfinity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Finiteness.Lattice

/-!
# The coefficient modules for finite bar truncations

A cut after the first arrow in a two-sided bar chain leaves a word of endomorphisms
of `A` followed by an arrow from `A` to the target. The span of these suffixes up to a fixed
length is finite-dimensional when the two constituent Hom modules are finite-dimensional.
The bar differential restricts to this span. The first-arrow cut gives the matrix entries
that remove the first endomorphism in a suffix.
-/

public noncomputable section

open scoped BigOperators DirectSum TensorProduct
open TauCeti ReducedTensorWords

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

section Rings

variable {K : Type w} [CommRing K] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (X A Y : O)

/-- The tagged path of a suffix, consisting of arrows at `A` followed by an arrow to `Y`. -/
def suffixPath (n : ℕ) (j : Fin (n + 1)) : Fin 3 :=
  if j.val = n then 2 else 1

private theorem outerPath_suffixPath {n : ℕ} (b : AInfinityBlock n) (hb : 0 < b.length) :
    b.outerPath (suffixPath n) = suffixPath b.outerArity := by
  have h := b.arity
  have ho : b.outerArity = b.start + 1 + b.tail := rfl
  funext j
  have hj := j.isLt
  unfold AInfinityBlock.outerPath
  simp only [suffixPath]
  split
  · rename_i hstart
    rw [ite_eq_right (by omega : j.val ≠ n), ite_eq_right (by omega : j.val ≠ b.outerArity)]
  · rename_i hstart
    have he : j.val + b.length - 1 = n ↔ j.val = b.outerArity := by omega
    simp only [he]

private abbrev SuffixLength (n : ℕ) :=
  ⨂[K] j : Fin (n + 1), BarPaths.EdgeHom (Q := Q) (label X A Y)
    (BarPaths.edge (suffixPath (n + 1)) j)

private def embedSuffix (n : ℕ) :
    SuffixLength (Q := Q) X A Y n →ₗ[K] TaggedWords (Q := Q) X A Y :=
  ReducedTensorWords.of K _ ⟨n + 1, by omega⟩ ∘ₗ
    PiTensorProduct.map (fun j ↦ BarPaths.edgeIn (label X A Y)
      (BarPaths.edge (suffixPath (n + 1)) j))

/-- The module of suffix words with at most `N` endomorphisms before the last arrow. -/
def suffixes (N : ℕ) :
    Submodule K (ReducedTensorWords K (BarPaths.Edges (Q := Q) (label X A Y))) :=
  ⨆ n : Fin (N + 1), LinearMap.range (embedSuffix X A Y n.val)

private theorem embedSuffix_tprod {n : ℕ}
    (x : BarPaths.Tuple (Q := Q) (label X A Y) (suffixPath (n + 1))) :
    embedSuffix X A Y n (PiTensorProduct.tprod K x) =
      BarPaths.word (label X A Y) (by omega) (suffixPath (n + 1)) x := by
  simp only [embedSuffix, LinearMap.comp_apply, PiTensorProduct.map_tprod]
  rfl

private theorem word_mem_suffixes {n N : ℕ} {p : Fin (n + 1) → Fin 3} (hp : p = suffixPath n)
    (hn : 0 < n) (hN : n ≤ N + 1) (x : BarPaths.Tuple (Q := Q) (label X A Y) p) :
    BarPaths.word (label X A Y) hn p x ∈ suffixes X A Y N := by
  subst p
  cases n with
  | zero => omega
  | succ k =>
    rw [← embedSuffix_tprod]
    exact (le_iSup (fun i : Fin (N + 1) ↦ LinearMap.range (embedSuffix X A Y i.val))
      ⟨k, by omega⟩) ⟨_, rfl⟩

private theorem right_subword_mem_suffixes {n N c : ℕ} (hc : 0 < c ∧ c < n)
    (hN : n ≤ N + 2) (p : Fin (n + 1) → Fin 3)
    (hp : ∀ j, 0 < (j : Fin (n + 1)).val → p j = suffixPath n j)
    (x : BarPaths.Tuple (Q := Q) (label X A Y) p) :
    subword K (BarPaths.letters (label X A Y) p x) c (n - c) ∈ suffixes X A Y N := by
  let b : AInfinityBlock n :=
    ⟨⟨n - c, by omega⟩, ⟨c, by change c < n - (n - c) + 1; omega⟩⟩
  have hb : 0 < b.length := by change 0 < n - c; omega
  have hshape : b.innerPath p = suffixPath b.length := by
    funext j
    have he : c + j.val = n ↔ j.val = n - c := by omega
    change p (⟨c + j.val, by have := j.isLt; change j.val < n - c + 1 at this; omega⟩ :
      Fin (n + 1)) = suffixPath (n - c) j
    rw [hp _ (by dsimp; omega)]
    simp only [suffixPath, he]
  have hword := BarPaths.subword_eq_word (label X A Y) p x b hb
  change subword K (BarPaths.letters (label X A Y) p x) c (n - c) = _ at hword
  rw [hword]
  exact word_mem_suffixes X A Y hshape hb (by change n - c ≤ N + 1; omega) _

set_option maxHeartbeats 800000 in
/-- If the endomorphisms and the final Hom have finite rank, so does the suffix module. -/
theorem finite_suffixes (N : ℕ) [Module.Finite K (Q.hom A A)] [Module.Finite K (Q.hom A Y)] :
    Module.Finite K (suffixes (Q := Q) X A Y N) := by
  let S (n : Fin (N + 1)) : Submodule K (TaggedWords (Q := Q) X A Y) :=
    LinearMap.range (embedSuffix X A Y n.val)
  have hS (n : Fin (N + 1)) : Module.Finite K (S n) := by
    let H (j : Fin (n.val + 1)) : Type v :=
      BarPaths.EdgeHom (Q := Q) (label X A Y) (BarPaths.edge (suffixPath (n.val + 1)) j)
    have hEdge {i j : Fin 3} (hi : i = 1) (hj : j = 1 ∨ j = 2) :
        Module.Finite K (BarPaths.EdgeHom (Q := Q) (label X A Y) (i, j)) := by
      subst i
      rcases hj with rfl | rfl
      · exact inferInstanceAs (Module.Finite K (Q.hom A A))
      · exact inferInstanceAs (Module.Finite K (Q.hom A Y))
    have hH (j : Fin (n.val + 1)) : Module.Finite K (H j) := by
      have h₁ : j.castSucc.val ≠ n.val + 1 := by
        have := j.isLt
        exact Nat.ne_of_lt this
      apply hEdge
      · exact ite_eq_right h₁
      · unfold suffixPath
        split <;> simp
    have ht : Module.Finite K (SuffixLength (Q := Q) X A Y n.val) :=
      @PiTensorProduct.finite K _ (Fin (n.val + 1)) _ H _ _ hH
    exact @Module.Finite.range K (SuffixLength (Q := Q) X A Y n.val)
      (TaggedWords (Q := Q) X A Y) _ _ _ _ _ ht (embedSuffix X A Y n.val)
  change Module.Finite K ↥(⨆ n : Fin (N + 1), S n)
  exact @Submodule.finite_iSup K (TaggedWords (Q := Q) X A Y) _ _ _ (Fin (N + 1)) _ S hS

section Differential

variable [CharP K 2] (C : AInfinityCategory Q)

private theorem differential_mem_suffixes {N : ℕ} {w : TaggedWords (Q := Q) X A Y}
    (hw : w ∈ suffixes X A Y N) :
    BarPaths.differential C (label X A Y) w ∈ suffixes X A Y N := by
  refine (iSup_le ?_ : suffixes X A Y N ≤
    (suffixes X A Y N).comap (BarPaths.differential C (label X A Y))) hw
  intro n
  rintro _ ⟨z, rfl⟩
  change BarPaths.differential C (label X A Y) (embedSuffix X A Y n.val z) ∈ suffixes X A Y N
  induction z using PiTensorProduct.induction_on with
  | smul_tprod a x =>
    simp only [map_smul, embedSuffix_tprod, BarPaths.differential_word]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ ↦ ?_)
    let b := s.toBlock
    have h := b.arity
    have hb : 0 < b.length := Nat.succ_pos _
    have hN : b.outerArity ≤ N + 1 := by
      have hn := n.isLt
      dsimp only [AInfinityBlock.outerArity]
      omega
    exact word_mem_suffixes X A Y (outerPath_suffixPath b hb) _ hN _
  | add z z' hz hz' =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hz hz'

/-- The square-zero bar differential restricted to the finite suffix module. -/
def suffixDifferential (N : ℕ) : Module.End K (suffixes (Q := Q) X A Y N) :=
  (BarPaths.differential C (label X A Y) ∘ₗ (suffixes X A Y N).subtype).codRestrict _
    fun w ↦ differential_mem_suffixes X A Y C w.property

/-- The differential on the suffix module squares to zero. -/
theorem suffixDifferential_square (N : ℕ) :
    suffixDifferential X A Y C N ∘ₗ suffixDifferential X A Y C N = 0 := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  change BarPaths.differential C (label X A Y)
    (BarPaths.differential C (label X A Y) w.val) = 0
  have key : suffixes (Q := Q) X A Y N ≤
      LinearMap.ker (BarPaths.differential C (label X A Y) ∘ₗ
        BarPaths.differential C (label X A Y)) := by
    apply iSup_le
    intro n
    rintro _ ⟨z, rfl⟩
    change BarPaths.differential C (label X A Y)
      (BarPaths.differential C (label X A Y) (embedSuffix X A Y n.val z)) = 0
    induction z using PiTensorProduct.induction_on with
    | smul_tprod a x =>
      simp only [map_smul, embedSuffix_tprod, BarPaths.differential_square_word, smul_zero]
    | add x y hx hy =>
      simp only [map_add, hx, hy, add_zero]
  exact key w.property

end Differential

/-- Project a labelled word to its one-letter component with the given endpoints. -/
def readArrow (e : Fin 3 × Fin 3) :
    ReducedTensorWords K (BarPaths.Edges (Q := Q) (label X A Y)) →ₗ[K]
      BarPaths.EdgeHom (Q := Q) (label X A Y) e :=
  LinearMap.proj e ∘ₗ letter K _

end Rings

section Field

variable {K : Type w} [Field K] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (X A Y : O)

private def chooseProjection {M : Type*} [AddCommGroup M] [Module K M] (S : Submodule K M) :
    {f : M →ₗ[K] S // ∀ z : S, f z.val = z} :=
  ⟨S.projectionOnto (Classical.choose S.exists_isCompl) (Classical.choose_spec S.exists_isCompl),
    Submodule.projectionOnto_apply_left (Classical.choose_spec S.exists_isCompl)⟩

private abbrev suffixProjection (N : ℕ) :=
  chooseProjection (K := K) (M := TaggedWords (Q := Q) X A Y) (suffixes X A Y N)

/-- A linear projection onto the finite suffix module, chosen using a vector-space complement. -/
def projectSuffixes (N : ℕ) :
    ReducedTensorWords K (BarPaths.Edges (Q := Q) (label X A Y)) →ₗ[K]
      suffixes (Q := Q) X A Y N :=
  (suffixProjection (Q := Q) X A Y N).val

/-- The projection fixes each suffix in the finite module. -/
theorem projectSuffixes_coe (N : ℕ) (w : suffixes (Q := Q) X A Y N) :
    projectSuffixes X A Y N
      (w : ReducedTensorWords K (BarPaths.Edges (Q := Q) (label X A Y))) = w :=
  (suffixProjection (Q := Q) X A Y N).property w

private def firstCutAt (N : ℕ) (e : Fin 3 × Fin 3) :
    TaggedWords (Q := Q) X A Y →ₗ[K]
      BarPaths.EdgeHom (Q := Q) (label X A Y) e ⊗[K] suffixes (Q := Q) X A Y N :=
  TensorProduct.map (readArrow X A Y e) (projectSuffixes X A Y N) ∘ₗ deconcatenation K _

private theorem firstCutAt_word {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (e : Fin 3 × Fin 3)
    (p : Fin (n + 1) → Fin 3) (x : BarPaths.Tuple (Q := Q) (label X A Y) p) :
    let z := BarPaths.letters (label X A Y) p x
    firstCutAt X A Y N e (BarPaths.word (label X A Y) (by omega) p x) =
      readArrow X A Y e (subword K z 0 1) ⊗ₜ[K]
        projectSuffixes X A Y N (subword K z 1 (n - 1)) := by
  intro z
  change TensorProduct.map (readArrow X A Y e) (projectSuffixes X A Y N)
    (deconcatenation K _
      (ReducedTensorWords.of K _ ⟨n, by omega⟩ (PiTensorProduct.tprod K z))) = _
  rw [of_tprod_eq_subword K (by omega), deconcatenation_subword, map_sum]
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Ioo.mpr ⟨Nat.zero_lt_one, by omega⟩)]
  · rw [TensorProduct.map_tmul, Nat.zero_add]
  · intro k _ hk
    rw [TensorProduct.map_tmul]
    have hz : readArrow X A Y e (subword K z 0 k) = 0 := by
      have h := letter_subword_of_ne_one K (BarPaths.Edges (Q := Q) (label X A Y)) z 0 hk
      simp only [readArrow, LinearMap.comp_apply, h, map_zero]
    rw [hz, TensorProduct.zero_tmul]

/-- The cut after the initial arrow in the two-sided bar construction. On the length-`N`
truncation its remaining words lie in the finite suffix module. -/
def firstCut (N : ℕ) :
    Chains (Q := Q) X A Y →ₗ[K] Q.hom X A ⊗[K] suffixes (Q := Q) X A Y N :=
  firstCutAt X A Y N (0, 1) ∘ₗ embed X A Y

/-- On a pure two-sided word, the first cut takes the first letter and the suffix. -/
theorem firstCut_pure (N : ℕ) {n : ℕ}
    (x : BarPaths.Tuple (Q := Q) (label X A Y) (path (n + 2))) :
    let z := BarPaths.letters (label X A Y) (path (n + 2)) x
    firstCut X A Y N (pure X A Y x) =
      readArrow X A Y (0, 1) (subword K z 0 1) ⊗ₜ[K]
        projectSuffixes X A Y N (subword K z 1 (n + 1)) := by
  intro z
  change firstCutAt X A Y N (0, 1) (embed X A Y (pure X A Y x)) = _
  rw [embed_pure]
  exact firstCutAt_word X A Y (by omega) N (0, 1) _ x

/-- Remove the first endomorphism of a suffix via deconcatenation. -/
def stripSuffix (N : ℕ) : suffixes (Q := Q) X A Y N →ₗ[K]
    Q.hom A A ⊗[K] suffixes (Q := Q) X A Y N :=
  firstCutAt X A Y N (1, 1) ∘ₗ (suffixes X A Y N).subtype

/-- Projection onto a suffix of length one gives the final arrow to the target. -/
def suffixOutput (N : ℕ) : suffixes (Q := Q) X A Y N →ₗ[K] Q.hom A Y :=
  readArrow X A Y (1, 2) ∘ₗ (suffixes X A Y N).subtype

variable [CharP K 2] (C : AInfinityCategory Q)

private theorem projectSuffixes_differential (N : ℕ)
    (w : TaggedWords (Q := Q) X A Y) (hw : w ∈ suffixes X A Y N) :
    projectSuffixes X A Y N (BarPaths.differential C (label X A Y) w) =
      suffixDifferential X A Y C N (projectSuffixes X A Y N w) := by
  let z : suffixes (Q := Q) X A Y N := ⟨w, hw⟩
  change projectSuffixes X A Y N (suffixDifferential X A Y C N z).val =
    suffixDifferential X A Y C N (projectSuffixes X A Y N z.val)
  simp only [projectSuffixes_coe]

private theorem map_cut_right_differential {n N : ℕ} (hn : 0 < n) (hN : n ≤ N + 2)
    (e : Fin 3 × Fin 3) (p : Fin (n + 1) → Fin 3)
    (hp : ∀ j, 0 < (j : Fin (n + 1)).val → p j = suffixPath n j)
    (x : BarPaths.Tuple (Q := Q) (label X A Y) p) :
    let D := BarPaths.differential C (label X A Y)
    let q := projectSuffixes (Q := Q) X A Y N
    let r := readArrow (Q := Q) X A Y e
    let z := deconcatenation K _ (BarPaths.word (label X A Y) hn p x)
    TensorProduct.map r (q ∘ₗ D) z =
      TensorProduct.map r (suffixDifferential X A Y C N ∘ₗ q) z :=
  by
    dsimp only
    rw [BarPaths.word, of_tprod_eq_subword K hn, deconcatenation_subword, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ioo] at hk
    simp only [TensorProduct.map_tmul, Nat.zero_add, LinearMap.comp_apply]
    rw [projectSuffixes_differential X A Y C N _
      (right_subword_mem_suffixes X A Y hk hN p hp x)]

private theorem map_cut_suffix_differential (N : ℕ) (e : Fin 3 × Fin 3)
    (w : suffixes (Q := Q) X A Y N) :
    let D := BarPaths.differential C (label X A Y)
    let q := projectSuffixes (Q := Q) X A Y N
    let r := readArrow (Q := Q) X A Y e
    let z := deconcatenation K _ w.val
    TensorProduct.map r (q ∘ₗ D) z =
      TensorProduct.map r (suffixDifferential X A Y C N ∘ₗ q) z :=
  by
    intro D q r z
    let L := TensorProduct.map r (q ∘ₗ D) ∘ₗ deconcatenation K _
    let R := TensorProduct.map r (suffixDifferential X A Y C N ∘ₗ q) ∘ₗ deconcatenation K _
    have h : suffixes (Q := Q) X A Y N ≤ LinearMap.ker (L - R) := by
      apply iSup_le
      intro k
      rintro _ ⟨a, rfl⟩
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      induction a using PiTensorProduct.induction_on with
      | smul_tprod c x =>
        simp only [map_smul, embedSuffix_tprod]
        congr 1
        exact map_cut_right_differential X A Y C (by omega) (by have := k.isLt; omega)
          e (suffixPath (k.val + 1)) (fun _ _ ↦ rfl) x
      | add x y hx hy => simp only [map_add, hx, hy]
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (h w.property))

/-- Cut a suffix at every internal position, then apply the path operation to the prefix. -/
def evaluateSuffixPrefixes (N : ℕ) :
    suffixes (Q := Q) X A Y N →ₗ[K] Q.hom A A ⊗[K] suffixes (Q := Q) X A Y N :=
  TensorProduct.map (LinearMap.proj (1, 1) ∘ₗ BarPaths.taylor C (label X A Y))
    (projectSuffixes X A Y N) ∘ₗ deconcatenation K _ ∘ₗ (suffixes X A Y N).subtype

/-- The two ways to apply the suffix differential before or after a first-letter deletion
sum to evaluation of all prefixes. This is the coefficient identity for the twisting matrix. -/
theorem stripSuffix_differential (N : ℕ) (w : suffixes (Q := Q) X A Y N) :
    stripSuffix X A Y N (suffixDifferential X A Y C N w) +
        (suffixDifferential X A Y C N).lTensor (Q.hom A A) (stripSuffix X A Y N w) =
      evaluateSuffixPrefixes X A Y C N w := by
  let D := BarPaths.differential C (label X A Y)
  let q := projectSuffixes (Q := Q) X A Y N
  let r : TaggedWords (Q := Q) X A Y →ₗ[K] Q.hom A A := readArrow X A Y (1, 1)
  let z := deconcatenation K _ w.val
  let d := suffixDifferential X A Y C N
  let π : BarPaths.Edges (Q := Q) (label X A Y) →ₗ[K] Q.hom A A := LinearMap.proj (1, 1)
  have hD : IsCoderivation K D := isCoderivation_coderiv K _
  have hπ : r ∘ₗ D = π ∘ₗ BarPaths.taylor C (label X A Y) := by
    change (π ∘ₗ letter K _) ∘ₗ coderiv K (BarPaths.taylor C (label X A Y)) = _
    rw [LinearMap.comp_assoc, letter_comp_coderiv]
  have hsum : stripSuffix X A Y N (d w) =
      evaluateSuffixPrefixes X A Y C N w + d.lTensor (Q.hom A A) (stripSuffix X A Y N w) := by
    change TensorProduct.map r q (deconcatenation K _ (D w.val)) =
      TensorProduct.map (π ∘ₗ BarPaths.taylor C (label X A Y)) q z +
        d.lTensor (Q.hom A A) (TensorProduct.map r q z)
    rw [hD.deconcatenation_apply, map_add, LinearMap.map_rTensor, LinearMap.map_lTensor, hπ]
    have hh : TensorProduct.map r (q ∘ₗ D) z = TensorProduct.map r (d ∘ₗ q) z :=
      map_cut_suffix_differential X A Y C N (1, 1) w
    exact congrArg (fun x ↦ TensorProduct.map (π ∘ₗ BarPaths.taylor C (label X A Y)) q z + x)
      (hh.trans (LinearMap.lTensor_map (TaggedWords (Q := Q) X A Y) d r q z).symm)
  rw [hsum, add_assoc, BarPaths.add_self_eq_zero (K := K), add_zero]

/-- Applying the suffix differential and then keeping the final arrow evaluates the full
suffix by the original higher operation. -/
theorem suffixOutput_differential (N : ℕ) (w : suffixes (Q := Q) X A Y N) :
    suffixOutput X A Y N (suffixDifferential X A Y C N w) =
      (BarPaths.taylor C (label X A Y) w.val) (1, 2) := by
  change letter K _ (BarPaths.differential C (label X A Y) w.val) (1, 2) = _
  rw [BarPaths.differential, letter_coderiv_apply]

private theorem map_cut_bar_differential (N : ℕ) (e : Fin 3 × Fin 3)
    (b : Chains (Q := Q) X A Y) (hb : b ∈ lengthFiltration X A Y N) :
    let D := BarPaths.differential C (label X A Y)
    let q := projectSuffixes (Q := Q) X A Y N
    let r := readArrow (Q := Q) X A Y e
    let z := deconcatenation K _ (embed X A Y b)
    TensorProduct.map r (q ∘ₗ D) z =
      TensorProduct.map r (suffixDifferential X A Y C N ∘ₗ q) z := by
  classical
  intro D q r z
  let L := TensorProduct.map r (q ∘ₗ D) ∘ₗ deconcatenation K _ ∘ₗ embed X A Y
  let R := TensorProduct.map r (suffixDifferential X A Y C N ∘ₗ q) ∘ₗ
    deconcatenation K _ ∘ₗ embed X A Y
  change L b = R b
  have hl (n : ℕ) (hn : n ≤ N) (w : Length (Q := Q) X A Y n) :
      L (DirectSum.lof K ℕ _ n w) = R (DirectSum.lof K ℕ _ n w) := by
    induction w using PiTensorProduct.induction_on with
    | smul_tprod a x =>
      simp only [map_smul]
      congr 1
      change TensorProduct.map r (q ∘ₗ D) (deconcatenation K _ (embed X A Y (pure X A Y x))) =
        TensorProduct.map r (suffixDifferential X A Y C N ∘ₗ q)
          (deconcatenation K _ (embed X A Y (pure X A Y x)))
      rw [embed_pure]
      exact map_cut_right_differential X A Y C (by omega) (by omega) e _ (fun j hj ↦ by
        unfold path suffixPath
        rw [ite_eq_right (by omega : j.val ≠ 0)]) x
    | add x y hx hy => simp only [map_add, hx, hy]
  have hs : (∑ n ∈ b.support, DirectSum.lof K ℕ _ n (b n)) = b :=
    DirectSum.sum_support_of b
  rw [← hs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n hn ↦ hl n (le_of_not_gt ?_) _
  intro h
  exact (DFinsupp.mem_support_iff.mp hn) (hb n h)

/-- Cut a two-sided word at every internal position and apply the path operation to the prefix. -/
def evaluateBarPrefixes (N : ℕ) :
    Chains (Q := Q) X A Y →ₗ[K] Q.hom X A ⊗[K] suffixes (Q := Q) X A Y N :=
  TensorProduct.map (LinearMap.proj (0, 1) ∘ₗ BarPaths.taylor C (label X A Y))
    (projectSuffixes X A Y N) ∘ₗ deconcatenation K _ ∘ₗ embed X A Y

/-- The differential after the first-arrow cut has the prefix action and the differential on
suffixes. The length bound ensures every right half lies in the chosen finite module. -/
theorem firstCut_differential (N : ℕ) (b : Chains (Q := Q) X A Y)
    (hb : b ∈ lengthFiltration X A Y N) :
    firstCut X A Y N (differential C X A Y b) =
      evaluateBarPrefixes X A Y C N b +
        (suffixDifferential X A Y C N).lTensor (Q.hom X A) (firstCut X A Y N b) := by
  let D := BarPaths.differential C (label X A Y)
  let r : TaggedWords (Q := Q) X A Y →ₗ[K] Q.hom X A := readArrow X A Y (0, 1)
  let q := projectSuffixes (Q := Q) X A Y N
  let d := suffixDifferential X A Y C N
  let z := deconcatenation K _ (embed X A Y b)
  let π : BarPaths.Edges (Q := Q) (label X A Y) →ₗ[K] Q.hom X A := LinearMap.proj (0, 1)
  have hπ : r ∘ₗ D = π ∘ₗ BarPaths.taylor C (label X A Y) := by
    change (π ∘ₗ letter K _) ∘ₗ coderiv K (BarPaths.taylor C (label X A Y)) = _
    rw [LinearMap.comp_assoc, letter_comp_coderiv]
  change TensorProduct.map r q (deconcatenation K _ (embed X A Y (differential C X A Y b))) =
    TensorProduct.map (π ∘ₗ BarPaths.taylor C (label X A Y)) q z +
      d.lTensor (Q.hom X A) (TensorProduct.map r q z)
  rw [deconcatenation_differential, map_add, LinearMap.map_rTensor, LinearMap.map_lTensor, hπ]
  have hh : TensorProduct.map r (q ∘ₗ D) z = TensorProduct.map r (d ∘ₗ q) z :=
    map_cut_bar_differential X A Y C N (0, 1) b hb
  exact congrArg (fun x ↦ TensorProduct.map (π ∘ₗ BarPaths.taylor C (label X A Y)) q z + x)
    (hh.trans (LinearMap.lTensor_map (TaggedWords (Q := Q) X A Y) d r q z).symm)

variable {N l : ℕ} (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N))

/-- The proposed twisting entry of the finite bar object. Its scalar part applies the suffix
differential, and its other part removes the first endomorphism. -/
def suffixTwisting (unit : Q.hom A A) (i j : Fin l) : Q.hom A A :=
  b.repr (suffixDifferential X A Y C N (b i)) j • unit +
    TensorProduct.rid K (Q.hom A A)
      (TensorProduct.map LinearMap.id (b.coord j) (stripSuffix X A Y N (b i)))

/-- The incoming row in suffix basis coordinates, obtained by cutting off the first arrow. -/
def suffixInput (z : Chains (Q := Q) X A Y) (i : Fin l) : Q.hom X A :=
  TensorProduct.rid K (Q.hom X A)
    (TensorProduct.map LinearMap.id (b.coord i) (firstCut X A Y N z))

end Field

end JainFirst.AInfinityCategory.TwoSidedBar
