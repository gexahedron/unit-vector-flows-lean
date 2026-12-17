module

public import JainFirst.ParityBarPaths
public import JainFirst.AInfinityCohomology
public import Mathlib.LinearAlgebra.Quotient.Basic
import all JainFirst.ParityBarPaths
import all JainFirst.CurvedAInfinity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# The parity two-sided bar complex at an object

The length-`n` summand is the tensor product of the morphisms on the path
`X ⟶ A ⟶ ⋯ ⟶ A ⟶ Y` with `n` middle arrows. The differential collapses each
nonempty proper consecutive block and the evaluation collapses the whole path.
The path coderivation proves both the square-zero and evaluation chain identities.
-/

public noncomputable section

open scoped BigOperators DirectSum TensorProduct
open TauCeti ReducedTensorWords

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (X A Y : O)

/-- Labels for the source, middle object and target. -/
abbrev label : Fin 3 → O := ![X, A, Y]

/-- The tagged path of a given total arity. All interior vertices have label `1`. -/
def path (n : ℕ) (j : Fin (n + 1)) : Fin 3 :=
  if j.val = 0 then 0 else if j.val = n then 2 else 1

private theorem path_start (n : ℕ) : path n 0 = 0 := by simp [path]

private theorem path_end {n : ℕ} (hn : 0 < n) : path n (Fin.last n) = 2 := by
  simp [path, Nat.ne_of_gt hn]

private theorem outerPath_eq_path {n : ℕ} (b : AInfinityBlock n) (hb : 0 < b.length) :
    b.outerPath (path n) = path b.outerArity := by
  have ha := b.arity
  have ho : b.outerArity = b.start + 1 + b.tail := rfl
  funext j
  have hj := j.isLt
  unfold AInfinityBlock.outerPath
  simp only [path]
  split
  · rename_i hs
    rw [ite_eq_right (by omega : j.val ≠ n), ite_eq_right (by omega : j.val ≠ b.outerArity)]
  · rename_i hs
    have he : j.val + b.length - 1 = n ↔ j.val = b.outerArity := by omega
    rw [ite_eq_right (by omega : j.val + b.length - 1 ≠ 0), ite_eq_right (by omega : j.val ≠ 0)]
    simp only [he]

/-- The summand with `n` middle arrows, presented as a finite indexed tensor product. -/
abbrev Length (n : ℕ) :=
  ⨂[K] j : Fin (n + 2), BarPaths.EdgeHom (Q := Q) (label X A Y)
    (BarPaths.edge (path (n + 2)) j)

/-- The direct sum over the lengths of the middle word. -/
abbrev Chains := ⨁ n : ℕ, Length (Q := Q) X A Y n

/-- A pure word in the length-`n` summand of the two-sided bar module. -/
def pure {n : ℕ} (x : BarPaths.Tuple (Q := Q) (label X A Y) (path (n + 2))) :
    Chains (Q := Q) X A Y :=
  DirectSum.lof K ℕ _ n (PiTensorProduct.tprod K x)

private abbrev TaggedEdges := BarPaths.Edges (Q := Q) (label X A Y)
private abbrev TaggedWords := ReducedTensorWords K (TaggedEdges (Q := Q) X A Y)

private def embedLength (n : ℕ) :
    Length (Q := Q) X A Y n →ₗ[K] TaggedWords (Q := Q) X A Y :=
  ReducedTensorWords.of K _ ⟨n + 2, by omega⟩ ∘ₗ
    PiTensorProduct.map (fun j ↦ BarPaths.edgeIn (label X A Y) (BarPaths.edge (path (n + 2)) j))

/-- Include the two-sided chains into the reduced tensor words on labelled edges. -/
def embed : Chains (Q := Q) X A Y →ₗ[K]
    ReducedTensorWords K (BarPaths.Edges (Q := Q) (label X A Y)) :=
  DirectSum.toModule K ℕ _ (embedLength X A Y)

private def projectLength (n : {n : ℕ // 0 < n}) :
    TensorPower K n.1 (TaggedEdges (Q := Q) X A Y) →ₗ[K] Chains (Q := Q) X A Y :=
  match n with
  | ⟨0, h⟩ => (Nat.not_lt_zero 0 h).elim
  | ⟨1, _⟩ => 0
  | ⟨k + 2, _⟩ => DirectSum.lof K ℕ _ k ∘ₗ
      PiTensorProduct.map (fun j ↦ LinearMap.proj (BarPaths.edge (path (k + 2)) j))

private def project : TaggedWords (Q := Q) X A Y →ₗ[K] Chains (Q := Q) X A Y :=
  DirectSum.toModule K _ _ (projectLength X A Y)

omit [CharP K 2] in
private theorem embed_pure {n : ℕ} (x : BarPaths.Tuple (Q := Q) (label X A Y) (path (n + 2))) :
    embed X A Y (pure X A Y x) = BarPaths.word (label X A Y) (by omega) (path (n + 2)) x := by
  simp only [embed, pure, DirectSum.toModule_lof, embedLength, LinearMap.comp_apply,
    PiTensorProduct.map_tprod, BarPaths.word]
  rfl

omit [CharP K 2] in
private theorem project_word {n : ℕ}
    (x : BarPaths.Tuple (Q := Q) (label X A Y) (path (n + 2))) :
    project X A Y (BarPaths.word (label X A Y) (by omega) (path (n + 2)) x) = pure X A Y x := by
  simp [project, BarPaths.word, ReducedTensorWords.of_def, DirectSum.toModule_lof,
    projectLength, BarPaths.letters, BarPaths.edgeIn, pure, LinearMap.proj_apply]

omit [CharP K 2] in
private theorem project_letter (a : TaggedEdges (Q := Q) X A Y) :
    project X A Y (ofLetter K _ a) = 0 := by
  rw [ofLetter_eq_of_tprod, project, ReducedTensorWords.toModule_of]
  rfl

omit [CharP K 2] in
private theorem hom_ext {M : Type*} [AddCommGroup M] [Module K M]
    {f g : Chains (Q := Q) X A Y →ₗ[K] M}
    (h : ∀ n (x : BarPaths.Tuple (Q := Q) (label X A Y) (path (n + 2))),
      f (pure X A Y x) = g (pure X A Y x)) : f = g := by
  apply DirectSum.linearMap_ext K
  intro n
  apply PiTensorProduct.ext
  ext x
  exact h n x

omit [CharP K 2] in
private theorem project_embed :
    project (Q := Q) X A Y ∘ₗ embed X A Y = LinearMap.id := by
  apply hom_ext (Q := Q) X A Y
  intro n x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, embed_pure, project_word]

omit [CharP K 2] in
/-- The inclusion of the two-sided chains into labelled words is injective. -/
theorem embed_injective : Function.Injective (embed (Q := Q) X A Y) := by
  intro a b hab
  have h := congrArg (project X A Y) hab
  change (project X A Y ∘ₗ embed X A Y) a = (project X A Y ∘ₗ embed X A Y) b at h
  rwa [project_embed] at h

private abbrev D := BarPaths.differential C (label X A Y)

/-- Collapse the proper nonempty blocks in a bar word. -/
def differential : Module.End K (Chains (Q := Q) X A Y) :=
  project X A Y ∘ₗ D C X A Y ∘ₗ embed X A Y

private def evaluateTagged : Chains (Q := Q) X A Y →ₗ[K] TaggedEdges (Q := Q) X A Y :=
  BarPaths.taylor C (label X A Y) ∘ₗ embed X A Y

/-- Evaluation collapses the entire bar word by the operation on the underlying path. -/
def evaluate : Chains (Q := Q) X A Y →ₗ[K] Q.hom X Y :=
  (LinearMap.proj (0, 2) : TaggedEdges (Q := Q) X A Y →ₗ[K] _) ∘ₗ evaluateTagged C X A Y

omit [CommRing K] [CharP K 2] X A Y in
private theorem endLabels {n : ℕ} (hn : 0 < n) :
    (path n 0, path n (Fin.last n)) = ((0 : Fin 3), (2 : Fin 3)) := by
  rw [path_start, path_end hn]

omit [CharP K 2] in
private theorem endProjection (a : Q.hom X Y) :
    (BarPaths.edgeIn (label X A Y) (0, 2) a) (0, 2) = a := by
  change (Pi.single (0, 2) a : TaggedEdges (Q := Q) X A Y) (0, 2) = a
  exact Pi.single_eq_same _ _

private theorem evaluateTagged_eq : evaluateTagged C X A Y =
    BarPaths.edgeIn (label X A Y) (0, 2) ∘ₗ evaluate C X A Y := by
  apply hom_ext (Q := Q) X A Y
  intro n x
  let z := evaluateTagged C X A Y (pure X A Y x)
  change z = BarPaths.edgeIn (label X A Y) (0, 2) (z (0, 2))
  have hz : z = BarPaths.edgeIn (label X A Y)
      (path (n + 2) 0, path (n + 2) (Fin.last (n + 2)))
        (C.m (n + 2) (label X A Y ∘ path (n + 2)) x) := by
    simp only [z, evaluateTagged, LinearMap.comp_apply, embed_pure, BarPaths.taylor_word]
  have h := BarPaths.edgeIn_project (label X A Y) (endLabels (n := n + 2) (by omega))
    (C.m (n + 2) (label X A Y ∘ path (n + 2)) x)
  rw [hz.trans h]
  exact congrArg (BarPaths.edgeIn (label X A Y) (0, 2)) (endProjection X A Y _).symm

/-- Evaluation on a pure tensor is the original operation on the entire path. -/
theorem evaluate_pure {n : ℕ} (x : BarPaths.Tuple (Q := Q) (label X A Y) (path (n + 2))) :
    evaluate C X A Y (pure X A Y x) =
      Q.π X Y (C.m.extend (label X A Y ∘ path (n + 2)) (fun j ↦ Q.ι _ _ (x j))) := by
  let p := path (n + 2)
  have h := BarPaths.edgeIn_project (label X A Y) (endLabels (n := n + 2) (by omega))
    (C.m (n + 2) (label X A Y ∘ p) x)
  change (BarPaths.taylor C (label X A Y) (embed X A Y (pure X A Y x))) (0, 2) = _
  rw [embed_pure, BarPaths.taylor_word, h]
  simp only [BarPaths.edgeIn, LinearMap.coe_single, Pi.single_eq_same]
  exact congrArg (Q.π X Y) (C.m.extend_included (label X A Y ∘ p) x).symm

omit [CharP K 2] in
private theorem split_project_word {n : ℕ} {p : Fin (n + 1) → Fin 3} (hp : p = path n)
    (hn : 0 < n) (x : BarPaths.Tuple (Q := Q) (label X A Y) p) :
    let z := BarPaths.word (label X A Y) hn p x
    embed X A Y (project X A Y z) + ofLetter K _ (letter K _ z) = z := by
  subst p
  rcases n with _ | (_ | n)
  · omega
  · dsimp only
    rw [BarPaths.word_one, project_letter, map_zero, zero_add, letter_ofLetter]
  · dsimp only
    rw [project_word, embed_pure]
    suffices letter K _ (BarPaths.word (label X A Y) hn (path (n + 2)) x) = 0 by
      rw [this, map_zero, add_zero]
    rw [BarPaths.word, letter_apply, component_of_of_ne, map_zero]
    intro h
    have hh := congrArg Subtype.val h
    change n + 2 = 1 at hh
    omega

private theorem differential_split (b : Chains (Q := Q) X A Y) :
    embed X A Y (differential C X A Y b) + ofLetter K _ (evaluateTagged C X A Y b) =
      D C X A Y (embed X A Y b) := by
  have h : embed X A Y ∘ₗ differential C X A Y +
      ofLetter K _ ∘ₗ evaluateTagged C X A Y = D C X A Y ∘ₗ embed X A Y := by
    apply hom_ext (Q := Q) X A Y (M := TaggedWords (Q := Q) X A Y)
    intro n x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, differential, evaluateTagged,
      embed_pure]
    rw [← letter_comp_coderiv K (BarPaths.taylor C (label X A Y))]
    change _ + ofLetter K _ (letter K _ (D C X A Y (BarPaths.word _ _ _ _))) = _
    simp only [BarPaths.differential_word, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact split_project_word X A Y
      (outerPath_eq_path s.toBlock (Nat.succ_pos _)) _ _
  exact LinearMap.congr_fun h b

/-- After taking all interior cuts, the bar differential acts on one side at a time. -/
theorem deconcatenation_differential (b : Chains (Q := Q) X A Y) :
    deconcatenation K _ (embed X A Y (differential C X A Y b)) =
      (BarPaths.differential C (label X A Y)).rTensor _
        (deconcatenation K _ (embed X A Y b)) +
      (BarPaths.differential C (label X A Y)).lTensor _
        (deconcatenation K _ (embed X A Y b)) := by
  have h := congrArg (deconcatenation K _) (differential_split C X A Y b)
  rw [map_add, deconcatenation_ofLetter, add_zero] at h
  exact h.trans ((isCoderivation_coderiv K _).deconcatenation_apply _)

private theorem differential_square_embed (b : Chains (Q := Q) X A Y) :
    D C X A Y (D C X A Y (embed X A Y b)) = 0 := by
  have h : D C X A Y ∘ₗ D C X A Y ∘ₗ embed X A Y = 0 := by
    apply hom_ext (Q := Q) X A Y (M := TaggedWords (Q := Q) X A Y)
    intro n x
    simp only [LinearMap.comp_apply, embed_pure, LinearMap.zero_apply]
    exact BarPaths.differential_square_word C _ (by omega) _ _
  exact LinearMap.congr_fun h b

/-- The two-sided bar differential squares to zero. -/
theorem differential_square :
    differential C X A Y ∘ₗ differential C X A Y = 0 := by
  apply LinearMap.ext
  intro b
  have h := congrArg (fun z ↦ project X A Y (D C X A Y z)) (differential_split C X A Y b)
  simp only [map_add, differential_square_embed, map_zero] at h
  change differential C X A Y (differential C X A Y b) +
    project X A Y (D C X A Y (ofLetter K _ (evaluateTagged C X A Y b))) = 0 at h
  rw [BarPaths.differential_letter, project_letter, add_zero] at h
  exact h

private theorem taylor_endLetter (a : Q.hom X Y) :
    BarPaths.taylor C (label X A Y)
      (ofLetter K _ (BarPaths.edgeIn (label X A Y) (0, 2) a)) =
        BarPaths.edgeIn (label X A Y) (0, 2) (C.m.differential X Y a) := by
  let p : Fin 2 → Fin 3 := ![0, 2]
  let x : BarPaths.Tuple (Q := Q) (label X A Y) p := Fin.snoc (fun i ↦ i.elim0) a
  have h := BarPaths.taylor_word C (label X A Y) Nat.zero_lt_one p x
  rw [BarPaths.word_one] at h
  have hzero : x 0 = a := by
    change x (Fin.last 0) = a
    exact Fin.snoc_last (α := fun j : Fin 1 ↦ BarPaths.EdgeHom (Q := Q)
      (label X A Y) (BarPaths.edge p j)) a (fun i ↦ i.elim0)
  change BarPaths.taylor C (label X A Y)
    (ofLetter K _ (BarPaths.edgeIn (label X A Y) (0, 2) (x 0))) =
      BarPaths.edgeIn (label X A Y) (0, 2) (C.m 1 (label X A Y ∘ p) x) at h
  rw [hzero] at h
  have hp : label X A Y ∘ p = ![X, Y] := by
    funext i
    fin_cases i <;> rfl
  let z : Fin 1 → Q.ambient := fun i ↦ Q.ι _ _ (x i)
  have hz : z = ![Q.ι X Y a] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change Q.ι X Y (x 0) = Q.ι X Y a
    rw [hzero]
  have hm := C.m.extend_included (label X A Y ∘ p) x
  change C.m.extend (label X A Y ∘ p) z =
    Q.ι X Y (C.m 1 (label X A Y ∘ p) x) at hm
  conv at hm => lhs; rw [hp, hz, C.m.extend_one]
  rw [← Q.inclusion_injective X Y hm] at h
  exact h

/-- Evaluation is a chain map to the unary differential on the original Hom module. -/
theorem evaluate_chain :
    evaluate C X A Y ∘ₗ differential C X A Y =
      C.m.differential X Y ∘ₗ evaluate C X A Y := by
  apply LinearMap.ext
  intro b
  have h := congrArg (BarPaths.taylor C (label X A Y)) (differential_split C X A Y b)
  have hz : BarPaths.taylor C (label X A Y) (D C X A Y (embed X A Y b)) = 0 := by
    rw [← letter_comp_coderiv K (BarPaths.taylor C (label X A Y))]
    change letter K _ (D C X A Y (D C X A Y (embed X A Y b))) = 0
    rw [differential_square_embed, map_zero]
  rw [map_add, hz] at h
  change evaluateTagged C X A Y (differential C X A Y b) +
    BarPaths.taylor C (label X A Y) (ofLetter K _ (evaluateTagged C X A Y b)) = 0 at h
  rw [evaluateTagged_eq] at h
  change BarPaths.edgeIn (label X A Y) (0, 2)
      (evaluate C X A Y (differential C X A Y b)) +
    BarPaths.taylor C (label X A Y)
      (ofLetter K _ (BarPaths.edgeIn (label X A Y) (0, 2) (evaluate C X A Y b))) = 0 at h
  rw [taylor_endLetter] at h
  have hh := congrArg (fun z : TaggedEdges (Q := Q) X A Y ↦ z (0, 2)) h
  change (_ : TaggedEdges (Q := Q) X A Y) (0, 2) = 0 at hh
  simp only [Pi.add_apply, endProjection] at hh
  have neg_eq (x : Q.hom X Y) : -x = x :=
    neg_eq_iff_add_eq_zero.mpr (BarPaths.add_self_eq_zero (K := K) x)
  apply eq_of_sub_eq_zero
  rwa [sub_eq_add_neg, neg_eq]

/-- The finite truncation at `N` middle arrows, as a submodule of the full bar complex. -/
def lengthFiltration (N : ℕ) : Submodule K (Chains (Q := Q) X A Y) where
  carrier := {b | ∀ n, N < n → b n = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' {b c} hb hc n hn := by
    change b n + c n = 0
    rw [hb n hn, hc n hn, add_zero]
  smul_mem' r b hb n hn := by
    change r • b n = 0
    rw [hb n hn, smul_zero]

omit [CharP K 2] in
/-- Every element of the direct sum has a finite length bound. -/
theorem exists_mem_lengthFiltration (b : Chains (Q := Q) X A Y) :
    ∃ N, b ∈ lengthFiltration X A Y N := by
  classical
  refine ⟨b.support.sup id, fun n hn ↦ DFinsupp.notMem_support_iff.mp ?_⟩
  intro h
  exact (not_le_of_gt hn) (Finset.le_sup (f := id) h)

omit [CharP K 2] in
private theorem lof_mem_lengthFiltration {N n : ℕ} (h : n ≤ N)
    (x : Length (Q := Q) X A Y n) :
    DirectSum.lof K ℕ _ n x ∈ lengthFiltration X A Y N := by
  intro k hk
  exact DirectSum.of_eq_of_ne n k x (by omega)

omit [CharP K 2] in
private theorem project_word_length {N n : ℕ} {p : Fin (n + 1) → Fin 3}
    (hp : p = path n) (hn : 0 < n) (hN : n ≤ N + 2)
    (x : BarPaths.Tuple (Q := Q) (label X A Y) p) :
    project X A Y (BarPaths.word (label X A Y) hn p x) ∈ lengthFiltration X A Y N := by
  subst p
  rcases n with _ | (_ | n)
  · omega
  · rw [BarPaths.word_one, project_letter]
    exact Submodule.zero_mem _
  · rw [project_word]
    exact lof_mem_lengthFiltration X A Y (by omega) _

private theorem differential_pure_length {N n : ℕ} (hN : n ≤ N)
    (x : BarPaths.Tuple (Q := Q) (label X A Y) (path (n + 2))) :
    differential C X A Y (pure X A Y x) ∈ lengthFiltration X A Y N := by
  simp only [differential, LinearMap.comp_apply, embed_pure, BarPaths.differential_word, map_sum]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  let b := s.toBlock
  have hb : 0 < b.length := Nat.succ_pos _
  have hle : b.outerArity ≤ N + 2 := by
    have h := b.arity
    dsimp only [AInfinityBlock.outerArity]
    omega
  exact project_word_length X A Y (outerPath_eq_path b hb) _ hle _

/-- Taking the bar differential preserves the finite length filtration. -/
theorem differential_mem_lengthFiltration {N : ℕ} {b : Chains (Q := Q) X A Y}
    (hb : b ∈ lengthFiltration X A Y N) :
    differential C X A Y b ∈ lengthFiltration X A Y N := by
  classical
  have hl : ∀ n, n ≤ N → ∀ x : Length (Q := Q) X A Y n,
      differential C X A Y (DirectSum.lof K ℕ _ n x) ∈ lengthFiltration X A Y N := by
    intro n hn x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      simp only [map_smul]
      exact Submodule.smul_mem _ _ (differential_pure_length C X A Y hn x)
    | add x y hx hy =>
      simp only [map_add]
      exact Submodule.add_mem _ hx hy
  have hs : (∑ n ∈ b.support, DirectSum.lof K ℕ _ n (b n)) = b :=
    DirectSum.sum_support_of b
  rw [← hs, map_sum]
  refine Submodule.sum_mem _ fun n hn ↦ hl n ?_ (b n)
  apply le_of_not_gt
  intro h
  exact (DFinsupp.mem_support_iff.mp hn) (hb n h)

/-- The span of words of parity `p`, suspending each of the middle arrows. -/
@[expose]
def chainPiece (p : ZMod 2) : Submodule K (Chains (Q := Q) X A Y) :=
  Submodule.span K
    {z | ∃ (n : ℕ) (x : BarPaths.Tuple (Q := Q) (label X A Y) (path (n + 2)))
        (g : Fin (n + 2) → ZMod 2),
      (∀ j, x j ∈ (Q.grading _ _).piece (g j)) ∧
        (∑ j, g j) - ((n + 2 : ℕ) : ZMod 2) = p ∧ z = pure X A Y x}

omit [CharP K 2] in
private theorem project_word_degree {n : ℕ} {p : Fin (n + 1) → Fin 3}
    (hp : p = path n) (hn : 0 < n) (x : BarPaths.Tuple (Q := Q) (label X A Y) p)
    (g : Fin n → ZMod 2) (hx : ∀ j, x j ∈ (Q.grading _ _).piece (g j)) :
    project X A Y (BarPaths.word (label X A Y) hn p x) ∈
      chainPiece X A Y ((∑ j, g j) - (n : ZMod 2)) := by
  subst p
  rcases n with _ | (_ | n)
  · omega
  · rw [BarPaths.word_one, project_letter]
    exact Submodule.zero_mem _
  · rw [project_word]
    exact Submodule.subset_span ⟨n, x, g, hx, rfl, rfl⟩

/-- Evaluation preserves the parity with the middle arrows suspended. -/
theorem evaluate_mem_piece {p : ZMod 2} {b : Chains (Q := Q) X A Y}
    (hb : b ∈ chainPiece X A Y p) :
    evaluate C X A Y b ∈ (Q.grading X Y).piece p := by
  refine (Submodule.span_le.mpr ?_ : chainPiece X A Y p ≤
    ((Q.grading X Y).piece p).comap (evaluate C X A Y)) hb
  rintro _ ⟨n, x, g, hx, hg, rfl⟩
  change evaluate C X A Y (pure X A Y x) ∈ (Q.grading X Y).piece p
  let t := path (n + 2)
  have h := C.respectsGrading (n + 2) (label X A Y ∘ t) g x hx
  have hd : (∑ j, g j) + (2 - ((n + 2 : ℕ) : ZMod 2)) = p := by
    rw [← hg, show (2 : ZMod 2) = 0 by decide, zero_sub, sub_eq_add_neg]
  rw [hd] at h
  rw [evaluate_pure]
  change Q.π X Y (C.m.extend (label X A Y ∘ t)
    (fun j ↦ Q.ι ((label X A Y ∘ t) j.castSucc) ((label X A Y ∘ t) j.succ) (x j))) ∈ _
  rw [C.m.extend_included (label X A Y ∘ t) x]
  have hh {e : Fin 3 × Fin 3} (he : e = (0, 2))
      (a : BarPaths.EdgeHom (Q := Q) (label X A Y) e)
      (ha : a ∈ (Q.grading (label X A Y e.1) (label X A Y e.2)).piece p) :
      Q.π X Y (Q.ι (label X A Y e.1) (label X A Y e.2) a) ∈ (Q.grading X Y).piece p := by
    subst e
    exact (Q.π_ι X Y a).symm ▸ ha
  exact hh (endLabels (n := n + 2) (by omega)) _ h

/-- The two-sided bar differential raises the suspended parity by one. -/
theorem differential_mem_piece {p : ZMod 2} {b : Chains (Q := Q) X A Y}
    (hb : b ∈ chainPiece X A Y p) :
    differential C X A Y b ∈ chainPiece X A Y (p + 1) := by
  refine (Submodule.span_le.mpr ?_ : chainPiece X A Y p ≤
    (chainPiece X A Y (p + 1)).comap (differential C X A Y)) hb
  rintro _ ⟨n, x, g, hx, hg, rfl⟩
  change differential C X A Y (pure X A Y x) ∈ chainPiece X A Y (p + 1)
  simp only [differential, LinearMap.comp_apply, embed_pure, BarPaths.differential_word, map_sum]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  let b := s.toBlock
  have hb : 0 < b.length := Nat.succ_pos _
  have hd := BarPaths.sum_collapsedDegrees b g
  rw [hg] at hd
  rw [← hd]
  exact project_word_degree X A Y (outerPath_eq_path b hb) _ _
    (BarPaths.collapsedDegrees b g) (BarPaths.collapse_mem_piece C _ _ x g hx b)

/-- The cycles of parity zero in the suspended bar complex. -/
@[expose]
def cyclesZero : Submodule K (Chains (Q := Q) X A Y) :=
  chainPiece X A Y 0 ⊓ LinearMap.ker (differential C X A Y)

/-- The boundary map out of parity one, with codomain the even cycles. -/
def toBoundary : chainPiece (Q := Q) X A Y 1 →ₗ[K] cyclesZero C X A Y :=
  (differential C X A Y ∘ₗ (chainPiece X A Y 1).subtype).codRestrict _ fun b ↦ by
    refine ⟨?_, ?_⟩
    · change differential C X A Y b.val ∈ chainPiece X A Y 0
      simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using
        differential_mem_piece C X A Y b.property
    · exact LinearMap.congr_fun (differential_square C X A Y) b.val

/-- The homology class of an even cycle, viewed in total bar homology. -/
def totalHomologyClass : cyclesZero C X A Y →ₗ[K]
    (differential C X A Y).homology (differential_square C X A Y) :=
  (differential C X A Y).homologyπ (differential_square C X A Y) ∘ₗ
    Submodule.inclusion (show cyclesZero C X A Y ≤ LinearMap.ker (differential C X A Y) from
      inf_le_right)

/-- Even homology is the submodule of total homology represented by even cycles. -/
abbrev HomologyZero := ↥(LinearMap.range (totalHomologyClass C X A Y))

/-- The class of an even bar cycle. -/
def homologyClass : cyclesZero C X A Y →ₗ[K] HomologyZero C X A Y :=
  LinearMap.rangeRestrict (totalHomologyClass C X A Y)

/-- Any even homology class admits an even cycle representative in some finite truncation. -/
theorem exists_finite_cycle (z : HomologyZero C X A Y) :
    ∃ (N : ℕ) (b : cyclesZero C X A Y), (b : Chains (Q := Q) X A Y) ∈
      lengthFiltration X A Y N ∧ homologyClass C X A Y b = z := by
  obtain ⟨b, hb⟩ := LinearMap.mem_range.mp z.property
  obtain ⟨N, hN⟩ := exists_mem_lengthFiltration X A Y (b : Chains (Q := Q) X A Y)
  exact ⟨N, b, hN, Subtype.ext hb⟩

/-- Evaluate an even bar cycle as a cycle in the original end-to-end Hom complex. -/
def evaluateCycles : cyclesZero C X A Y →ₗ[K] C.Cycles X Y :=
  (evaluate C X A Y ∘ₗ (cyclesZero C X A Y).subtype).codRestrict _ fun v ↦
    LinearMap.mem_ker.mpr <| by
      change C.m.differential X Y (evaluate C X A Y v.val) = 0
      rw [← LinearMap.comp_apply, ← evaluate_chain, LinearMap.comp_apply,
        LinearMap.mem_ker.mp v.property.2, map_zero]

private def evaluateTotal : (differential C X A Y).homology (differential_square C X A Y) →ₗ[K]
    C.HomCohomology X Y :=
  LinearMap.homologyMap (evaluate C X A Y) (differential_square C X A Y) (C.differential_sq X Y)
    (evaluate_chain C X A Y)

private theorem evaluateTotal_class (b : cyclesZero C X A Y) :
    evaluateTotal C X A Y (totalHomologyClass C X A Y b) =
      C.cohomologyClass X Y (evaluateCycles C X A Y b) := by
  simp only [evaluateTotal, totalHomologyClass, LinearMap.comp_apply,
    LinearMap.homologyπ_apply, LinearMap.homologyMap_mk]
  rfl

/-- Evaluation on even bar homology, taking values in `H^0` of the original Hom. -/
def evaluateHomology : HomologyZero C X A Y →ₗ[K] C.HomCohomologyZero X Y :=
  (evaluateTotal C X A Y ∘ₗ (LinearMap.range (totalHomologyClass C X A Y)).subtype).codRestrict _
    fun z ↦ by
      obtain ⟨b, hb⟩ := LinearMap.mem_range.mp z.property
      change evaluateTotal C X A Y z.val ∈ C.HomCohomologyZero X Y
      rw [← hb, evaluateTotal_class]
      exact C.mem_cohomologyGrading_iff.mpr
        ⟨evaluateCycles C X A Y b, evaluate_mem_piece C X A Y b.property.1, rfl⟩

/-- On a cycle representative the induced evaluation is the cohomology class of the evaluated
cochain. -/
theorem evaluateHomology_class (b : cyclesZero C X A Y) :
    (evaluateHomology C X A Y (homologyClass C X A Y b) : C.HomCohomology X Y) =
      C.cohomologyClass X Y (evaluateCycles C X A Y b) := by
  exact evaluateTotal_class C X A Y b

end JainFirst.AInfinityCategory.TwoSidedBar
