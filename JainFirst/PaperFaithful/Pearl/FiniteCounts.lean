module

public import JainFirst.PSSClassCounts
public import JainFirst.Floer.LocalPearlReduction
import all JainFirst.PSSClassCounts
import all JainFirst.LaurentPearl

/-!
# Finite pearl counts and their geometric acceptance conditions

This is the finite-count part of LI02 and AD04 in `statement_audit.json`. A family is
only data: its configuration types and integral class labels. It has no field asserting
an index or a boundary theorem. In an application the types must be the isolated orbits
of the specified geometric pearl problem; this file does not construct that problem.

The acceptance conditions concern individual configurations and class-preserving
compactifications. Their consequences are the precise `ClassIndex` and
`BoundaryIdentity` consumed by `LocalModels`. No source self-cohomology conclusion is
an assumption. The compactification condition uses the supplied interior topology and
requires the entire specified boundary, so it cannot be discharged with an unrelated
one-manifold or with a selected subset of broken configurations.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- CE04, construction-existence. Data of class-labelled pearl configurations. Neither
finiteness nor an analytic or algebraic theorem is a field of this structure. -/
structure OperationFamily (I Λ : Type) where
  /-- The entire rigid configuration fibre, for the specified inputs and output. -/
  moduli : (n : ℕ) → (Fin n → I) → I → Type
  /-- The integral relative class read from the component maps. -/
  relClass : ∀ n x z, moduli n x z → Λ

namespace OperationFamily

variable {I Λ : Type} (D : OperationFamily I Λ)

/-- CE04, construction-existence. Finiteness is required for every actual rigid fibre. -/
abbrev FiniteFibres : Prop := ∀ n x z, Finite (D.moduli n x z)

/-- LI02, literature. Count a finite configuration fibre over the complete relative-class
ring. Realization as the source's geometric pearl fibres is a separate construction. -/
def counts (hf : D.FiniteFibres) :
    FloerCountData.SingleObject (AddMonoidAlgebra (ZMod 2) Λ) I := by
  let : ∀ n x z, Finite (D.moduli n x z) := hf
  exact ⟨fun n _ x z ↦ Floer.modTwoClassCount (D.relClass n x z)⟩

/-- LI02, literature. Each coefficient is the parity of the configurations in that class. -/
theorem counts_coefficient (hf : D.FiniteFibres) {n : ℕ} (x : Fin n → I) (z : I)
    (B : Λ) :
    ((D.counts hf).singleCoeff x z).coeff B =
      (Nat.card {u : D.moduli n x z // D.relClass n x z u = B} : ZMod 2) := by
  let : ∀ n x z, Finite (D.moduli n x z) := hf
  exact Floer.modTwoClassCount_apply _ _

/-- AD04, adaptation. A nonzero class coefficient has a contributing configuration. -/
theorem exists_configuration_of_coefficient_ne_zero (hf : D.FiniteFibres)
    {n : ℕ} {x : Fin n → I} {z : I} {B : Λ}
    (h : ((D.counts hf).singleCoeff x z).coeff B ≠ 0) :
    ∃ u : D.moduli n x z, D.relClass n x z u = B := by
  classical
  by_contra hn
  let he : IsEmpty {u : D.moduli n x z // D.relClass n x z u = B} :=
    ⟨fun u ↦ hn ⟨u.val, u.property⟩⟩
  rw [D.counts_coefficient hf] at h
  simp at h

variable [AddCommMonoid Λ]

/-- AD04, adaptation. The integral index and positivity assertions hold on individual
rigid solutions, before cancellations or coefficient specialization. -/
def RigidIndex (degree : I → ℤ) (maslov : Λ →+ ℤ) : Prop :=
  ∀ n x z (u : D.moduli n x z),
    0 ≤ maslov (D.relClass n x z u) ∧
    degree z + maslov (D.relClass n x z u) = (∑ j, degree (x j)) + 2 - n ∧
    (n = 0 → 0 < maslov (D.relClass n x z u))

/-- AD04, adaptation. The solution-level index theorem implies the existing class-index
predicate; this does not assert the predicate for arbitrary coefficient tables. -/
theorem classIndex_of_rigidIndex (hf : D.FiniteFibres) (degree : I → ℤ)
    (maslov : Λ →+ ℤ) (h : D.RigidIndex degree maslov) :
    (D.counts hf).ClassIndex degree maslov := by
  intro n x z B hB
  obtain ⟨u, hu⟩ := D.exists_configuration_of_coefficient_ne_zero hf hB
  simpa only [hu] using h n x z u

variable [Fintype I]

/-- AD04, adaptation. A broken configuration consists of an insertion position, its
intermediate generator, and both rigid pieces. Nullary insertions are included. -/
abbrev Broken {n : ℕ} (x : Fin n → I) (z : I) :=
  Σ b : AInfinityBlock n, Σ y : I,
    D.moduli b.length (b.innerTuple (H := fun _ _ : Unit ↦ I) (fun _ ↦ ()) x) y ×
      D.moduli b.outerArity (b.replaceTuple (H := fun _ _ : Unit ↦ I) (fun _ ↦ ()) x y) z

/-- AD04, adaptation. The retained total integral class is the sum of the two piece classes. -/
def brokenClass {n : ℕ} (x : Fin n → I) (z : I) (u : D.Broken x z) : Λ :=
  D.relClass u.1.length (u.1.innerTuple (H := fun _ _ : Unit ↦ I) (fun _ ↦ ()) x) u.2.1 u.2.2.1 +
    D.relClass u.1.outerArity
      (u.1.replaceTuple (H := fun _ _ : Unit ↦ I) (fun _ ↦ ()) x u.2.1) z u.2.2.2

omit [AddCommMonoid Λ] in
private theorem classCount_eq_sum {T : Type} [Finite T] [Fintype T] (a : T → Λ) :
    Floer.modTwoClassCount a = ∑ u : T, AddMonoidAlgebra.single (a u) 1 := by
  unfold Floer.modTwoClassCount
  rw [Subsingleton.elim (Fintype.ofFinite T) (inferInstance : Fintype T)]

omit [AddCommMonoid Λ] in
private theorem classCount_sigma {J : Type} [Fintype J] {T : J → Type}
    [∀ j, Finite (T j)] (a : ∀ j, T j → Λ) :
    Floer.modTwoClassCount (fun u : Σ j, T j ↦ a u.1 u.2) =
      ∑ j : J, Floer.modTwoClassCount (a j) := by
  let (j : J) : Fintype (T j) := Fintype.ofFinite (T j)
  simp only [classCount_eq_sum, Fintype.sum_sigma]

/-- AD04, adaptation. The count of all broken configurations is exactly the complete
quadratic coefficient, with no loss of class labels and including curvature insertions. -/
theorem broken_count (hf : D.FiniteFibres) {n : ℕ} (x : Fin n → I) (z : I) :
    let : ∀ n x z, Finite (D.moduli n x z) := hf
    Floer.modTwoClassCount (D.brokenClass x z) =
      (D.counts hf).quadraticCoefficient (fun _ ↦ ()) x z := by
  let : ∀ n x z, Finite (D.moduli n x z) := hf
  let a (b : AInfinityBlock n)
      (u : Σ y : I,
        D.moduli b.length (b.innerTuple (H := fun _ _ : Unit ↦ I) (fun _ ↦ ()) x) y ×
          D.moduli b.outerArity
            (b.replaceTuple (H := fun _ _ : Unit ↦ I) (fun _ ↦ ()) x y) z) : Λ :=
    D.relClass b.length (b.innerTuple (H := fun _ _ : Unit ↦ I) (fun _ ↦ ()) x) u.1 u.2.1 +
      D.relClass b.outerArity (b.replaceTuple (H := fun _ _ : Unit ↦ I) (fun _ ↦ ()) x u.1) z u.2.2
  calc
    _ = ∑ b : AInfinityBlock n, Floer.modTwoClassCount (a b) := classCount_sigma a
    _ = _ := by
      unfold FloerCountData.quadraticCoefficient
      apply Finset.sum_congr rfl
      intro b _
      exact PSS.classCount_twoStage
        (fun y ↦ D.relClass b.length (b.innerTuple (H := fun _ _ : Unit ↦ I) (fun _ ↦ ()) x) y)
        (fun y ↦ D.relClass b.outerArity
          (b.replaceTuple (H := fun _ _ : Unit ↦ I) (fun _ ↦ ()) x y) z)

/-- AD04, adaptation. The classwise parity statement for all broken pearl configurations.
The following theorem obtains it from an actual compactification and gluing description. -/
def BrokenBoundaryEven : Prop :=
  ∀ n (x : Fin n → I) z, PSS.ClasswiseBoundaryEven (D.brokenClass x z)

/-- AD04, adaptation. Classwise boundary parity gives the full structural identity used
by the local pearl algebra. It is stronger than an identity after forgetting Maslov-zero
class information. -/
theorem boundaryIdentity_of_brokenBoundaryEven (hf : D.FiniteFibres)
    (h : D.BrokenBoundaryEven) : (D.counts hf).BoundaryIdentity := by
  let : ∀ n x z, Finite (D.moduli n x z) := hf
  intro n X x z
  have hX : X = fun _ ↦ () := funext fun _ ↦ Subsingleton.elim _ _
  subst X
  rw [← D.broken_count hf]
  exact PSS.classCount_zero_of_boundaryEven _ (h n x z)

/-- CE05/CE06, construction-existence. For each input and output, a fixed interior
with its actual topology has a compact one-manifold completion and its ends are exactly
the broken configurations, preserving their full relative class. -/
def BoundaryRealization
    (Interior : (n : ℕ) → (Fin n → I) → I → Λ → Type)
    [∀ n x z B, TopologicalSpace (Interior n x z B)]
    (Ends : (n : ℕ) → (Fin n → I) → I → Type)
    (endsClass : ∀ n x z, Ends n x z → Λ) : Prop :=
  ∀ n x z,
    PSS.BoundaryCompactification (Interior n x z) (endsClass n x z) ∧
    PSS.ClassPreservingGluing (endsClass n x z) (D.brokenClass x z)

omit [Fintype I] in
/-- AD04, adaptation. The given interior compactification and exhaustive gluing suffice
for pearl boundary parity. No boundary or Stasheff identity is a hypothesis here. -/
theorem brokenBoundaryEven_of_boundaryRealization
    (Interior : (n : ℕ) → (Fin n → I) → I → Λ → Type)
    [∀ n x z B, TopologicalSpace (Interior n x z B)]
    (Ends : (n : ℕ) → (Fin n → I) → I → Type)
    (endsClass : ∀ n x z, Ends n x z → Λ)
    (h : D.BoundaryRealization Interior Ends endsClass) : D.BrokenBoundaryEven := by
  intro n x z B
  obtain ⟨hc, e, he⟩ := h n x z
  have hb := PSS.boundaryEven_of_compactification (Interior n x z) (endsClass n x z) hc B
  let eB : {u : Ends n x z // endsClass n x z u = B} ≃
      {u : D.Broken x z // D.brokenClass x z u = B} :=
    e.subtypeEquiv (fun u ↦ by rw [he u])
  rwa [Nat.card_congr eB] at hb

/-- AD04, adaptation. The analytic compactification and gluing contract supplies the
existing pearl structural identity on exactly the counted configuration family. -/
theorem boundaryIdentity_of_boundaryRealization (hf : D.FiniteFibres)
    (Interior : (n : ℕ) → (Fin n → I) → I → Λ → Type)
    [∀ n x z B, TopologicalSpace (Interior n x z B)]
    (Ends : (n : ℕ) → (Fin n → I) → I → Type)
    (endsClass : ∀ n x z, Ends n x z → Λ)
    (h : D.BoundaryRealization Interior Ends endsClass) :
    (D.counts hf).BoundaryIdentity :=
  D.boundaryIdentity_of_brokenBoundaryEven hf
    (D.brokenBoundaryEven_of_boundaryRealization Interior Ends endsClass h)

end OperationFamily

end JainFirst.PaperFaithful.Pearl
