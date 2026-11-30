module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Equivariant evaluation over a free homogeneous base

An equivariant map to a group with its translation action is globally a product
with one fibre. Hence discrete fibres give a covering, and compact source gives
finite fibres. Transitivity alone already identifies all fibres as sets, without
any compactness or differentiability assumption.

For a moduli application the continuous action, its geometric equivariance, and
discreteness must be established on the actual moduli space. In particular,
equivariance alone does not imply that evaluation is a covering.
-/

public noncomputable section

open Function Set

namespace JainFirst

section Fibre

variable {G X B : Type*} [Group G] [MulAction G X] [MulAction G B]
  (f : X → B) (heq : ∀ (g : G) x, f (g • x) = g • f x)

/-- Translation by a group element identifies the corresponding evaluation fibres. -/
def equivariantEvaluationFiberEquiv (g : G) (p : B) :
    {x // f x = p} ≃ {x // f x = g • p} where
  toFun x := ⟨g • x.val, by rw [heq, x.property]⟩
  invFun x := ⟨g⁻¹ • x.val, by rw [heq, x.property, inv_smul_smul]⟩
  left_inv x := Subtype.ext (inv_smul_smul g x.val)
  right_inv x := Subtype.ext (smul_inv_smul g x.val)

include heq in
/-- The cardinality of an equivariant evaluation fibre is independent of the basepoint
when the base action is transitive. This also holds for infinite or empty fibres. -/
theorem card_equivariantEvaluationFiber_eq
    (htrans : ∀ p q : B, ∃ g : G, g • p = q) (p q : B) :
    Nat.card {x // f x = p} = Nat.card {x // f x = q} := by
  obtain ⟨g, rfl⟩ := htrans p q
  exact Nat.card_congr (equivariantEvaluationFiberEquiv f heq g p)

include heq in
/-- Equivariance and transitivity make evaluation onto as soon as the moduli is
nonempty; for a classwise application an explicit disc supplies nonemptiness. -/
theorem surjective_equivariantEvaluation [Nonempty X]
    (htrans : ∀ p q : B, ∃ g : G, g • p = q) : Surjective f := by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro p
  obtain ⟨g, hg⟩ := htrans (f x) p
  exact ⟨g • x, (heq g x).trans hg⟩

end Fibre

section Trivialization

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- A continuous equivariant map to the translation action of a topological group is
globally trivial, with the actual fibre over the identity as its second factor. -/
@[expose]
def equivariantEvaluationTrivialization (f : X → G) (hf : Continuous f)
    (heq : ∀ (g : G) x, f (g • x) = g * f x) : X ≃ₜ G × {x // f x = 1} := by
  let normalized (x : X) : {x // f x = 1} :=
    ⟨(f x)⁻¹ • x, by rw [heq, inv_mul_cancel]⟩
  have hn : Continuous normalized := (hf.inv.smul continuous_id).subtype_mk _
  exact
    { toFun := fun x ↦ (f x, normalized x)
      invFun := fun y ↦ y.1 • y.2.val
      left_inv := fun x ↦ smul_inv_smul (f x) x
      right_inv := fun y ↦ by
        apply Prod.ext
        · simp [heq, y.2.property]
        · apply Subtype.ext
          simp [normalized, heq, y.2.property]
      continuous_toFun := hf.prodMk hn
      continuous_invFun := continuous_fst.smul
        (continuous_subtype_val.comp continuous_snd) }

/-- The product coordinate of the equivariant trivialization is evaluation itself. -/
@[simp]
theorem equivariantEvaluationTrivialization_fst (f : X → G) (hf : Continuous f)
    (heq : ∀ (g : G) x, f (g • x) = g * f x) (x : X) :
    (equivariantEvaluationTrivialization f hf heq x).1 = f x := rfl

end Trivialization

section Covering

variable {X B F : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace F] [DiscreteTopology F]

/-- A global product trivialization with discrete second factor gives a covering. -/
theorem isCoveringMap_of_product_trivialization (f : X → B) (e : X ≃ₜ B × F)
    (he : ∀ x, (e x).1 = f x) : IsCoveringMap f := by
  intro b
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := F)
  refine ⟨inferInstance, univ, mem_univ b, isOpen_univ, ?_, ?_⟩
  · simp
  · let H : f ⁻¹' (univ : Set B) ≃ₜ ↥(univ : Set B) × F :=
      (Homeomorph.setCongr (by simp)).trans
        ((Homeomorph.Set.univ X).trans
          (e.trans ((Homeomorph.Set.univ B).symm.prodCongr (Homeomorph.refl F))))
    exact ⟨H, fun x ↦ he x.val⟩

end Covering

section EquivariantCovering

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (f : X → G) (hf : Continuous f) (heq : ∀ (g : G) x, f (g • x) = g * f x)

include hf heq in
/-- An equivariant evaluation map over a free homogeneous base is a covering once one
actual fibre is discrete. Identifying the base with the group gives this form. -/
theorem isCoveringMap_equivariantEvaluation [DiscreteTopology {x // f x = 1}] :
    IsCoveringMap f :=
  isCoveringMap_of_product_trivialization f (equivariantEvaluationTrivialization f hf heq)
    (fun _ ↦ rfl)

include hf heq in
/-- Compactness and discreteness make each actual evaluation fibre finite. -/
theorem finite_equivariantEvaluationFiber [CompactSpace X] [T1Space G]
    [DiscreteTopology {x // f x = 1}] (p : G) : Finite {x // f x = p} := by
  have hc := isCoveringMap_equivariantEvaluation f hf heq
  have hd := (hc p).discreteTopology_fiber
  have hd' : DiscreteTopology {x // f x = p} := by
    have he : f ⁻¹' {p} = {x | f x = p} := by ext x; simp
    rw [he] at hd
    exact hd
  have hk : IsCompact {x | f x = p} :=
    (isClosed_singleton.preimage hf).isCompact
  have : CompactSpace {x // f x = p} := isCompact_iff_compactSpace.1 hk
  exact finite_of_compact_of_discrete

end EquivariantCovering

end JainFirst
