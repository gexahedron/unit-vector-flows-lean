module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnarySelection
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnarySelection

/-! Literal zero-disc and positive unary branches for the same specified trine datum. -/

public noncomputable section

open Bundle Filter Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryOperationSelection MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "p" k => trineShearMorsePoint k
local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)

/-- The explicit trine field is the negative gradient of the same literal
Morse function for a smooth Riemannian metric. -/
theorem trineAdaptiveField_exists_metric :
    ∃ g : ContMDiffRiemannianMetric 𝕀 ∞ (Fin 3 → ℝ) (fun q : TrineLevel ↦ TangentSpace 𝕀 q),
      letI : RiemannianBundle (fun q : TrineLevel ↦ TangentSpace 𝕀 q) := ⟨g.toRiemannianMetric⟩
      ∀ q, -Manifold.mgradient 𝕀 trineShearMorseFunction q = trineAdaptiveField q :=
  IsAdaptedPseudoGradient.exists_contMDiffRiemannianMetric_neg_mgradient_eq
    trineShearMorseFunction_isMorse.contMDiff trineAdaptiveField_adapted

/-- The reparametrization quotient of the actual smooth complete trajectories
of the selected replacement field. -/
abbrev PureUnary (i z : Fin 4) := Quotient (CompleteTrajectory.translationSetoid trineAdaptiveField (p z) (p i))

def pureUnaryEquivSlice (i z : Fin 4) (h : i.val + 1 = z.val) :
    PureUnary i z ≃ trineAdaptiveField_adapted.morseTrajectorySlice (p z) (p i) :=
  CompleteTrajectory.translationQuotientEquivSlice trineAdaptiveField_adapted _ _ (by
    rw [trineShearMorsePoint_value, trineShearMorsePoint_value]
    exact_mod_cast (show i.val < z.val by omega))

def pureUnaryEquivLegacy (i z : Fin 4) (h : i.val + 1 = z.val) : PureUnary i z ≃ MorseCarriers.Unary i z := by
  have he := trineAdaptive_morseTrajectorySlice
    (mem_criticalPoints_iff_mfderiv_eq_zero.2 (trineShearMorsePoint_critical z))
    (mem_criticalPoints_iff_mfderiv_eq_zero.2 (trineShearMorsePoint_critical i))
  exact (pureUnaryEquivSlice i z h).trans
    ((Equiv.cast (congrArg (fun s : Set TrineLevel ↦ ↥s) he)).trans (unaryEquivSlice i z h).symm)

theorem pureUnary_card (i z : Fin 4) (h : i.val + 1 = z.val) : Nat.card (PureUnary i z) = 2 :=
  (Nat.card_congr (pureUnaryEquivLegacy i z h)).trans (MorseCarriers.card_unary i z h)

/-- Install both actual unary branches. Other arities use the supplied data. -/
@[expose] def withAdaptivePureUnary (D : Family) : Family where
  moduli
    | 0, x, z => D.moduli 0 x z
    | 1, x, z => {_a : PureUnary (x 0) z // (x 0).val + 1 = z.val} ⊕ RigidFibre (x 0) z
    | n + 2, x, z => D.moduli (n + 2) x z
  relClass
    | 0, x, z, a => D.relClass 0 x z a
    | 1, _, _, .inl _ => 0
    | 1, _, _, .inr a => a.2.val.relClass
    | n + 2, x, z, a => D.relClass (n + 2) x z a

def withAdaptivePureUnaryDiscs (D : Family) (d : ∀ n x z, D.moduli n x z → List TrineDisc) :
    ∀ n x z, (withAdaptivePureUnary D).moduli n x z → List TrineDisc
  | 0, x, z, a => d 0 x z a
  | 1, _, _, .inl _ => []
  | 1, _, _, .inr a => a.2.val.discs
  | n + 2, x, z, a => d (n + 2) x z a

private theorem string_nonconstantDiscs {i z : Fin 4} {n : ℕ} (a : String i z n) :
    nonconstantTriangleDiscs a.discs ≠ [] := by
  intro hnil
  have hc : a.relClass = 0 := by
    rw [a.relClass_eq_discs, ← nonconstantTriangleDiscs_sum_class, hnil]
    simp
  have hμ := a.two_mul_length_le_maslov
  rw [hc, map_zero] at hμ
  push_cast at hμ
  have hn : 0 ≤ (n : ℤ) := Int.natCast_nonneg _
  linarith only [hμ, hn]

def withAdaptivePureUnary_eMorse (D : Family) (d : ∀ n x z, D.moduli n x z → List TrineDisc)
    (i z : Fin 4) (h : i.val + 1 = z.val) :
    {a : (withAdaptivePureUnary D).moduli 1 ![i] z //
      nonconstantTriangleDiscs (withAdaptivePureUnaryDiscs D d 1 ![i] z a) = []} ≃
        trineAdaptiveField_adapted.morseTrajectorySlice (p z) (p i) := by
  let e : {a : (withAdaptivePureUnary D).moduli 1 ![i] z //
      nonconstantTriangleDiscs (withAdaptivePureUnaryDiscs D d 1 ![i] z a) = []} ≃ PureUnary i z :=
    ⟨fun a ↦ match a with
      | ⟨.inl b, _⟩ => b.val
      | ⟨.inr b, hnil⟩ => (string_nonconstantDiscs b.2.val hnil).elim,
      fun a ↦ ⟨.inl ⟨a, h⟩, rfl⟩,
      by rintro ⟨a | a, ha⟩; exact Subtype.ext rfl; exact (string_nonconstantDiscs a.2.val ha).elim,
      fun _ ↦ rfl⟩
  exact e.trans (pureUnaryEquivSlice i z h)

def positiveDescendingEquiv (D : Family) (i z : Fin 4) (h : ¬ i.val + 1 = z.val) :
    (withAdaptivePureUnary D).moduli 1 ![i] z ≃ (withAdaptiveUnary D).moduli 1 ![i] z where
  toFun
    | .inl a => (h a.property).elim
    | .inr a => a
  invFun := Sum.inr
  left_inv
    | .inl a => (h a.property).elim
    | .inr _ => rfl
  right_inv _ := rfl

theorem positiveDescendingEquiv_class (D : Family) (i z : Fin 4) (h : ¬ i.val + 1 = z.val)
    (a : (withAdaptivePureUnary D).moduli 1 ![i] z) :
    (withAdaptiveUnary D).relClass 1 ![i] z (positiveDescendingEquiv D i z h a) =
      (withAdaptivePureUnary D).relClass 1 ![i] z a := by
  cases a with
  | inl a => exact (h a.property).elim
  | inr a => rfl

/-- The mixed zero-disc and positive unary selector has the actual
first-entry count on the same chosen field. -/
theorem withAdaptivePureUnary_firstIncidence (D : Family) :
    Pearl.TriangleFirstIncidence (withAdaptivePureUnary D) Pearl.triangleDegreeOne
      (triangleClasswiseSecondEvaluationCycle Incidence.axialBasePoint) := by
  let e := (positiveDescendingEquiv D 1 0 (by decide)).trans (firstEntryEquiv D)
  refine triangleFirstIncidence_of_evaluationEquivalence (withAdaptivePureUnary D) Incidence.axialBasePoint
    Pearl.triangleDegreeOne Pearl.triangleDegreeOne_ne_zero _ (fun _ ↦ rfl)
    (e.trans Incidence.twoMarkedIncidenceEquivEvaluationFibre) ?_
  intro a
  exact (positiveDescendingEquiv_class D 1 0 (by decide) a).symm.trans
    ((firstEntryEquiv_class D (positiveDescendingEquiv D 1 0 (by decide) a)).trans
      (Incidence.twoMarkedIncidenceEquivEvaluationFibre_class (e a)).symm)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
