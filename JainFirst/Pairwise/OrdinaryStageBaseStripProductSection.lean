module

public import JainFirst.Pairwise.OrdinaryStageBaseStripCarriers

/-! The completed product residual of local strip sections at one fixed
weight. It lives on the original raw-jet and equation carriers. Its
geometric realization is a separate assertion, not a premise disguised
as surjectivity. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.OrdinaryStageBase

open Floer GraphCoefficients JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (δ : ℝ) (P : V → Bool → ℝ → Submodule ℝ
      ((EuclideanSpace ℝ (Fin 2)) × ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)))))
    (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "Z" => (U₂ × (U₂ × U₂))
local notation "T" => StripLp (E := (Dart E → U₂)) p
local notation "T₀" => StripLp (E := Z) p
local notation "X" => StripW1p δ (baseStripPlanes G φ P) p
local notation "X₀" v:max => StripW1p δ (P v) p
local notation "SRC" => baseStripSourceEquiv G φ δ P p
local notation "Q" => baseStripTargetEquiv G φ p

/-- Coordinatewise product residual, returned to the original dart target. -/
def baseStripProductSection (S : ∀ v, X₀ v → T₀) (x : X) : T :=
  (Q).symm (fun v ↦ S v ((SRC) x v))

/-- The product residual has zero whenever the retained local sections do. -/
theorem baseStripProductSection_zero (S : ∀ v, X₀ v → T₀) (x : X)
    (h : ∀ v, S v ((SRC) x v) = 0) : baseStripProductSection G φ δ P p S x = 0 := by
  rw [baseStripProductSection, show (fun v ↦ S v ((SRC) x v)) = 0 from funext h, map_zero]

/-- The literal bounded product derivative on the original source and target. -/
def baseStripProductDerivative (L : ∀ v, X₀ v →L[ℝ] T₀) : X →L[ℝ] T :=
  (Q).symm.toContinuousLinearMap.comp ((ContinuousLinearMap.piMap L).comp (SRC).toContinuousLinearMap)

/-- Differentiate the product of the actual chosen local section maps. -/
theorem baseStripProductSection_hasFDerivAt {S : ∀ v, X₀ v → T₀}
    {L : ∀ v, X₀ v →L[ℝ] T₀} {x : X}
    (h : ∀ v, HasFDerivAt (S v) (L v) ((SRC) x v)) :
    HasFDerivAt (baseStripProductSection G φ δ P p S)
      (baseStripProductDerivative G φ δ P p L) x := by
  have hd : HasFDerivAt (fun y : ∀ v, X₀ v ↦ fun v ↦ S v (y v))
      (ContinuousLinearMap.piMap L) ((SRC) x) := by
    apply hasFDerivAt_pi.2
    intro v
    exact (h v).comp ((SRC) x)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun v ↦ X₀ v) v).hasFDerivAt
  exact (Q).symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hd.comp x (SRC).toContinuousLinearMap.hasFDerivAt)

/-- Surjectivity of the actual local derivatives passes to the product
derivative at the same analysis weight with the same trace completions. -/
theorem baseStripProductDerivative_surjective (L : ∀ v, X₀ v →L[ℝ] T₀)
    (h : ∀ v, Surjective (L v)) : Surjective (baseStripProductDerivative G φ δ P p L) := by
  classical
  intro y
  choose x hx using fun v ↦ h v ((Q) y v)
  refine ⟨(SRC).symm x,?_⟩
  have he : ContinuousLinearMap.piMap L x = (Q) y := funext hx
  change (Q).symm (ContinuousLinearMap.piMap L ((SRC) ((SRC).symm x))) = y
  rw [ContinuousLinearEquiv.apply_symm_apply, he, ContinuousLinearEquiv.symm_apply_apply]

/-- Product region (or product core), pulled back to the original graph
raw-jet completion. -/
def baseStripProductRegion (s : ∀ v, Set (X₀ v)) : Set X :=
  (SRC) ⁻¹' (Set.pi univ s)

theorem isOpen_baseStripProductRegion (s : ∀ v, Set (X₀ v))
    (h : ∀ v, IsOpen (s v)) : IsOpen (baseStripProductRegion G φ δ P p s) :=
  (isOpen_set_pi Set.finite_univ (fun v _ ↦ h v)).preimage (SRC).continuous

/-- Finite product preserves the original core inclusion and relative
density in the product region. -/
theorem baseStripProductRegion_core (core region : ∀ v, Set (X₀ v))
    (hsub : ∀ v, core v ⊆ region v) (hdense : ∀ v, region v ⊆ closure (core v)) :
    baseStripProductRegion G φ δ P p core ⊆ baseStripProductRegion G φ δ P p region ∧
      baseStripProductRegion G φ δ P p region ⊆ closure (baseStripProductRegion G φ δ P p core) := by
  constructor
  · intro x hx v hv
    exact hsub v (hx v hv)
  · intro x hx
    unfold baseStripProductRegion
    rw [← (SRC).preimage_closure, closure_pi_set]
    exact fun v hv ↦ hdense v (hx v hv)

/-- Smoothness of the completed product map on the product of the
actual chosen local open regions. -/
theorem baseStripProductSection_contDiffOn (S : ∀ v, X₀ v → T₀)
    (s : ∀ v, Set (X₀ v)) (h : ∀ v, ContDiffOn ℝ ∞ (S v) (s v)) :
    ContDiffOn ℝ ∞ (baseStripProductSection G φ δ P p S)
      (baseStripProductRegion G φ δ P p s) := by
  have hd : ContDiffOn ℝ ∞ (fun x : X ↦ fun v ↦ S v ((SRC) x v))
      (baseStripProductRegion G φ δ P p s) := by
    apply contDiffOn_pi.2
    intro v
    exact (h v).comp (((ContinuousLinearMap.proj v).comp
      (SRC).toContinuousLinearMap).contDiff.contDiffOn) (fun x hx ↦ hx v (mem_univ v))
  exact (Q).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hd

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripProductSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripProductSection

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripProductSection_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripProductSection_zero

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripProductDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripProductDerivative

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripProductSection_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripProductSection_hasFDerivAt

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripProductDerivative_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripProductDerivative_surjective

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripProductRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripProductRegion

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.isOpen_baseStripProductRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.isOpen_baseStripProductRegion

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripProductRegion_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripProductRegion_core

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripProductSection_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripProductSection_contDiffOn
