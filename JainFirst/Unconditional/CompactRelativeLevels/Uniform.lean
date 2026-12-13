module

public import JainFirst.Unconditional.CompactRelativeLevels.Ordered

/-! At a finite limit keep the central equation at that length. For diverging
lengths keep both directed equations, with their actual translated clocks. -/

@[expose] public noncomputable section

open Bundle MeasureTheory Filter Function TopologicalSpace Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactRelativeLevels

open CompactHomotopyEquationPassage MovingHomotopyLevels ContinuationCentralEquationPassage
  ContinuationEndWindowPassage Extraction.SmallEnergy EquationPassage

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  ContinuationHomotopySmallEnergy CompactHomotopySmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 240000

open Floer.V4 StripCompactness NativeInterface.V2

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "Λ" => HilbertParameters

variable {E : Type} [Fintype E]
local notation "M" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "form" => (sphereProductForm (Dart E))

variable {A B : StripData (sphereProductForm (Dart E))}
variable (Qf : CompactContinuationFamily (E := E) A B)
  (Qr : CompactContinuationFamily (E := E) B A) (bf br c : Λ)


variable {T : ℕ → ℝ} {L U : Set (Dart E → UnitSphere)}
  {x y : ℕ → C(ChordInterval,Dart E → UnitSphere)}
local notation "Datum" => (fun t ↦ selectedCompactRelativeData Qf Qr bf br t c)
local notation "Data" => (Datum ∘ T)

/-- The order, the punctures and the exhausted windows are taken on one
subsequence, for any uniformly bounded sequence of the actual strips. -/
def AllLevels (L₀ L₁ : Set M) (d χ : ℝ) : Prop :=
  ∀ (T : ℕ → ℝ), (∀ n, 0 ≤ T n) →
    ∀ {i o : HamiltonianChord A L₀ L₁}
      (u : ∀ n, ContinuationStrip (selectedCompactRelativeData Qf Qr bf br (T n) c)
        (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val) {K : ℝ}, (∀ n, (u n).energy ≤ K) →
    (∀ t, Tendsto T atTop (𝓝 t) →
      CompactLevels Qf Qr bf br c (T := T) (L := L₀) (U := L₁)
        (x := fun _ ↦ i.val) (y := fun _ ↦ o.val) u d K χ
        (fun (_ : Unit) _ ↦ 0) (fun _ ↦ selectedCompactRelativeData Qf Qr bf br t c)) ∧
    (Tendsto T atTop atTop →
      CompactLevels Qf Qr bf br c (T := T) (L := L₀) (U := L₁)
        (x := fun _ ↦ i.val) (y := fun _ ↦ o.val) u d K χ (transition T)
        (fun j ↦ if j then Qr.family.data br else Qf.family.data bf))

theorem all_levels {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C)
    (low high : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    [low.model.Boundaryless] [high.model.Boundaryless]
    (hl : low.Valid (sphereProductForm_isSymplectic (Dart E)).isNondegenerate)
    (hu : high.Valid (sphereProductForm_isSymplectic (Dart E)).isNondegenerate)
    (hEstimate : AllNecks Qf Qr bf br c low.support high.support d C)
    (ha : EndCost A low.support high.support) (hb : EndCost B low.support high.support) :
    ∃ χ > 0, AllLevels Qf Qr bf br c low.support high.support (d/2) χ := by
  obtain ⟨η,hη,hA⟩ := limit_cost hl.2.2 hu.2.2.isClosed ha
  obtain ⟨ξ,hξ,hB⟩ := limit_cost hl.2.2 hu.2.2.isClosed hb
  let χ := min (d/2) (min η ξ / 2)
  have hχ : 0 < χ := lt_min (half_pos hd) (half_pos (lt_min hη hξ))
  have hsmall : χ < min η ξ := (min_le_right _ _).trans_lt (half_lt_self (lt_min hη hξ))
  have hg : ∀ i : Bool, LimitGap (if i then B else A) low.support high.support univ χ := by
    rintro (_|_)
    · exact hA χ (hsmall.trans_le (min_le_left _ _))
    exact hB χ (hsmall.trans_le (min_le_right _ _))
  have hP := of_small_energy Qf Qr bf br c low high hl hu hd hC hEstimate
  refine ⟨χ,hχ,?_⟩
  intro T hT i o u K hK
  constructor
  · intro t ht
    refine compact_levels Qf Qr bf br c hd hC hEstimate hP hχ (min_le_left _ _) hg hT u hK
      (fun i j h ↦ False.elim (h (Subsingleton.elim _ _))) ?_ (selects_finite ht)
    intro _
    exact Or.inl ⟨t,0,ht,tendsto_const_nhds,(translated_zero _).symm⟩
  intro ht
  refine compact_levels Qf Qr bf br c hd hC hEstimate hP hχ (min_le_left _ _) hg hT u hK
    (transitions_separated ht) ?_ (selects_transitions T)
  intro j
  refine Or.inr (Or.inr ⟨ht,?_⟩)
  cases j
  · refine Or.inl ⟨0,?_,(translated_zero _).symm⟩
    simp only [transition, Bool.false_eq_true, ↓reduceIte,neg_add_cancel]
    exact tendsto_const_nhds
  refine Or.inr (Or.inl ⟨0,?_,(translated_zero _).symm⟩)
  simp only [transition, ↓reduceIte,sub_self]
  exact tendsto_const_nhds

end JainFirst.Unconditional.CompactRelativeLevels
