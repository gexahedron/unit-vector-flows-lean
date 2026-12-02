module

public import JainFirst.Pairwise.TrineMixedDecay
public import JainFirst.Pairwise.TrineSmallChords
import all JainFirst.Pairwise.TrineMixedDecay
import all JainFirst.Pairwise.TrineSmallChords

/-!
# Nonlinear end estimates for every actual mixed chord

The small-scale classification is applied to the original native chords.
No energy restriction is imposed on the strip. Only coefficients near the
ends are prescribed; the original maps and all within derivatives are retained.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "T" => Icc (0 : ℝ) 1

/-- A prescribed neighbourhood supplies the tail prescription at all four
constant chords, without prescribing the structure elsewhere. -/
def scaledTrineEndPrescription
    (D : StripData trineProductForm)
    (hH : ∀ t x, D.hamiltonian (t, x) = globalHamiltonian 1 x)
    {U : Set TrineProduct} (hU : IsOpen U)
    (hinter : globalTrine ∩ globalEquators ⊆ U)
    (hJ : ∀ t ∈ T, ∀ p ∈ U, ∀ v : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) v = globalStructure p v)
    (ε : ℝ) (other input out : Bool) :
    TrineEndPrescription (ContinuationData.ofStripData (D.scaleHamiltonian ε))
      (fun _ ↦ globalTrine) (fun _ ↦ globalEquators) ε other input out := by
  apply trineEndPrescription_ofStripData ε other input out (D.scaleHamiltonian ε) U hU
    (hinter (globalArcEndPoint_boundaries other input))
  · intro t _ p _
    apply congrArg (fun H : TrineProduct → ℝ ↦ trineProductForm.hamiltonianVectorField H p)
    funext x
    exact (scaleHamiltonian_trine_hamiltonian D hH ε t x).trans
      (globalData_hamiltonian ε t x).symm
  · intro t ht p hp v
    rw [StripData.scaleHamiltonian_structure, globalData_structure]
    exact hJ t ht p hp v

/-- One positive rate controls all actual chord pairs and all ordinary strips
at each sufficiently small positive scale. No low-energy hypothesis occurs. -/
theorem exists_scaledTrine_allChord_nativeAsymptotics
    (D : StripData trineProductForm)
    (hH : ∀ t x, D.hamiltonian (t, x) = globalHamiltonian 1 x)
    {U : Set TrineProduct} (hU : IsOpen U)
    (hinter : globalTrine ∩ globalEquators ⊆ U)
    (hJ : ∀ t ∈ T, ∀ p ∈ U, ∀ v : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) v = globalStructure p v) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∃ γ > (0 : ℝ),
      ∀ (x y : HamiltonianChord (D.scaleHamiltonian ε) globalTrine globalEquators)
        (u : Strip (D.scaleHamiltonian ε) x y),
        NativeInterface.ExponentialChordAsymptotics (D.scaleHamiltonian ε) u γ := by
  obtain ⟨δ, hδ, hclass⟩ := exists_scaledTrine_fourChord_classification D hH
  refine ⟨min δ (Real.pi / 2), lt_min hδ (by positivity), ?_⟩
  intro ε hε
  have hεδ : ε ∈ Ioo (0 : ℝ) δ :=
    ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hπ : 2 * ε ≤ Real.pi := by
    have := hε.2.trans_le (min_le_right δ (Real.pi / 2))
    linarith
  obtain ⟨γ, hγ, hdecay⟩ := exists_trinePrescribed_uniform_nativeAsymptotics hε.1 hπ
  refine ⟨γ, hγ, fun x y u ↦ ?_⟩
  obtain ⟨ox, ix, hx⟩ := hclass ε hεδ x
  obtain ⟨oy, iy, hy⟩ := hclass ε hεδ y
  apply hdecay (D.scaleHamiltonian ε) x y u
    (fun out ↦ if out then oy else ox) (fun out ↦ if out then iy else ix)
  · intro out
    exact scaledTrineEndPrescription D hH hU hinter hJ ε _ _ out
  · intro out t
    cases out
    · exact hx t
    · exact hy t

/-- The same rate works for every actual continuation strip between small
mixed chords. Its prescribed tails are properties of the datum, chosen before
the solution. The compact middle and its moving labels remain unrestricted. -/
theorem exists_scaledTrine_allChord_continuationAsymptotics
    (D₀ D₁ : StripData trineProductForm)
    (hH₀ : ∀ t x, D₀.hamiltonian (t, x) = globalHamiltonian 1 x)
    (hH₁ : ∀ t x, D₁.hamiltonian (t, x) = globalHamiltonian 1 x) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∃ γ > (0 : ℝ),
      ∀ (A : ContinuationData trineProductForm)
        (lower upper : ChordInterval → Set TrineProduct)
        (x : HamiltonianChord (D₀.scaleHamiltonian ε) globalTrine globalEquators)
        (y : HamiltonianChord (D₁.scaleHamiltonian ε) globalTrine globalEquators)
        (u : ContinuationStrip A lower upper x.val y.val),
        (∀ (other input out : Bool), TrineEndPrescription A lower upper ε other input out) →
        TrineNativeConstantEndAsymptotics u.map
          (fun out ↦ (if out then y.val else x.val) chordStart) γ := by
  obtain ⟨δ₀, hδ₀, hclass₀⟩ := exists_scaledTrine_fourChord_classification D₀ hH₀
  obtain ⟨δ₁, hδ₁, hclass₁⟩ := exists_scaledTrine_fourChord_classification D₁ hH₁
  refine ⟨min (min δ₀ δ₁) (Real.pi / 2),
    lt_min (lt_min hδ₀ hδ₁) (by positivity), ?_⟩
  intro ε hε
  have hεδ : ε < min δ₀ δ₁ := hε.2.trans_le (min_le_left _ _)
  have hπ : 2 * ε ≤ Real.pi := by
    have := hε.2.trans_le (min_le_right (min δ₀ δ₁) (Real.pi / 2))
    linarith
  obtain ⟨γ, hγ, hdecay⟩ := exists_trineContinuation_uniform_nativeAsymptotics hε.1 hπ
  refine ⟨γ, hγ, fun A lower upper x y u hpresc ↦ ?_⟩
  obtain ⟨ox, ix, hx⟩ := hclass₀ ε ⟨hε.1, hεδ.trans_le (min_le_left _ _)⟩ x
  obtain ⟨oy, iy, hy⟩ := hclass₁ ε ⟨hε.1, hεδ.trans_le (min_le_right _ _)⟩ y
  have hEnd : ∀ (out : Bool) (t : ChordInterval),
      u.map (if out then chordStart else chordFinish, t) =
        globalArcEndPoint (if out then oy else ox) (if out then iy else ix) := by
    intro out t
    cases out
    · exact (u.atInput t).trans (hx t)
    · exact (u.atOutput t).trans (hy t)
  have h := hdecay A lower upper x.val y.val u
    (fun out ↦ if out then oy else ox) (fun out ↦ if out then iy else ix)
    (fun out ↦ hpresc _ _ out) hEnd
  have he : (fun out : Bool ↦ (if out then y.val else x.val) chordStart) =
      (fun out : Bool ↦ globalArcEndPoint (if out then oy else ox) (if out then iy else ix)) := by
    funext out
    cases out
    · exact hx chordStart
    · exact hy chordStart
  rw [he]
  exact h

end JainFirst.Pairwise.TrineAmbient
