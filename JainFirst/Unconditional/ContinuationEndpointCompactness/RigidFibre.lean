module

public import JainFirst.Floer.IsolatedStripCore
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripCore

/-! Compactness in the actual native rigid translation fibres, retaining physical
representatives and a single strict clock for finitely many endpoint fibres. -/

@[expose] public noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndpointCompactness

open JainFirst.Floer JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2

set_option autoImplicit false

private theorem finite_clock {V : Type*} [Finite V] (f : ℕ → V) :
    ∃ (σ : ℕ → ℕ) (v : V), StrictMono σ ∧ ∀ n, f (σ n) = v := by
  classical
  have h : ∃ v : V, ∃ᶠ n in atTop, f n = v := by
    by_contra hn
    have hN (v : V) : ∀ᶠ n in atTop, f n ≠ v :=
      not_not.mp (fun hF ↦ hn ⟨v, hF⟩)
    have hall : ∀ᶠ n in atTop, ∀ v : V, f n ≠ v := by
      simpa only [mem_univ, true_implies] using
        (Set.finite_univ : (univ : Set V).Finite).eventually_all.2
          (fun v _ ↦ hN v)
    obtain ⟨n, hbad⟩ := hall.exists
    exact hbad (f n) rfl
  obtain ⟨v, hv⟩ := h
  obtain ⟨σ, hσ, hconst⟩ := extraction_of_frequently_atTop hv
  exact ⟨σ, v, hσ, hconst⟩

section Actual

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}

/-- The rigid native fibre is compact in its original quotient topology. This
does not add any ideal points or change the complete input/output chords. -/
theorem isCompact_actualRigidFibre {input output : HamiltonianChord A L₀ L₁}
    (hFinite : Finite (IsolatedStrip input output)) :
    IsCompact {q : StripModuli input output | IsOpen ({q} : Set (StripModuli input output))} := by
  let _ : Finite (IsolatedStrip input output) := hFinite
  have hF : Set.Finite {q : StripModuli input output |
      IsOpen ({q} : Set (StripModuli input output))} := Set.toFinite _
  exact hF.isCompact

/-- All of a finite collection of original endpoint fibres compactify on the
*same* original clock. This keeps full endpoint chords, and the original
compactified strip maps agree on every finite slice after translation, not
just as points of a different quotient. -/
theorem actualRigidFibre_shared_translated_representatives
    {ι : Type} [Finite ι] {lo hi : ι → Set M}
    (datum : ι → StripData form)
    (input output : ∀ j, HamiltonianChord (datum j) (lo j) (hi j))
    (hFinite : ∀ j, Finite (IsolatedStrip (input j) (output j)))
    (u : ∀ j, ℕ → {w : Strip (datum j) (input j) (output j) // w.Nonstationary})
    (hRigid : ∀ j n, IsOpen ({stripPoint (datum j) (input j) (output j) (u j n)} :
      Set (StripModuli (input j) (output j)))) :
    ∃ (σ : ℕ → ℕ)
      (w : ∀ j, {w : Strip (datum j) (input j) (output j) // w.Nonstationary})
      (shift : ι → ℕ → ℝ),
      StrictMono σ ∧
      (∀ j, IsOpen ({stripPoint (datum j) (input j) (output j) (w j)} :
        Set (StripModuli (input j) (output j)))) ∧
      ∀ j n (s : ℝ) (t : ChordInterval),
        (u j (σ n)).val.map (stripParameter (s + shift j n), t) =
          (w j).val.map (stripParameter s, t) := by
  classical
  let _ : ∀ j, Finite (IsolatedStrip (input j) (output j)) := hFinite
  let f (n : ℕ) (j : ι) : IsolatedStrip (input j) (output j) :=
    ⟨stripPoint (datum j) (input j) (output j) (u j n), hRigid j n⟩
  obtain ⟨σ, v, hσ, hclock⟩ := finite_clock f
  let w (j : ι) := u j (σ 0)
  have heq (j : ι) (n : ℕ) :
      stripPoint (datum j) (input j) (output j) (w j) =
        stripPoint (datum j) (input j) (output j) (u j (σ n)) := by
    exact congrArg Subtype.val
      ((congrFun (hclock 0) j).trans (congrFun (hclock n) j).symm)
  have hShift (j : ι) (n : ℕ) : ∃ a : ℝ, ∀ (s : ℝ) (t : ChordInterval),
      (u j (σ n)).val.map (stripParameter (s + a), t) =
        (w j).val.map (stripParameter s, t) := by
    have heq' : Quotient.mk (stripTranslation (input j) (output j)) (w j) =
        Quotient.mk (stripTranslation (input j) (output j)) (u j (σ n)) := heq j n
    obtain ⟨a, ha⟩ := Quotient.exact heq'
    exact ⟨a, fun s t ↦ (ha s t).symm⟩
  choose shift hShift using hShift
  exact ⟨σ, w, shift, hσ, fun j ↦ hRigid j (σ 0), hShift⟩

end Actual
end JainFirst.Unconditional.ContinuationEndpointCompactness

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.isCompact_actualRigidFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.isCompact_actualRigidFibre

/-- info: 'JainFirst.Unconditional.ContinuationEndpointCompactness.actualRigidFibre_shared_translated_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndpointCompactness.actualRigidFibre_shared_translated_representatives
