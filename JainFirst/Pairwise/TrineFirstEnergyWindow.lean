module

public import JainFirst.Pairwise.TrineNativeAreaPeriods
public import JainFirst.Pairwise.TrineLowEnergyModuli

/-!
# The two actual semicircles in the first relative energy window

Integral area periods identify the entire interval `E < 2π` for a directed
same-circle pair with the linear energy window `E ≤ 2ε`. The existing local
classification therefore exhausts this larger window by the two actual
translation classes. The small parameter depends on the prescribed datum
and its neighbourhood on which the local model is fixed.
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable (D : StripData trineProductForm) (ε : ℝ)
  (hH : ∀ t x, D.hamiltonian (t, x) = globalHamiltonian ε x)

/-- Every actual same-circle translation class below the first relative-disc
period has the displayed energy, for any almost-complex datum with the fixed Hamiltonian. -/
theorem prescribedStripModuli_energy_eq_of_lt_two_pi (hε : 0 < ε) (hπ : ε < Real.pi)
    (other : Bool)
    (q : StripModuli (prescribedArcChord D ε hH other true)
      (prescribedArcChord D ε hH other false))
    (hq : q.energy < 2 * Real.pi) : q.energy = 2 * ε := by
  induction q using Quotient.inductionOn with
  | h u =>
    exact trineStrip_sameCircle_energy_eq_of_fixed_hamiltonian hε hπ other u.val
      (fun t x ↦ (hH t x).trans (globalData_hamiltonian ε t x).symm)
      (fun _ ↦ rfl) (fun _ ↦ rfl) hq

/-- The native translation classes in the first relative-disc energy window. -/
abbrev TrineFirstEnergyModuli (other : Bool) :=
  {q : StripModuli (prescribedArcChord D ε hH other true)
      (prescribedArcChord D ε hH other false) // q.energy < 2 * Real.pi}

/-- The full first energy window is exactly the previously classified linear
window. This equivalence preserves the actual native translation class. -/
def trineFirstEnergyEquivLowEnergy (hε : 0 < ε) (hπ : ε < Real.pi) (other : Bool) :
    TrineFirstEnergyModuli D ε hH other ≃ TrineLowEnergyModuli D ε hH 2 other where
  toFun q := ⟨q.val, (prescribedStripModuli_energy_eq_of_lt_two_pi D ε hH
    hε hπ other q.val q.property).le⟩
  invFun q := ⟨q.val, lt_of_le_of_lt q.property (by linarith)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For sufficiently small scaling, every actual same-circle class of energy
strictly below `2π` is one of the two displayed semicircles. -/
theorem exists_scaledTrine_firstEnergy_arc_exhaustion
    (D : StripData trineProductForm)
    (hH : ∀ t x, D.hamiltonian (t, x) = globalHamiltonian 1 x)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) w = globalStructure p w) :
    ∃ ε₀ > 0, ∀ ε (hε : ε ∈ Ioo (0 : ℝ) ε₀) (other : Bool),
      ∀ q : StripModuli
        (prescribedArcChord (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) other true)
        (prescribedArcChord (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) other false),
        q.energy < 2 * Real.pi → ∃ negative : Bool,
          q = prescribedArcClass (D.scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian D hH ε)
            (scaleHamiltonian_structure_on_intersection D ε hinter hJ)
            other negative hε.1 := by
  obtain ⟨δ, hδ, hexhaust⟩ :=
    exists_scaledTrine_lowEnergy_arc_exhaustion D hH hK hinter hJ 2
  refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, ?_⟩
  intro ε hε other q hq
  apply hexhaust ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩ other q
  exact (prescribedStripModuli_energy_eq_of_lt_two_pi (D.scaleHamiltonian ε) ε
    (scaleHamiltonian_trine_hamiltonian D hH ε) hε.1
    (lt_of_lt_of_le hε.2 (min_le_right _ _)) other q hq).le

/-- The actual quotient in the first energy window is a two-element type.
Only the existing local model and neighbourhood hypotheses are required. -/
theorem exists_scaledTrine_firstEnergy_moduli_equiv
    (D : StripData trineProductForm)
    (hH : ∀ t x, D.hamiltonian (t, x) = globalHamiltonian 1 x)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) w = globalStructure p w) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ other : Bool,
      Nonempty (Bool ≃ TrineFirstEnergyModuli (D.scaleHamiltonian ε) ε
        (scaleHamiltonian_trine_hamiltonian D hH ε) other) := by
  obtain ⟨δ, hδ, hequiv⟩ :=
    exists_scaledTrine_lowEnergy_moduli_equiv D hH hK hinter hJ 2 le_rfl
  refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, ?_⟩
  intro ε hε other
  obtain ⟨e⟩ := hequiv ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩ other
  exact ⟨e.trans (trineFirstEnergyEquivLowEnergy (D.scaleHamiltonian ε) ε
    (scaleHamiltonian_trine_hamiltonian D hH ε) hε.1
    (lt_of_lt_of_le hε.2 (min_le_right _ _)) other).symm⟩

/-- There are exactly two native same-circle translation classes below `2π`
at every sufficiently small scale. -/
theorem exists_scaledTrine_firstEnergy_moduli_card
    (D : StripData trineProductForm)
    (hH : ∀ t x, D.hamiltonian (t, x) = globalHamiltonian 1 x)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) w = globalStructure p w) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ other : Bool,
      Nat.card (TrineFirstEnergyModuli (D.scaleHamiltonian ε) ε
        (scaleHamiltonian_trine_hamiltonian D hH ε) other) = 2 := by
  obtain ⟨δ, hδ, hequiv⟩ := exists_scaledTrine_firstEnergy_moduli_equiv D hH hK hinter hJ
  refine ⟨δ, hδ, ?_⟩
  intro ε hε other
  obtain ⟨e⟩ := hequiv ε hε other
  simpa only [Nat.card_eq_fintype_card, Fintype.card_bool] using (Nat.card_congr e).symm

end JainFirst.Pairwise.TrineAmbient
