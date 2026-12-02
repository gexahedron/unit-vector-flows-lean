module

public import JainFirst.Pairwise.TrineLowEnergyModuli
public import JainFirst.Pairwise.TrineArcIsolation

/-! Every sufficiently small-energy class is isolated in the full native
quotient. The two-element classification therefore holds on the native
isolated-strip carrier as well as on the energy-filtered quotient. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable (D : StripData trineProductForm) (ε : ℝ)
  (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)

/-- Energy-bounded elements of the existing native isolated-strip carrier. -/
abbrev TrineLowEnergyIsolated (C : ℝ) (other : Bool) :=
  {q : IsolatedStrip (prescribedArcChord D ε hH other true)
      (prescribedArcChord D ε hH other false) // q.val.energy ≤ C*ε}

/-- Forgetting the isolation proof identifies the carriers whenever every
class in the energy window is isolated in the full native quotient. -/
def lowEnergyIsolatedEquiv (C : ℝ) (other : Bool)
    (hisol : ∀ q : TrineLowEnergyModuli D ε hH C other,
      IsOpen ({q.val} : Set (StripModuli (prescribedArcChord D ε hH other true)
        (prescribedArcChord D ε hH other false)))) :
    TrineLowEnergyIsolated D ε hH C other ≃ TrineLowEnergyModuli D ε hH C other where
  toFun q := ⟨q.val.val,q.property⟩
  invFun q := ⟨⟨q.val,hisol q⟩,q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Isolation of every class in the small-energy window follows from the
actual local classification; no Fredholm or regularity assumption is used. -/
theorem exists_scaledTrine_lowEnergy_isOpen
    (D : StripData trineProductForm)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian 1 x)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)
    (C : ℝ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ other : Bool,
      ∀ q : TrineLowEnergyModuli (D.scaleHamiltonian ε) ε
        (scaleHamiltonian_trine_hamiltonian D hH ε) C other,
        IsOpen ({q.val} : Set (StripModuli
          (prescribedArcChord (D.scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian D hH ε) other true)
          (prescribedArcChord (D.scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian D hH ε) other false))) := by
  obtain ⟨δ,hδ,hexhaust⟩ := exists_scaledTrine_lowEnergy_arc_exhaustion D hH hK hinter hJ C
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro ε hε other q
  have hεδ : ε ∈ Ioo (0 : ℝ) δ := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hsmall : ε^2 ≤ 1 := by
    have := hε.2.trans_le (min_le_right δ 1)
    nlinarith [hε.1]
  obtain ⟨negative,hq⟩ := hexhaust ε hεδ other q.val q.property
  rw [hq]
  apply prescribedArcClass_isOpen (D.scaleHamiltonian ε) ε hε.1 hsmall
    (scaleHamiltonian_trine_hamiltonian D hH ε)
    (scaleHamiltonian_structure_on_intersection D ε hinter hJ)
    isOpen_interior hinter
  intro t ht p hp w
  rw [StripData.scaleHamiltonian_structure]
  exact hJ t ht p (interior_subset hp) w

/-- The actual isolated-strip fibre in the linear energy window has two elements. -/
theorem exists_scaledTrine_lowEnergy_isolated_equiv
    (D : StripData trineProductForm)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian 1 x)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)
    (C : ℝ) (hC : 2≤C) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ other : Bool,
      Nonempty (Bool ≃ TrineLowEnergyIsolated (D.scaleHamiltonian ε) ε
        (scaleHamiltonian_trine_hamiltonian D hH ε) C other) := by
  obtain ⟨δ,hδ,hequiv⟩ := exists_scaledTrine_lowEnergy_moduli_equiv D hH hK hinter hJ C hC
  obtain ⟨γ,hγ,hisol⟩ := exists_scaledTrine_lowEnergy_isOpen D hH hK hinter hJ C
  refine ⟨min δ γ,lt_min hδ hγ,?_⟩
  intro ε hε other
  obtain ⟨e⟩ := hequiv ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩ other
  let f := lowEnergyIsolatedEquiv (D.scaleHamiltonian ε) ε
    (scaleHamiltonian_trine_hamiltonian D hH ε) C other
    (hisol ε ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩ other)
  exact ⟨e.trans f.symm⟩

end JainFirst.Pairwise.TrineAmbient
