module

public import JainFirst.Pairwise.TrineLowEnergyIsolation
public import JainFirst.Pairwise.TrineLowEnergyMarks

/-! The two computed coefficient sums on the actual native isolated-strip
carrier, obtained by forgetting only the proof of isolation. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold BigOperators

namespace JainFirst.Pairwise.TrineAmbient

open Floer BoundaryWindingParity
set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- At sufficiently small scale, the actual energy-filtered isolated-strip
fibre has two elements, its full native coefficient sum is zero, and its
actual winding-marked coefficient sum is the coefficient of one semicircle. -/
theorem exists_scaledTrine_lowEnergy_isolated_counts {F : Type} [Field F] [CharP F 2]
    (lambda : Fin 3 → Fˣ)
    (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t,p)=globalHamiltonian 1 p)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)
    (C : ℝ) (hC : 2≤C)
    (reference : ∀ b, Path (0 : AddCircle (2*Real.pi)) (semicirclePoint (2*Real.pi) b)) :
    ∃ ε₀ > 0, ∀ ε (hε : ε ∈ Ioo (0 : ℝ) ε₀), ∀ other : Bool,
      ∃ e : Bool ≃ TrineLowEnergyIsolated (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) C other,
        letI := Fintype.ofEquiv Bool e
        ((∑ q : TrineLowEnergyIsolated (D.scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian D hH ε) C other,
          (trineModuliWeight lambda q.val.val : F))=0) ∧
        ((∑ q : TrineLowEnergyIsolated (D.scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian D hH ε) C other,
          if prescribedModuliOddMark (D.scaleHamiltonian ε) ε
              (scaleHamiltonian_trine_hamiltonian D hH ε) other reference q.val.val then
            (trineModuliWeight lambda q.val.val : F) else 0)=
          (globalArcWeight lambda other false ε hε.1 : F)) := by
  obtain ⟨δ,hδ,hbij⟩ := exists_scaledTrine_lowEnergy_arc_bijective D hH hK hinter hJ C hC
  obtain ⟨γ,hγ,hisol⟩ := exists_scaledTrine_lowEnergy_isOpen D hH hK hinter hJ C
  refine ⟨min δ γ,lt_min hδ hγ,?_⟩
  intro ε hε other
  have hεδ : ε ∈ Ioo (0 : ℝ) δ := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hεγ : ε ∈ Ioo (0 : ℝ) γ := ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  let e := Equiv.ofBijective _ (hbij ε hεδ other)
  let f := lowEnergyIsolatedEquiv (D.scaleHamiltonian ε) ε
    (scaleHamiltonian_trine_hamiltonian D hH ε) C other (hisol ε hεγ other)
  refine ⟨e.trans f.symm,?_⟩
  let _ := Fintype.ofEquiv Bool e
  let _ := Fintype.ofEquiv Bool (e.trans f.symm)
  constructor
  · calc
      (∑ q : TrineLowEnergyIsolated (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) C other,
        (trineModuliWeight lambda q.val.val : F)) =
          ∑ q : TrineLowEnergyModuli (D.scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian D hH ε) C other,
            (trineModuliWeight lambda q.val : F) :=
        f.sum_comp (fun q ↦ (trineModuliWeight lambda q.val : F))
      _ = 0 := prescribedLowEnergyModuli_weight_sum (D.scaleHamiltonian ε) ε
        (scaleHamiltonian_trine_hamiltonian D hH ε)
        (scaleHamiltonian_structure_on_intersection D ε hinter hJ)
        lambda C hC hε.1 other (hbij ε hεδ other)
  · calc
      (∑ q : TrineLowEnergyIsolated (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) C other,
        if prescribedModuliOddMark (D.scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian D hH ε) other reference q.val.val then
          (trineModuliWeight lambda q.val.val : F) else 0) =
          ∑ q : TrineLowEnergyModuli (D.scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian D hH ε) C other,
            if prescribedModuliOddMark (D.scaleHamiltonian ε) ε
                (scaleHamiltonian_trine_hamiltonian D hH ε) other reference q.val then
              (trineModuliWeight lambda q.val : F) else 0 :=
        f.sum_comp (fun q ↦ if prescribedModuliOddMark (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) other reference q.val then
            (trineModuliWeight lambda q.val : F) else 0)
      _ = _ := prescribedLowEnergyModuli_marked_weight_sum (D.scaleHamiltonian ε) ε
        (scaleHamiltonian_trine_hamiltonian D hH ε) other
        (scaleHamiltonian_structure_on_intersection D ε hinter hJ)
        lambda C hC hε.1 reference (hbij ε hεδ other)

end JainFirst.Pairwise.TrineAmbient
