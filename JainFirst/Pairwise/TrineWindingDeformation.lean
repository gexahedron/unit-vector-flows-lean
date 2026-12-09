module

public import JainFirst.Pairwise.TrineLowEnergyIsolatedCounts
public import JainFirst.Pairwise.WindingDeformation

/-! The first-order monodromy coefficient on the actual local strip
quotient. The ordinary term is zero and the linear term is exactly the
nonzero weight already computed for the two native semicircles. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold LaurentPolynomial

namespace JainFirst.Pairwise.TrineAmbient

open Floer BoundaryWindingParity WindingDeformation
set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

variable (D : StripData trineProductForm) (ε : ℝ)
  (hH : ∀ t p, D.hamiltonian (t,p)=globalHamiltonian ε p) (other : Bool)
  (reference : ∀ b, Path (0 : AddCircle (2*Real.pi)) (semicirclePoint (2*Real.pi) b))

/-- Integral winding of the actual upper boundary, descended to translation classes. -/
def prescribedModuliWinding
    (q : StripModuli (prescribedArcChord D ε hH other true)
      (prescribedArcChord D ε hH other false)) : ℤ :=
  Quotient.lift
    (fun u ↦ boundaryWinding (i := false) (j := true) reference
      (prescribedStripAnglePath D ε hH other u.val))
    (fun u v h ↦ by
      obtain ⟨a,ha⟩ := h
      exact boundaryWinding_homotopic reference
        (prescribedStripAnglePath_homotopic_of_translation D ε hH other u.val v.val a ha)) q

/-- The existing actual parity mark is the reduction of this integer winding. -/
theorem prescribedModuliOddMark_eq_winding
    (q : StripModuli (prescribedArcChord D ε hH other true)
      (prescribedArcChord D ε hH other false)) :
    prescribedModuliOddMark D ε hH other reference q=
      decide ((prescribedModuliWinding D ε hH other reference q : ZMod 2)=1) := by
  induction q using Quotient.inductionOn with
  | h u => rfl

/-- The Laurent-weighted count over the actual filtered isolated fibre. -/
def prescribedLaurentCount {F : Type} [Field F] (lambda : Fin 3 → Fˣ)
    (C : ℝ) [Fintype (TrineLowEnergyIsolated D ε hH C other)] : F[T;T⁻¹] :=
  windingCount
    (fun q : TrineLowEnergyIsolated D ε hH C other ↦ (trineModuliWeight lambda q.val.val : F))
    (fun q ↦ prescribedModuliWinding D ε hH other reference q.val.val)

/-- First-order specialization extracts the two already defined actual
finite counts, with their original native weights and winding marks. -/
theorem firstJet_prescribedLaurentCount {F : Type} [Field F] [CharP F 2]
    (lambda : Fin 3 → Fˣ) (C : ℝ)
    [Fintype (TrineLowEnergyIsolated D ε hH C other)] :
    firstJet (prescribedLaurentCount D ε hH other reference lambda C)=
      (⟨∑ q : TrineLowEnergyIsolated D ε hH C other,
          (trineModuliWeight lambda q.val.val : F),
        ∑ q : TrineLowEnergyIsolated D ε hH C other,
          if prescribedModuliOddMark D ε hH other reference q.val.val then
            (trineModuliWeight lambda q.val.val : F) else 0⟩ : DualNumber F) := by
  apply TrivSqZeroExt.ext
  · exact firstJet_windingCount_fst _ _
  · rw [prescribedLaurentCount,firstJet_windingCount_odd]
    simp only [ParityMarkedCounts.oddPart,prescribedModuliOddMark_eq_winding,
      TrivSqZeroExt.snd_mk]

/-- The first-order local coefficient is a proved nonzero unit, while the
constant coefficient vanishes, on the actual isolated strip carrier. -/
theorem exists_scaledTrine_firstJet_count {F : Type} [Field F] [CharP F 2]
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
        firstJet (prescribedLaurentCount (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) other reference lambda C)=
            (⟨0,(globalArcWeight lambda other false ε hε.1 : F)⟩ : DualNumber F) := by
  obtain ⟨δ,hδ,hcount⟩ :=
    exists_scaledTrine_lowEnergy_isolated_counts lambda D hH hK hinter hJ C hC reference
  refine ⟨δ,hδ,?_⟩
  intro ε hε other
  obtain ⟨e,he⟩ := hcount ε hε other
  refine ⟨e,?_⟩
  let _ := Fintype.ofEquiv Bool e
  rw [firstJet_prescribedLaurentCount,he.1,he.2]

end JainFirst.Pairwise.TrineAmbient
